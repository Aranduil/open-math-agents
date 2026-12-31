import OMAStatements.S_arxiv_2605_10608_c2

-- Problem: Hidden Structure of Jack Littlewood-Richardson Coefficients
-- Upstream: open-math-agents statements/arxiv-2605.10608-c2.lean (declaration OMA.S_arxiv_2605_10608_c2.main)
-- Credit: @PythonProgrammer77 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators Polynomial Classical

noncomputable section

namespace OMA.S_arxiv_2605_10608_c2_Proof

open OMA.S_arxiv_2605_10608_c2

/-!
## Section 1: YoungDiagram helpers, Pivot geometry, Symmetric bases, and `powerPairing`
-/

section Section1
open MvPolynomial Finset

/-! ### 1.1 YoungDiagram basics -/

lemma rowLen_eq_zero_of_ge {shape : YoungDiagram} {i : ℕ} (hi : shape.rowLens.length ≤ i) :
    shape.rowLen i = 0 := by
  rw [YoungDiagram.length_rowLens] at hi
  by_contra h
  have hpos : 0 < shape.rowLen i := Nat.pos_of_ne_zero h
  have hmem : (i, 0) ∈ shape := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  have hlt : i < shape.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

lemma lt_rowLens_length_iff {shape : YoungDiagram} {i : ℕ} :
    i < shape.rowLens.length ↔ 0 < shape.rowLen i := by
  rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen]

lemma card_eq_sum_rowLen_range {shape : YoungDiagram} {m : ℕ} (hm : shape.rowLens.length ≤ m) :
    shape.card = ∑ i ∈ Finset.range m, shape.rowLen i := by
  have hcells : shape.cells = (Finset.range m).biUnion shape.row := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_row_iff]
    constructor
    · intro h
      refine ⟨i, ?_, h, rfl⟩
      have hlt : i < shape.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
        (shape.up_left_mem le_rfl (Nat.zero_le j) h)
      rw [← YoungDiagram.length_rowLens] at hlt
      exact lt_of_lt_of_le hlt hm
    · rintro ⟨_, _, h, _⟩
      exact h
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) shape.row := by
    intro i _ j _ hij
    change Disjoint (shape.row i) (shape.row j)
    rw [Finset.disjoint_left]
    intro c hi hj
    rw [YoungDiagram.mem_row_iff] at hi hj
    exact hij (hi.2.symm.trans hj.2)
  change shape.cells.card = _
  rw [hcells, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => (YoungDiagram.rowLen_eq_card shape).symm

lemma card_eq_sum_rowLen (shape : YoungDiagram) :
    shape.card = ∑ i ∈ Finset.range shape.rowLens.length, shape.rowLen i :=
  card_eq_sum_rowLen_range le_rfl

lemma rowLens_length_le_card (shape : YoungDiagram) : shape.rowLens.length ≤ shape.card := by
  rw [card_eq_sum_rowLen]
  calc shape.rowLens.length
      = ∑ _ ∈ Finset.range shape.rowLens.length, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range shape.rowLens.length, shape.rowLen i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact lt_rowLens_length_iff.mp hi

lemma rowLen_le_card (shape : YoungDiagram) (i : ℕ) : shape.rowLen i ≤ shape.card := by
  by_cases hi : i < shape.rowLens.length
  · rw [card_eq_sum_rowLen]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  · rw [rowLen_eq_zero_of_ge (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

lemma cells_subset_range_card (shape : YoungDiagram) :
    shape.cells ⊆ Finset.range shape.card ×ˢ Finset.range shape.card := by
  intro ⟨i, j⟩ h
  simp only [YoungDiagram.mem_cells] at h
  simp only [Finset.mem_product, Finset.mem_range]
  constructor
  · have hi : i < shape.rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
      exact shape.up_left_mem le_rfl (Nat.zero_le j) h
    exact lt_of_lt_of_le hi (rowLens_length_le_card shape)
  · exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp h) (rowLen_le_card shape i)

/-- The finite set of all Young diagrams of cardinality `d`. -/
noncomputable def shapesOfCard (d : ℕ) : Finset YoungDiagram := by
  classical
  let P := (Finset.range d ×ˢ Finset.range d).powersetCard d
  exact P.attach.biUnion fun s =>
    if h : IsLowerSet (s.1 : Set (ℕ × ℕ)) then {⟨s.1, h⟩} else ∅

lemma mem_shapesOfCard {d : ℕ} {shape : YoungDiagram} :
    shape ∈ shapesOfCard d ↔ shape.card = d := by
  classical
  simp only [shapesOfCard, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨s, hs, hmem⟩
    split_ifs at hmem with hlow
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      exact (Finset.mem_powersetCard.mp hs).2
    · exact absurd hmem (Finset.notMem_empty _)
  · intro hcard
    refine ⟨shape.cells, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, ?_⟩
    · rw [← hcard]; exact cells_subset_range_card shape
    · rw [dif_pos shape.isLowerSet, Finset.mem_singleton]

lemma card_eq_sum_rowLen_fin {n : ℕ} {shape : YoungDiagram} (h : shape.card ≤ n) :
    shape.card = ∑ i : Fin n, shape.rowLen i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  exact card_eq_sum_rowLen_range ((rowLens_length_le_card shape).trans h)

lemma ext_rowLen {a b : YoungDiagram} (h : ∀ i, a.rowLen i = b.rowLen i) : a = b := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

lemma ext_rowLen_fin {n : ℕ} {a b : YoungDiagram} (ha : a.card ≤ n) (hb : b.card ≤ n)
    (h : ∀ i : Fin n, a.rowLen i.val = b.rowLen i.val) : a = b := by
  apply ext_rowLen
  intro i
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · have h1 : a.rowLens.length ≤ i := ((rowLens_length_le_card a).trans ha).trans (Nat.le_of_not_lt hi)
    have h2 : b.rowLens.length ≤ i := ((rowLens_length_le_card b).trans hb).trans (Nat.le_of_not_lt hi)
    rw [rowLen_eq_zero_of_ge h1, rowLen_eq_zero_of_ge h2]

/-- Construct a `YoungDiagram` from any antitone `f : Fin n → ℕ`. -/
def shapeOfAntitone {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) : YoungDiagram :=
  YoungDiagram.ofRowLens ((List.ofFn f).filter (· ≠ 0)) (by
    have hs : (List.ofFn f).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hf (Fin.mk_le_mk.mpr hij.le)
    rw [List.sortedGE_iff_pairwise] at hs ⊢
    exact hs.filter _)

lemma shapeOfAntitone_rowLen {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (i : Fin n) :
    (shapeOfAntitone f hf).rowLen i.val = f i := by
  unfold shapeOfAntitone
  have hgen : ∀ l : List ℕ, l.SortedGE → l.filter (· ≠ 0) = l.take (l.filter (· ≠ 0)).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a = 0
      · subst ha
        have ht0 : ∀ x ∈ t, x = 0 := fun x hx => by
          have hle : x ≤ 0 := (List.pairwise_cons.mp (List.sortedGE_iff_pairwise.mp hl)).1 x hx
          omega
        have hfilt : t.filter (fun x => decide (x ≠ 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp [ht0 x hx]
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [hfilt]
        simp
      · have ht_sorted : t.SortedGE := by
          rw [List.sortedGE_iff_pairwise] at hl ⊢
          exact (List.pairwise_cons.mp hl).2
        have hcons : (a :: t).filter (fun x => decide (x ≠ 0)) = a :: t.filter (fun x => decide (x ≠ 0)) := by
          simp [ha]
        rw [hcons, List.length_cons, List.take_succ_cons, ← ih ht_sorted]
  let w := (List.ofFn f).filter (· ≠ 0)
  have hw_pos : ∀ x ∈ w, 0 < x := fun x hx => Nat.pos_of_ne_zero (by simpa [w] using (List.mem_filter.mp hx).2)
  have hw_sorted : w.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    have hs : (List.ofFn f).Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn]
      exact hf (Fin.mk_le_mk.mpr hab.le)
    exact hs.filter _
  have hw_take : w = (List.ofFn f).take w.length := by
    apply hgen
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn]
    exact hf (Fin.mk_le_mk.mpr hab.le)
  by_cases hi : i.val < w.length
  · have h1 := YoungDiagram.rowLen_ofRowLens (w := w) (hw := hw_sorted) ⟨i.val, hi⟩
    rw [h1]
    have h2 : w[i.val] = ((List.ofFn f).take w.length)[i.val]'(by rw [← hw_take]; exact hi) := by
      congr 1
    change w[i.val] = f i
    rw [h2, List.getElem_take, List.getElem_ofFn]
  · have hzero : (YoungDiagram.ofRowLens w hw_sorted).rowLen i.val = 0 := by
      apply rowLen_eq_zero_of_ge
      rw [YoungDiagram.rowLens_length_ofRowLens hw_pos]
      exact Nat.le_of_not_lt hi
    rw [hzero]
    symm
    by_contra hne
    have hge : i.val + 1 ≤ w.length := by
      have hlen_take : ((List.ofFn f).take (i.val + 1)).length = i.val + 1 := by
        rw [List.length_take, List.length_ofFn]; omega
      have hsub : ((List.ofFn f).take (i.val + 1)).filter (· ≠ 0) = (List.ofFn f).take (i.val + 1) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have hkn : k < n := by omega
        have hki : (⟨k, hkn⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (by omega)
        simp only [List.getElem_take, List.getElem_ofFn, decide_eq_true_eq]
        have hle : f i ≤ f ⟨k, hkn⟩ := hf hki
        omega
      have hle_len : ((List.ofFn f).take (i.val + 1)).length ≤ w.length := by
        rw [← hsub]
        exact ((List.take_sublist _ _).filter _).length_le
      omega
    omega

/-- The exponent `Fin n →₀ ℕ` of a Young diagram's row lengths. -/
def shapeToFinsupp (n : ℕ) (shape : YoungDiagram) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => shape.rowLen i.val)

@[simp]
lemma shapeToFinsupp_apply (n : ℕ) (shape : YoungDiagram) (i : Fin n) :
    shapeToFinsupp n shape i = shape.rowLen i.val := rfl

lemma shapeToFinsupp_sum {n : ℕ} {shape : YoungDiagram} (h : shape.card ≤ n) :
    (shapeToFinsupp n shape).sum (fun _ k => k) = shape.card := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (card_eq_sum_rowLen_fin h).symm

/-- Every `a : Fin n →₀ ℕ` can be sorted into a `YoungDiagram` of cardinality `∑ i, a i`. -/
def sortToShape {n : ℕ} (a : Fin n →₀ ℕ) : YoungDiagram :=
  shapeOfAntitone (fun i : Fin n => a (Tuple.sort (fun j : Fin n => OrderDual.toDual (a j)) i))
    (fun _ _ hij => Tuple.monotone_sort (fun j : Fin n => OrderDual.toDual (a j)) hij)

lemma perm_of_sortToShape {n : ℕ} (a : Fin n →₀ ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, a (σ i) = (sortToShape a).rowLen i.val := by
  refine ⟨Tuple.sort (fun j : Fin n => OrderDual.toDual (a j)), fun i => ?_⟩
  let f : Fin n → ℕ := fun k => a (Tuple.sort (fun j : Fin n => OrderDual.toDual (a j)) k)
  have hf : Antitone f := fun _ _ hij => Tuple.monotone_sort (fun j : Fin n => OrderDual.toDual (a j)) hij
  exact (shapeOfAntitone_rowLen hf i).symm

lemma sortToShape_rowLens_length_le {n : ℕ} (a : Fin n →₀ ℕ) :
    (sortToShape a).rowLens.length ≤ n := by
  unfold sortToShape shapeOfAntitone
  rw [YoungDiagram.rowLens_length_ofRowLens]
  · calc ((List.ofFn _).filter (· ≠ 0)).length ≤ (List.ofFn _).length := List.length_filter_le _ _
      _ = n := List.length_ofFn
  · intro x hx; exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hx).2)

lemma sortToShape_card {n : ℕ} (a : Fin n →₀ ℕ) :
    (sortToShape a).card = a.sum (fun _ k => k) := by
  obtain ⟨σ, hσ⟩ := perm_of_sortToShape a
  rw [card_eq_sum_rowLen_range (sortToShape_rowLens_length_le a), ← Fin.sum_univ_eq_sum_range,
      Finsupp.sum_fintype _ _ (fun _ => rfl), ← Equiv.sum_comp σ (fun i => a i)]
  exact Finset.sum_congr rfl fun i _ => (hσ i).symm

lemma antitone_eq_of_perm {n : ℕ} {f g : Fin n → ℕ} (hf : Antitone f) (hg : Antitone g)
    (e : Equiv.Perm (Fin n)) (h : ∀ i, f i = g (e i)) : f = g := by
  have hlist : List.ofFn f = List.ofFn g := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.getElem_ofFn]; exact hf (Fin.mk_le_mk.mpr hij.le)
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.getElem_ofFn]; exact hg (Fin.mk_le_mk.mpr hij.le)
    · rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map]
      have hfg : f = g ∘ e := funext h
      rw [hfg]
      change Multiset.map (g ∘ e) (List.finRange n : Multiset (Fin n)) =
             Multiset.map g (List.finRange n : Multiset (Fin n))
      rw [← Multiset.map_map g e]
      congr 1
      have hfin : (List.finRange n : Multiset (Fin n)) = Finset.univ.val := rfl
      rw [hfin]
      exact congr_arg Finset.val (Finset.map_univ_equiv e)
  funext i
  have hi := congr_arg (fun l => l[i.val]?) hlist
  simpa using hi

lemma sortToShape_eq_iff {n : ℕ} {a : Fin n →₀ ℕ} {shape : YoungDiagram} (h : shape.card ≤ n) :
    sortToShape a = shape ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, a i = shape.rowLen (σ i).val := by
  constructor
  · rintro rfl
    obtain ⟨σ, hσ⟩ := perm_of_sortToShape a
    refine ⟨σ.symm, fun i => ?_⟩
    simpa using hσ (σ.symm i)
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ⟩ := perm_of_sortToShape a
    have hcard : (sortToShape a).card = shape.card := by
      rw [sortToShape_card, Finsupp.sum_fintype _ _ (fun _ => rfl), card_eq_sum_rowLen_fin h]
      rw [← Equiv.sum_comp σ (fun i : Fin n => shape.rowLen i.val)]
      exact Finset.sum_congr rfl fun i _ => hσ i
    apply ext_rowLen_fin (hcard ▸ h) h
    have hfun := antitone_eq_of_perm
      (fun _ _ hij => (sortToShape a).rowLen_anti _ _ hij)
      (fun _ _ hij => shape.rowLen_anti _ _ hij)
      (τ.trans σ)
      (fun i => by rw [← hτ i, hσ (τ i)]; rfl)
    intro i
    exact congr_fun hfun i

/-! ### 1.2 Generic `monomialSymmetricR` and `powerSymmetricR` over any `CommRing R` -/

noncomputable def monomialSymmetricR (R : Type*) [CommRing R] (n : ℕ) (shape : YoungDiagram) :
    MvPolynomial (Fin n) R := by
  classical
  let E := (Finset.univ : Finset (Fin n → Fin (shape.card + 1))).filter fun a =>
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (a i).val = shape.rowLen (σ i).val
  exact ∑ a ∈ E, ∏ i : Fin n, MvPolynomial.X i ^ (a i).val

noncomputable def powerSymmetricR (R : Type*) [CommRing R] (n : ℕ) (shape : YoungDiagram) :
    MvPolynomial (Fin n) R :=
  ∏ r ∈ Finset.range shape.rowLens.length,
    ∑ i : Fin n, MvPolynomial.X i ^ shape.rowLen r

lemma monomialSymmetricR_eq (n : ℕ) (shape : YoungDiagram) :
    monomialSymmetricR Coefficient n shape = monomialSymmetric n shape := rfl

lemma powerSymmetricR_eq (n : ℕ) (shape : YoungDiagram) :
    powerSymmetricR Coefficient n shape = powerSymmetric n shape := rfl

lemma map_monomialSymmetricR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (shape : YoungDiagram) :
    MvPolynomial.map φ (monomialSymmetricR R n shape) = monomialSymmetricR S n shape := by
  classical
  simp only [monomialSymmetricR, map_sum, map_prod, map_pow, MvPolynomial.map_X]

lemma map_powerSymmetricR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (shape : YoungDiagram) :
    MvPolynomial.map φ (powerSymmetricR R n shape) = powerSymmetricR S n shape := by
  simp only [powerSymmetricR, map_prod, map_sum, map_pow, MvPolynomial.map_X]

lemma monomialSymmetricR_isSymmetric (R : Type*) [CommRing R] (n : ℕ) (shape : YoungDiagram) :
    (monomialSymmetricR R n shape).IsSymmetric := by
  classical
  intro τ
  unfold monomialSymmetricR
  simp only [map_sum, map_prod, map_pow, MvPolynomial.rename_X]
  refine Finset.sum_bij (fun a _ => fun i => a (τ.symm i)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨σ, hσ⟩ := ha
    exact ⟨τ.symm.trans σ, fun i => hσ (τ.symm i)⟩
  · intro a₁ _ a₂ _ h
    funext i
    have := congr_fun h (τ i)
    simpa using this
  · intro b hb
    refine ⟨fun i => b (τ i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      obtain ⟨σ, hσ⟩ := hb
      exact ⟨τ.trans σ, fun i => hσ (τ i)⟩
    · funext i; simp
  · intro a _
    rw [← Equiv.prod_comp τ (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (a (τ.symm i)).val)]
    refine Finset.prod_congr rfl fun i _ => by simp

lemma powerSymmetricR_isSymmetric (R : Type*) [CommRing R] (n : ℕ) (shape : YoungDiagram) :
    (powerSymmetricR R n shape).IsSymmetric := by
  unfold powerSymmetricR
  apply (symmetricSubalgebra (Fin n) R).prod_mem
  intro r _
  exact MvPolynomial.psum_isSymmetric (Fin n) R (shape.rowLen r)

lemma prod_X_pow_eq_monomial {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ f i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

lemma coeff_monomialSymmetricR {R : Type*} [CommRing R] {n : ℕ} {shape : YoungDiagram}
    (h : shape.card ≤ n) (e : Fin n →₀ ℕ) :
    MvPolynomial.coeff e (monomialSymmetricR R n shape) =
      if sortToShape e = shape then 1 else 0 := by
  classical
  unfold monomialSymmetricR
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ a : Fin n → Fin (shape.card + 1),
      MvPolynomial.coeff e (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (a i).val) =
      if (∀ i, (a i).val = e i) then 1 else 0 := by
    intro a
    rw [prod_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm (fun i => (a i).val) = e ↔ ∀ i, (a i).val = e i := by
      constructor
      · intro h i; exact congr_arg (fun g => g i) h
      · intro h; ext i; exact h i
    simp [hiff]
  simp_rw [hterm]
  by_cases hsort : sortToShape e = shape
  · rw [if_pos hsort]
    obtain ⟨σ, hσ⟩ := (sortToShape_eq_iff h).mp hsort
    have hlt : ∀ i, e i < shape.card + 1 := fun i => by
      rw [hσ i]; exact Nat.lt_succ_of_le (rowLen_le_card shape _)
    let a0 : Fin n → Fin (shape.card + 1) := fun i => ⟨e i, hlt i⟩
    rw [Finset.sum_eq_single a0]
    · simp [a0]
    · intro a _ hne
      rw [if_neg]
      intro hall
      apply hne
      funext i; exact Fin.ext (hall i)
    · intro hnotmem
      exfalso; apply hnotmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ, fun i => hσ i⟩
  · rw [if_neg hsort]
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [if_neg]
    intro hall
    apply hsort
    rw [sortToShape_eq_iff h]
    obtain ⟨σ, hσ⟩ := ha
    exact ⟨σ, fun i => (hall i).symm.trans (hσ i)⟩

lemma finsupp_weight_one_eq_sum {n : ℕ} (e : Fin n →₀ ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) e = e.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

lemma coeff_monomialSymmetricR_shapeToFinsupp {R : Type*} [CommRing R] {n : ℕ}
    {μ lam : YoungDiagram} (hμ : μ.card ≤ n) (hlam : lam.card ≤ n) :
    MvPolynomial.coeff (shapeToFinsupp n lam) (monomialSymmetricR R n μ) =
      if lam = μ then 1 else 0 := by
  rw [coeff_monomialSymmetricR hμ]
  have hsort : sortToShape (shapeToFinsupp n lam) = lam :=
    (sortToShape_eq_iff hlam).mpr ⟨Equiv.refl _, fun _ => rfl⟩
  rw [hsort]

lemma monomialSymmetricR_isHomogeneous (R : Type*) [CommRing R] {n : ℕ} {shape : YoungDiagram}
    (h : shape.card ≤ n) :
    (monomialSymmetricR R n shape).IsHomogeneous shape.card := by
  intro e he
  rw [coeff_monomialSymmetricR h] at he
  by_cases hsort : sortToShape e = shape
  · rw [finsupp_weight_one_eq_sum, ← sortToShape_card, hsort]
  · rw [if_neg hsort] at he; exact absurd rfl he

lemma powerSymmetricR_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) (shape : YoungDiagram) :
    (powerSymmetricR R n shape).IsHomogeneous shape.card := by
  rw [card_eq_sum_rowLen]
  unfold powerSymmetricR
  apply MvPolynomial.IsHomogeneous.prod
  intro r _
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact MvPolynomial.isHomogeneous_X_pow (R := R) i (shape.rowLen r)

/-- Any homogeneous degree-`d` symmetric polynomial in `n ≥ d` variables is uniquely the sum
of its `shapeToFinsupp` coefficients times `monomialSymmetricR`. -/
lemma eq_sum_monomialSymmetricR {R : Type*} [CommRing R] {n d : ℕ} (hd : d ≤ n)
    {f : MvPolynomial (Fin n) R} (hsym : f.IsSymmetric) (hhom : f.IsHomogeneous d) :
    f = ∑ lam ∈ shapesOfCard d,
          MvPolynomial.C (MvPolynomial.coeff (shapeToFinsupp n lam) f) *
            monomialSymmetricR R n lam := by
  ext e
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul]
  by_cases hdeg : e.sum (fun _ k => k) = d
  · let μ := sortToShape e
    have hμ_card : μ.card = d := by rw [sortToShape_card, hdeg]
    have hμ_mem : μ ∈ shapesOfCard d := mem_shapesOfCard.mpr hμ_card
    rw [Finset.sum_eq_single μ]
    · rw [coeff_monomialSymmetricR (hμ_card.le.trans hd), if_pos rfl, mul_one]
      obtain ⟨σ, hσ⟩ := (sortToShape_eq_iff (hμ_card.le.trans hd)).mp (rfl : sortToShape e = μ)
      have hmap : Finsupp.mapDomain σ e = shapeToFinsupp n μ := by
        ext i
        rw [Finsupp.mapDomain_equiv_apply]
        simpa using hσ (σ.symm i)
      have hren := hsym σ
      have hc := congr_arg (MvPolynomial.coeff (shapeToFinsupp n μ)) hren
      conv_lhs at hc => rw [← hmap]
      rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at hc
      exact hc
    · intro lam hlam hne
      have hlam_le : lam.card ≤ n := (mem_shapesOfCard.mp hlam).le.trans hd
      rw [coeff_monomialSymmetricR hlam_le, if_neg (Ne.symm hne), mul_zero]
    · intro hnot; exact absurd hμ_mem hnot
  · have hzero : MvPolynomial.coeff e f = 0 := by
      by_contra hc
      have hwt := hhom hc
      rw [finsupp_weight_one_eq_sum] at hwt
      exact hdeg hwt
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun lam hlam => ?_
    have hlam_card : lam.card = d := mem_shapesOfCard.mp hlam
    rw [coeff_monomialSymmetricR (hlam_card.le.trans hd), if_neg, mul_zero]
    intro heq
    apply hdeg
    rw [← sortToShape_card, heq, hlam_card]

lemma sum_monomialSymmetricR_inj {R : Type*} [CommRing R] {n d : ℕ} (hd : d ≤ n)
    {c₁ c₂ : YoungDiagram → R}
    (h : ∑ lam ∈ shapesOfCard d, MvPolynomial.C (c₁ lam) * monomialSymmetricR R n lam =
         ∑ lam ∈ shapesOfCard d, MvPolynomial.C (c₂ lam) * monomialSymmetricR R n lam) :
    ∀ lam ∈ shapesOfCard d, c₁ lam = c₂ lam := by
  intro lam hlam
  have hcard : lam.card ≤ n := (mem_shapesOfCard.mp hlam).le.trans hd
  have hc := congr_arg (MvPolynomial.coeff (shapeToFinsupp n lam)) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hc
  have hl : ∀ c : YoungDiagram → R,
      ∑ μ ∈ shapesOfCard d, c μ * MvPolynomial.coeff (shapeToFinsupp n lam) (monomialSymmetricR R n μ) = c lam := by
    intro c
    rw [Finset.sum_eq_single lam]
    · rw [coeff_monomialSymmetricR_shapeToFinsupp hcard hcard, if_pos rfl, mul_one]
    · intro μ hμ hne
      rw [coeff_monomialSymmetricR_shapeToFinsupp ((mem_shapesOfCard.mp hμ).le.trans hd) hcard,
          if_neg (Ne.symm hne), mul_zero]
    · intro hn; exact absurd hlam hn
  rwa [hl c₁, hl c₂] at hc

/-! ### 1.3 `powerSymmetricR` basis over `ℚ` & constant-`ℚ` change of basis -/

/-- Build a Young diagram from a multiset of positive integers (sorted descending). -/
def shapeOfList (l : List ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens ((l.filter (· ≠ 0)).mergeSort (· ≥ ·)) (by
    rw [List.sortedGE_iff_pairwise]
    exact List.pairwise_mergeSort' (· ≥ ·) _)

lemma shapeOfList_rowLens_perm (l : List ℕ) :
    (shapeOfList l).rowLens.Perm (l.filter (· ≠ 0)) := by
  unfold shapeOfList
  rw [YoungDiagram.rowLens_ofRowLens_eq_self]
  · exact List.mergeSort_perm _ _
  · intro x hx
    have hmem := (List.mergeSort_perm _ _).mem_iff.mp hx
    exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hmem).2)

lemma prod_range_eq_list_prod {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ r ∈ Finset.range k, f r = ((List.range k).map f).prod := by
  induction k with
  | zero => simp
  | succ k ih => simp [Finset.prod_range_succ, List.range_succ, ih]

lemma sum_range_eq_list_sum {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.range k, f r = ((List.range k).map f).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, List.range_succ, ih]

lemma powerSymmetricR_eq_list_prod (R : Type*) [CommRing R] (n : ℕ) (shape : YoungDiagram) :
    powerSymmetricR R n shape = (shape.rowLens.map (MvPolynomial.psum (Fin n) R)).prod := by
  unfold powerSymmetricR
  rw [prod_range_eq_list_prod, YoungDiagram.length_rowLens, YoungDiagram.rowLens, List.map_map]
  rfl

lemma powerSymmetricR_shapeOfList (R : Type*) [CommRing R] (n : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, 0 < x) :
    powerSymmetricR R n (shapeOfList l) = (l.map (MvPolynomial.psum (Fin n) R)).prod := by
  rw [powerSymmetricR_eq_list_prod]
  have hfilt : l.filter (· ≠ 0) = l := List.filter_eq_self.mpr fun x hx => by
    simp [Nat.ne_of_gt (hl x hx)]
  have hperm := shapeOfList_rowLens_perm l
  rw [hfilt] at hperm
  exact (hperm.map _).prod_eq

lemma powerSymmetricR_mul (R : Type*) [CommRing R] (n : ℕ) (a b : YoungDiagram) :
    powerSymmetricR R n a * powerSymmetricR R n b =
      powerSymmetricR R n (shapeOfList (a.rowLens ++ b.rowLens)) := by
  rw [powerSymmetricR_shapeOfList, List.map_append, List.prod_append,
      ← powerSymmetricR_eq_list_prod, ← powerSymmetricR_eq_list_prod]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact YoungDiagram.pos_of_mem_rowLens a x h
  · exact YoungDiagram.pos_of_mem_rowLens b x h

lemma shapeOfList_card (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
    (shapeOfList l).card = l.sum := by
  rw [card_eq_sum_rowLen, sum_range_eq_list_sum, YoungDiagram.length_rowLens]
  have h1 : ((List.range ((shapeOfList l).colLen 0)).map (shapeOfList l).rowLen).sum =
      (shapeOfList l).rowLens.sum := rfl
  rw [h1]
  have hfilt : l.filter (· ≠ 0) = l := List.filter_eq_self.mpr fun x hx => by
    simp [Nat.ne_of_gt (hl x hx)]
  have hperm := shapeOfList_rowLens_perm l
  rw [hfilt] at hperm
  exact hperm.sum_eq

/-- Every `esymm (Fin n) ℚ k` lies in the `ℚ`-subalgebra generated by `{psum (Fin n) ℚ r | r ≥ 1}`. -/
lemma esymm_mem_adjoin_psum (n : ℕ) (k : ℕ) :
    MvPolynomial.esymm (Fin n) ℚ k ∈
      Algebra.adjoin ℚ (Set.range fun r : ℕ => MvPolynomial.psum (Fin n) ℚ (r + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp only [MvPolynomial.esymm_zero]
      exact Subalgebra.one_mem _
    · have hnewt := MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ (k + 1)
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hmul_mem : ((k + 1 : ℕ) : ℚ) • MvPolynomial.esymm (Fin n) ℚ (k + 1) ∈
          Algebra.adjoin ℚ (Set.range fun r : ℕ => MvPolynomial.psum (Fin n) ℚ (r + 1)) := by
        have hcast : ((k + 1 : ℕ) : ℚ) • MvPolynomial.esymm (Fin n) ℚ (k + 1) =
            ((k + 1 : ℕ) : MvPolynomial (Fin n) ℚ) * MvPolynomial.esymm (Fin n) ℚ (k + 1) := by
          rw [Algebra.smul_def, map_natCast]
        rw [hcast, hnewt]
        apply Subalgebra.mul_mem
        · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
        · apply Subalgebra.sum_mem
          intro a ha
          rw [Finset.mem_filter] at ha
          have hadd : a.1 + a.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha.1
          apply Subalgebra.mul_mem
          · apply Subalgebra.mul_mem
            · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
            · exact ih a.1 ha.2
          · have ha2 : 0 < a.2 := by omega
            obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha2)
            rw [hr]
            exact Algebra.subset_adjoin ⟨r, rfl⟩
      have hinv := Subalgebra.smul_mem _ hmul_mem (((k + 1 : ℕ) : ℚ)⁻¹)
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv

/-- Every homogeneous degree-`d` symmetric polynomial over `ℚ` is a `ℚ`-linear combination of
`powerSymmetricR ℚ n μ` with `μ.card = d`. -/
lemma mem_span_powerSymmetricR_rat {n d : ℕ} {f : MvPolynomial (Fin n) ℚ}
    (hsym : f.IsSymmetric) (hhom : f.IsHomogeneous d) :
    f ∈ Submodule.span ℚ ((shapesOfCard d : Set YoungDiagram).image (powerSymmetricR ℚ n)) := by
  -- First show `f` lies in the `ℚ`-subalgebra generated by `{psum (r + 1)}`
  have hadj : f ∈ Algebra.adjoin ℚ (Set.range fun r : ℕ => MvPolynomial.psum (Fin n) ℚ (r + 1)) := by
    have hsurj := MvPolynomial.esymmAlgHom_fin_surjective ℚ (le_refl n)
    obtain ⟨q, hq⟩ := hsurj ⟨f, hsym⟩
    have hf : f = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℚ (i.val + 1)) q := by
      have := congr_arg Subtype.val hq
      simpa [MvPolynomial.esymmAlgHom_apply] using this.symm
    rw [hf]
    clear hq hf
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact Subalgebra.mul_mem _ hp (esymm_mem_adjoin_psum n _)
  -- Any element of `Algebra.adjoin ℚ (range (psum (r+1)))` is in the ℚ-span of ALL `powerSymmetricR ℚ n μ`
  have hspan_all : f ∈ Submodule.span ℚ (Set.range (powerSymmetricR ℚ n)) := by
    have hmul_closed : ∀ x ∈ Submodule.span ℚ (Set.range (powerSymmetricR ℚ n)),
        ∀ y ∈ Submodule.span ℚ (Set.range (powerSymmetricR ℚ n)),
        x * y ∈ Submodule.span ℚ (Set.range (powerSymmetricR ℚ n)) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, rfl⟩ y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨b, rfl⟩
          rw [powerSymmetricR_mul]
          exact Submodule.subset_span ⟨_, rfl⟩
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
      · intro y _; rw [zero_mul]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv y hy; rw [add_mul]; exact Submodule.add_mem _ (hu y hy) (hv y hy)
      · intro r u _ hu y hy; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (hu y hy)
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hadj
    · rintro _ ⟨r, rfl⟩
      dsimp only
      have h1 : MvPolynomial.psum (Fin n) ℚ (r + 1) = powerSymmetricR ℚ n (shapeOfList [r + 1]) := by
        rw [powerSymmetricR_shapeOfList ℚ n [r + 1] (by simp)]
        simp
      rw [h1]
      exact Submodule.subset_span ⟨_, rfl⟩
    · intro r
      have hbot : powerSymmetricR ℚ n ⊥ = 1 := by
        unfold powerSymmetricR
        have hlen : (⊥ : YoungDiagram).rowLens.length = 0 := by
          have hle := rowLens_length_le_card (⊥ : YoungDiagram)
          have hc : (⊥ : YoungDiagram).card = 0 := rfl
          omega
        rw [hlen, Finset.range_zero, Finset.prod_empty]
      rw [Algebra.algebraMap_eq_smul_one, ← hbot]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⊥, rfl⟩)
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro x y _ _ hx hy; exact hmul_closed x hx y hy
  -- Apply `homogeneousComponent d` to extract the degree-`d` part!
  have hcomp_eq : ∀ {g : MvPolynomial (Fin n) ℚ} {k : ℕ}, g.IsHomogeneous k → k = d →
      MvPolynomial.homogeneousComponent d g = g := by
    intro g k hg hkd
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases he : Finsupp.degree e = d
    · rw [if_pos he]
    · rw [if_neg he]
      symm
      by_contra hc
      have hwt := hg hc
      have hdeg : Finsupp.degree e = (Finsupp.weight (1 : Fin n → ℕ)) e := by
        rw [finsupp_weight_one_eq_sum]; rfl
      exact he (hdeg.trans (hwt.trans hkd))
  rw [← hcomp_eq hhom rfl]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan_all
  · rintro _ ⟨μ, rfl⟩
    by_cases hμ : μ.card = d
    · rw [hcomp_eq (powerSymmetricR_isHomogeneous ℚ n μ) hμ]
      exact Submodule.subset_span ⟨μ, mem_shapesOfCard.mpr hμ, rfl⟩
    · have h0 : MvPolynomial.homogeneousComponent d (powerSymmetricR ℚ n μ) = 0 := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with he
        · by_contra hc
          have hcard := powerSymmetricR_isHomogeneous ℚ n μ hc
          have hdeg : Finsupp.degree e = (Finsupp.weight (1 : Fin n → ℕ)) e := by
            rw [finsupp_weight_one_eq_sum]; rfl
          exact hμ (hcard.symm.trans (hdeg.symm.trans he))
        · rfl
      rw [h0]; exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The `ℚ`-submodule of symmetric homogeneous degree-`d` polynomials in `n` variables. -/
def symHomSubmodule (n d : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) where
  carrier := {f | f.IsSymmetric ∧ f.IsHomogeneous d}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨MvPolynomial.IsSymmetric.zero, MvPolynomial.isHomogeneous_zero _ _ _⟩
  smul_mem' r _ hx := ⟨hx.1.smul r, by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) r).mul hx.2⟩

/-- Explicit `ℚ`-basis of `symHomSubmodule n d` given by `monomialSymmetricR ℚ n λ` (`|λ| = d ≤ n`). -/
noncomputable def mBasisRat {n d : ℕ} (hd : d ≤ n) :
    Module.Basis {lam : YoungDiagram // lam ∈ shapesOfCard d} ℚ (symHomSubmodule n d) := by
  classical
  let v : {lam : YoungDiagram // lam ∈ shapesOfCard d} → symHomSubmodule n d := fun lam =>
    ⟨monomialSymmetricR ℚ n lam.1,
      monomialSymmetricR_isSymmetric ℚ n lam.1,
      fun e he => (monomialSymmetricR_isHomogeneous ℚ ((mem_shapesOfCard.mp lam.2).le.trans hd) he).trans
        (mem_shapesOfCard.mp lam.2)⟩
  exact Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc lam
      have hval : (∑ μ ∈ shapesOfCard d, MvPolynomial.C (if h : μ ∈ shapesOfCard d then c ⟨μ, h⟩ else 0) *
          monomialSymmetricR ℚ n μ) =
          ∑ μ ∈ shapesOfCard d, MvPolynomial.C (0 : ℚ) * monomialSymmetricR ℚ n μ := by
        have h0 := congr_arg Subtype.val hc
        simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, v] at h0
        rw [← Finset.sum_attach (shapesOfCard d)]
        simp only [Finset.sum_const_zero, map_zero, zero_mul]
        convert h0 using 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [dif_pos μ.2, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hinj := sum_monomialSymmetricR_inj hd hval lam.1 lam.2
      simpa [lam.2] using hinj)
    (by
      intro ⟨f, hsym, hhom⟩ _
      have heq := eq_sum_monomialSymmetricR hd hsym hhom
      have hmem : (⟨f, hsym, hhom⟩ : symHomSubmodule n d) =
          ∑ lam : {lam : YoungDiagram // lam ∈ shapesOfCard d},
            MvPolynomial.coeff (shapeToFinsupp n lam.1) f • v lam := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul, v]
        conv_lhs => rw [heq]
        rw [← Finset.sum_coe_sort (shapesOfCard d)]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hmem]
      exact Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, rfl⟩))

/-- Explicit `ℚ`-basis of `symHomSubmodule n d` given by `powerSymmetricR ℚ n μ` (`|μ| = d ≤ n`). -/
noncomputable def pBasisRat {n d : ℕ} (hd : d ≤ n) :
    Module.Basis {μ : YoungDiagram // μ ∈ shapesOfCard d} ℚ (symHomSubmodule n d) := by
  let v : {μ : YoungDiagram // μ ∈ shapesOfCard d} → symHomSubmodule n d := fun μ =>
    ⟨powerSymmetricR ℚ n μ.1,
      powerSymmetricR_isSymmetric ℚ n μ.1,
      fun e he => (powerSymmetricR_isHomogeneous ℚ n μ.1 he).trans (mem_shapesOfCard.mp μ.2)⟩
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro x _
    have hx := mem_span_powerSymmetricR_rat x.2.1 x.2.2
    have hmap : x.1 ∈ Submodule.map (symHomSubmodule n d).subtype (Submodule.span ℚ (Set.range v)) := by
      rw [Submodule.map_span]
      have himg : (symHomSubmodule n d).subtype '' Set.range v =
          (shapesOfCard d : Set YoungDiagram).image (powerSymmetricR ℚ n) := by
        ext p
        simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨μ, rfl⟩, rfl⟩; exact ⟨μ.1, μ.2, rfl⟩
        · rintro ⟨μ, hμ, rfl⟩
          exact ⟨v ⟨μ, hμ⟩, ⟨⟨μ, hμ⟩, rfl⟩, rfl⟩
      rwa [himg]
    obtain ⟨y, hy, hyx⟩ := hmap
    have : y = x := Subtype.ext hyx
    rwa [← this]
  have hcard : Fintype.card {μ : YoungDiagram // μ ∈ shapesOfCard d} =
      Module.finrank ℚ (symHomSubmodule n d) := by
    rw [Module.finrank_eq_card_basis (mBasisRat hd)]
  exact basisOfTopLeSpanOfCardEqFinrank v hspan hcard

/-- Constant rational change-of-basis coefficients from `monomialSymmetric` to `powerSymmetric`. -/
noncomputable def pOfM (n : ℕ) (lam μ : YoungDiagram) : ℚ :=
  if h : lam.card ≤ n ∧ μ.card = lam.card then
    (pBasisRat h.1).repr (mBasisRat h.1 ⟨lam, mem_shapesOfCard.mpr rfl⟩)
      ⟨μ, mem_shapesOfCard.mpr h.2⟩
  else 0

/-- Constant rational change-of-basis coefficients from `powerSymmetric` to `monomialSymmetric`. -/
noncomputable def mOfP (n : ℕ) (μ lam : YoungDiagram) : ℚ :=
  if h : μ.card ≤ n ∧ lam.card = μ.card then
    (mBasisRat h.1).repr (pBasisRat h.1 ⟨μ, mem_shapesOfCard.mpr rfl⟩)
      ⟨lam, mem_shapesOfCard.mpr h.2⟩
  else 0

lemma pOfM_eq_repr {n d : ℕ} (hd : d ≤ n) {lam μ : YoungDiagram}
    (hlam : lam.card = d) (hμ : μ.card = d) :
    pOfM n lam μ =
      (pBasisRat hd).repr (mBasisRat hd ⟨lam, mem_shapesOfCard.mpr hlam⟩)
        ⟨μ, mem_shapesOfCard.mpr hμ⟩ := by
  subst hlam
  exact dif_pos ⟨hd, hμ⟩

lemma mOfP_eq_repr {n d : ℕ} (hd : d ≤ n) {μ lam : YoungDiagram}
    (hμ : μ.card = d) (hlam : lam.card = d) :
    mOfP n μ lam =
      (mBasisRat hd).repr (pBasisRat hd ⟨μ, mem_shapesOfCard.mpr hμ⟩)
        ⟨lam, mem_shapesOfCard.mpr hlam⟩ := by
  subst hμ
  exact dif_pos ⟨hd, hlam⟩

lemma monomialSymmetricR_eq_sum_powerSymmetricR {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} {lam : YoungDiagram} (h : lam.card ≤ n) :
    monomialSymmetricR R n lam =
      ∑ μ ∈ shapesOfCard lam.card,
        MvPolynomial.C (algebraMap ℚ R (pOfM n lam μ)) * powerSymmetricR R n μ := by
  have hrat : monomialSymmetricR ℚ n lam =
      ∑ μ ∈ shapesOfCard lam.card, MvPolynomial.C (pOfM n lam μ) * powerSymmetricR ℚ n μ := by
    have hrep := (pBasisRat h).sum_repr (mBasisRat h ⟨lam, mem_shapesOfCard.mpr rfl⟩)
    have hval := congr_arg Subtype.val hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    have hml : (mBasisRat h ⟨lam, mem_shapesOfCard.mpr rfl⟩ : symHomSubmodule n lam.card).1 =
        monomialSymmetricR ℚ n lam := by simp [mBasisRat]
    rw [hml] at hval
    rw [← hval, ← Finset.sum_attach (shapesOfCard lam.card)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hμ : μ.1.card = lam.card := mem_shapesOfCard.mp μ.2
    have hpl : (pBasisRat h μ : symHomSubmodule n lam.card).1 = powerSymmetricR ℚ n μ.1 := by
      simp [pBasisRat]
    rw [hpl, Algebra.smul_def, MvPolynomial.algebraMap_eq, pOfM_eq_repr h rfl hμ]
  have hmap := congr_arg (MvPolynomial.map (algebraMap ℚ R)) hrat
  rw [map_monomialSymmetricR, map_sum] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, MvPolynomial.map_C, map_powerSymmetricR]

lemma powerSymmetricR_eq_sum_monomialSymmetricR {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} {μ : YoungDiagram} (h : μ.card ≤ n) :
    powerSymmetricR R n μ =
      ∑ lam ∈ shapesOfCard μ.card,
        MvPolynomial.C (algebraMap ℚ R (mOfP n μ lam)) * monomialSymmetricR R n lam := by
  have hrat : powerSymmetricR ℚ n μ =
      ∑ lam ∈ shapesOfCard μ.card, MvPolynomial.C (mOfP n μ lam) * monomialSymmetricR ℚ n lam := by
    have hrep := (mBasisRat h).sum_repr (pBasisRat h ⟨μ, mem_shapesOfCard.mpr rfl⟩)
    have hval := congr_arg Subtype.val hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    have hpl : (pBasisRat h ⟨μ, mem_shapesOfCard.mpr rfl⟩ : symHomSubmodule n μ.card).1 =
        powerSymmetricR ℚ n μ := by simp [pBasisRat]
    rw [hpl] at hval
    rw [← hval, ← Finset.sum_attach (shapesOfCard μ.card)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hlam : lam.1.card = μ.card := mem_shapesOfCard.mp lam.2
    have hml : (mBasisRat h lam : symHomSubmodule n μ.card).1 = monomialSymmetricR ℚ n lam.1 := by
      simp [mBasisRat]
    rw [hml, Algebra.smul_def, MvPolynomial.algebraMap_eq, mOfP_eq_repr h rfl hlam]
  have hmap := congr_arg (MvPolynomial.map (algebraMap ℚ R)) hrat
  rw [map_powerSymmetricR, map_sum] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_mul, MvPolynomial.map_C, map_monomialSymmetricR]

lemma sum_pOfM_mul_mOfP {n d : ℕ} (hd : d ≤ n) {lam₁ lam₂ : YoungDiagram}
    (h1 : lam₁.card = d) (h2 : lam₂.card = d) :
    ∑ μ ∈ shapesOfCard d, pOfM n lam₁ μ * mOfP n μ lam₂ = if lam₁ = lam₂ then 1 else 0 := by
  have h1' : (mBasisRat hd).repr (mBasisRat hd ⟨lam₁, mem_shapesOfCard.mpr h1⟩) ⟨lam₂, mem_shapesOfCard.mpr h2⟩ =
      if lam₁ = lam₂ then 1 else 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : lam₁ = lam₂
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; exact h (congr_arg Subtype.val h')
  have h2' := (pBasisRat hd).sum_repr (mBasisRat hd ⟨lam₁, mem_shapesOfCard.mpr h1⟩)
  have h3 := congr_arg (fun x => (mBasisRat hd).repr x ⟨lam₂, mem_shapesOfCard.mpr h2⟩) h2'
  rw [h1', map_sum] at h3
  simp only [LinearEquiv.map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  rw [← h3, ← Finset.sum_attach (shapesOfCard d)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hμ : μ.1.card = d := mem_shapesOfCard.mp μ.2
  rw [pOfM_eq_repr hd h1 hμ, mOfP_eq_repr hd hμ h2]

lemma sum_mOfP_mul_pOfM {n d : ℕ} (hd : d ≤ n) {μ₁ μ₂ : YoungDiagram}
    (h1 : μ₁.card = d) (h2 : μ₂.card = d) :
    ∑ lam ∈ shapesOfCard d, mOfP n μ₁ lam * pOfM n lam μ₂ = if μ₁ = μ₂ then 1 else 0 := by
  have h1' : (pBasisRat hd).repr (pBasisRat hd ⟨μ₁, mem_shapesOfCard.mpr h1⟩) ⟨μ₂, mem_shapesOfCard.mpr h2⟩ =
      if μ₁ = μ₂ then 1 else 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : μ₁ = μ₂
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; exact h (congr_arg Subtype.val h')
  have h2' := (mBasisRat hd).sum_repr (pBasisRat hd ⟨μ₁, mem_shapesOfCard.mpr h1⟩)
  have h3 := congr_arg (fun x => (pBasisRat hd).repr x ⟨μ₂, mem_shapesOfCard.mpr h2⟩) h2'
  rw [h1', map_sum] at h3
  simp only [LinearEquiv.map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  rw [← h3, ← Finset.sum_attach (shapesOfCard d)]
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hlam : lam.1.card = d := mem_shapesOfCard.mp lam.2
  rw [mOfP_eq_repr hd h1 hlam, pOfM_eq_repr hd hlam h2]

/-- The unique `ShapeCoefficients` expressing any homogeneous degree-`d` symmetric polynomial
`f : SymmetricPolynomial n` (`d ≤ n`) in the `powerSymmetric` basis. -/
noncomputable def pCoords (n d : ℕ) (f : SymmetricPolynomial n) : ShapeCoefficients :=
  Finsupp.onFinset (shapesOfCard d)
    (fun μ => if μ.card = d then
      ∑ lam ∈ shapesOfCard d,
        MvPolynomial.coeff (shapeToFinsupp n lam) f * algebraMap ℚ Coefficient (pOfM n lam μ)
      else 0)
    (by intro μ hμ; rw [mem_shapesOfCard]; by_contra hne; exact hμ (if_neg hne))

lemma pCoords_apply {n d : ℕ} (f : SymmetricPolynomial n) {μ : YoungDiagram} (hμ : μ.card = d) :
    pCoords n d f μ =
      ∑ lam ∈ shapesOfCard d,
        MvPolynomial.coeff (shapeToFinsupp n lam) f * algebraMap ℚ Coefficient (pOfM n lam μ) := by
  simp [pCoords, hμ]

lemma pCoords_isHomogeneousOf (n d : ℕ) (f : SymmetricPolynomial n) :
    IsHomogeneousOf (pCoords n d f) d := by
  intro μ hμ
  rw [Finsupp.mem_support_iff] at hμ
  by_contra hne
  exact hμ (by simp [pCoords, hne])

lemma eq_sum_powerSymmetric_pCoords {n d : ℕ} (hd : d ≤ n) {f : SymmetricPolynomial n}
    (hsym : f.IsSymmetric) (hhom : f.IsHomogeneous d) :
    f = (pCoords n d f).sum (fun μ a => MvPolynomial.C a * powerSymmetric n μ) := by
  rw [Finsupp.sum_of_support_subset _ (fun μ hμ => mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d f μ hμ)) _ (by simp)]
  conv_lhs => rw [eq_sum_monomialSymmetricR hd hsym hhom]
  trans ∑ lam ∈ shapesOfCard d, ∑ μ ∈ shapesOfCard d,
      MvPolynomial.C (MvPolynomial.coeff (shapeToFinsupp n lam) f * algebraMap ℚ Coefficient (pOfM n lam μ)) *
        powerSymmetric n μ
  · refine Finset.sum_congr rfl fun lam hlam => ?_
    have hlamd : lam.card = d := mem_shapesOfCard.mp hlam
    rw [monomialSymmetricR_eq_sum_powerSymmetricR (R := Coefficient) (h := hlamd.le.trans hd), hlamd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc, ← map_mul, powerSymmetricR_eq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [pCoords_apply f (mem_shapesOfCard.mp hμ), ← Finset.sum_mul, ← map_sum]

lemma sum_powerSymmetric_inj {n d : ℕ} (hd : d ≤ n) {a b : ShapeCoefficients}
    (ha : IsHomogeneousOf a d) (hb : IsHomogeneousOf b d)
    (heq : a.sum (fun μ c => MvPolynomial.C c * powerSymmetric n μ) =
           b.sum (fun μ c => MvPolynomial.C c * powerSymmetric n μ)) :
    a = b := by
  have hsub : ∀ s : ShapeCoefficients, IsHomogeneousOf s d →
      s.sum (fun μ c => MvPolynomial.C c * powerSymmetric n μ) =
        ∑ lam ∈ shapesOfCard d,
          MvPolynomial.C (∑ μ ∈ shapesOfCard d, s μ * algebraMap ℚ Coefficient (mOfP n μ lam)) *
            monomialSymmetric n lam := by
    intro s hs
    rw [Finsupp.sum_of_support_subset _ (fun μ hμ => mem_shapesOfCard.mpr (hs μ hμ)) _ (by simp)]
    trans ∑ μ ∈ shapesOfCard d, ∑ lam ∈ shapesOfCard d,
        MvPolynomial.C (s μ * algebraMap ℚ Coefficient (mOfP n μ lam)) * monomialSymmetric n lam
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμd : μ.card = d := mem_shapesOfCard.mp hμ
      rw [← powerSymmetricR_eq, powerSymmetricR_eq_sum_monomialSymmetricR (R := Coefficient) (h := hμd.le.trans hd),
          hμd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← mul_assoc, ← map_mul, monomialSymmetricR_eq]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← Finset.sum_mul, ← map_sum]
  rw [hsub a ha, hsub b hb] at heq
  have hinj := sum_monomialSymmetricR_inj (R := Coefficient) hd heq
  ext μ
  by_cases hμ : μ.card = d
  · have hcalc : ∀ s : ShapeCoefficients, IsHomogeneousOf s d →
        ∑ lam ∈ shapesOfCard d,
          (∑ ν ∈ shapesOfCard d, s ν * algebraMap ℚ Coefficient (mOfP n ν lam)) *
            algebraMap ℚ Coefficient (pOfM n lam μ) = s μ := by
      intro s _
      trans ∑ ν ∈ shapesOfCard d, s ν *
          algebraMap ℚ Coefficient (∑ lam ∈ shapesOfCard d, mOfP n ν lam * pOfM n lam μ)
      · simp_rw [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      · rw [Finset.sum_eq_single μ]
        · rw [sum_mOfP_mul_pOfM hd hμ hμ, if_pos rfl, map_one, mul_one]
        · intro ν hν hne
          rw [sum_mOfP_mul_pOfM hd (mem_shapesOfCard.mp hν) hμ, if_neg hne, map_zero, mul_zero]
        · intro hn; exact absurd (mem_shapesOfCard.mpr hμ) hn
    rw [← hcalc a ha, ← hcalc b hb]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    rw [hinj lam hlam]
  · have ha0 : a μ = 0 := by by_contra h; exact hμ (ha μ (Finsupp.mem_support_iff.mpr h))
    have hb0 : b μ = 0 := by by_contra h; exact hμ (hb μ (Finsupp.mem_support_iff.mpr h))
    rw [ha0, hb0]

lemma pCoords_unique {n d : ℕ} (hd : d ≤ n) {f : SymmetricPolynomial n} {a : ShapeCoefficients}
    (ha : IsHomogeneousOf a d)
    (heq : f = a.sum (fun μ c => MvPolynomial.C c * powerSymmetric n μ)) :
    a = pCoords n d f := by
  have hsym : f.IsSymmetric := by
    rw [heq]
    apply (symmetricSubalgebra (Fin n) Coefficient).sum_mem
    intro μ _
    exact (MvPolynomial.IsSymmetric.C _).mul (powerSymmetricR_isSymmetric Coefficient n μ)
  have hhom : f.IsHomogeneous d := by
    rw [heq]
    apply MvPolynomial.IsHomogeneous.sum
    intro μ hμ
    dsimp only
    rw [← ha μ hμ, ← powerSymmetricR_eq]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) (a μ)).mul (powerSymmetricR_isHomogeneous Coefficient n μ)
  exact sum_powerSymmetric_inj hd ha (pCoords_isHomogeneousOf n d f)
    (heq.symm.trans (eq_sum_powerSymmetric_pCoords hd hsym hhom))

lemma pCoords_add {n d : ℕ} (f g : SymmetricPolynomial n) :
    pCoords n d (f + g) = pCoords n d f + pCoords n d g := by
  ext μ
  by_cases hμ : μ.card = d
  · simp only [Finsupp.add_apply, pCoords_apply _ hμ, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  · simp [pCoords, hμ]

lemma pCoords_sub {n d : ℕ} (f g : SymmetricPolynomial n) :
    pCoords n d (f - g) = pCoords n d f - pCoords n d g := by
  ext μ
  by_cases hμ : μ.card = d
  · simp only [Finsupp.sub_apply, pCoords_apply _ hμ, MvPolynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]
  · simp [pCoords, hμ]

lemma pCoords_C_mul {n d : ℕ} (c : Coefficient) (f : SymmetricPolynomial n) :
    pCoords n d (MvPolynomial.C c * f) = c • pCoords n d f := by
  ext μ
  by_cases hμ : μ.card = d
  · simp only [Finsupp.smul_apply, smul_eq_mul, pCoords_apply _ hμ, MvPolynomial.coeff_C_mul,
      Finset.mul_sum, mul_assoc]
  · simp [pCoords, hμ]

/-! ### 1.4 `powerPairing` properties & squarefree coefficient of `powerSymmetric` -/

lemma centralizerSize_pos (shape : YoungDiagram) : 0 < centralizerSize shape := by
  unfold centralizerSize
  apply Finset.prod_pos
  intro r hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
  exact Nat.mul_pos (Nat.pow_pos hr0) (Nat.factorial_pos _)

lemma centralizerSize_ne_zero_coeff (shape : YoungDiagram) :
    (centralizerSize shape : Coefficient) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (centralizerSize_pos shape))

lemma powerPairing_comm (a b : ShapeCoefficients) : powerPairing a b = powerPairing b a := by
  classical
  unfold powerPairing
  let S := a.support ∪ b.support
  rw [Finsupp.sum_of_support_subset a Finset.subset_union_left _ (by simp),
      Finsupp.sum_of_support_subset b Finset.subset_union_right _ (by simp)]
  refine Finset.sum_congr rfl fun μ _ => by ring

lemma powerPairing_add_left (a₁ a₂ b : ShapeCoefficients) :
    powerPairing (a₁ + a₂) b = powerPairing a₁ b + powerPairing a₂ b := by
  classical
  unfold powerPairing
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

lemma powerPairing_sub_left (a₁ a₂ b : ShapeCoefficients) :
    powerPairing (a₁ - a₂) b = powerPairing a₁ b - powerPairing a₂ b := by
  classical
  unfold powerPairing
  rw [Finsupp.sum_sub_index]
  intros; ring

lemma powerPairing_smul_left (c : Coefficient) (a b : ShapeCoefficients) :
    powerPairing (c • a) b = c * powerPairing a b := by
  classical
  unfold powerPairing
  rw [Finsupp.sum_smul_index' (by intros; ring), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => by simp only [smul_eq_mul]; ring

lemma powerPairing_add_right (a b₁ b₂ : ShapeCoefficients) :
    powerPairing a (b₁ + b₂) = powerPairing a b₁ + powerPairing a b₂ := by
  rw [powerPairing_comm, powerPairing_add_left, powerPairing_comm b₁, powerPairing_comm b₂]

lemma powerPairing_sub_right (a b₁ b₂ : ShapeCoefficients) :
    powerPairing a (b₁ - b₂) = powerPairing a b₁ - powerPairing a b₂ := by
  rw [powerPairing_comm, powerPairing_sub_left, powerPairing_comm b₁, powerPairing_comm b₂]

lemma powerPairing_smul_right (c : Coefficient) (a b : ShapeCoefficients) :
    powerPairing a (c • b) = c * powerPairing a b := by
  rw [powerPairing_comm, powerPairing_smul_left, powerPairing_comm]

lemma powerPairing_single_left (μ : YoungDiagram) (c : Coefficient) (b : ShapeCoefficients) :
    powerPairing (Finsupp.single μ c) b =
      c * b μ * (centralizerSize μ : Coefficient) * (RatFunc.X : Coefficient) ^ μ.rowLens.length := by
  unfold powerPairing
  rw [Finsupp.sum_single_index (by ring)]

/-- The single-column Young diagram `(1^d)` of size `d`. -/
def singleCol (d : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate d 1) (by
    rw [List.sortedGE_iff_pairwise, List.pairwise_replicate]; exact Or.inr le_rfl)

lemma singleCol_rowLens (d : ℕ) : (singleCol d).rowLens = List.replicate d 1 :=
  YoungDiagram.rowLens_ofRowLens_eq_self (by intro x hx; rw [List.mem_replicate] at hx; omega)

lemma singleCol_card (d : ℕ) : (singleCol d).card = d := by
  rw [card_eq_sum_rowLen]
  have hlen : (singleCol d).rowLens.length = d := by rw [singleCol_rowLens, List.length_replicate]
  rw [hlen]
  trans ∑ _ ∈ Finset.range d, 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < (singleCol d).rowLens.length := by rw [hlen]; exact Finset.mem_range.mp hi
    rw [← YoungDiagram.get_rowLens (h := hi')]
    simp [singleCol_rowLens]
  · simp

/-- The squarefree monomial `x_0 x_1 ... x_{d-1}` exponent (`d ≤ n`). -/
noncomputable def squarefreeExp (n d : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < d then 1 else 0)

@[simp]
lemma squarefreeExp_apply (n d : ℕ) (i : Fin n) :
    squarefreeExp n d i = if i.val < d then 1 else 0 := rfl

lemma coeff_squarefree_powerSymmetric {n d : ℕ} (hd : d ≤ n) {μ : YoungDiagram} (hμ : μ.card = d) :
    MvPolynomial.coeff (squarefreeExp n d) (powerSymmetric n μ) =
      if μ = singleCol d then (d.factorial : Coefficient) else 0 := by
  classical
  by_cases hcol : μ = singleCol d
  · subst hcol
    rw [if_pos rfl, ← powerSymmetricR_eq, powerSymmetricR_eq_list_prod, singleCol_rowLens,
        List.map_replicate, List.prod_replicate, MvPolynomial.psum_one]
    have hpow : (∑ i : Fin n, (MvPolynomial.X i : SymmetricPolynomial n)) ^ d =
        ∑ f : Fin d → Fin n, ∏ k : Fin d, MvPolynomial.X (f k) := by
      rw [Finset.sum_pow']
      simp
    rw [hpow, MvPolynomial.coeff_sum]
    have hterm : ∀ f : Fin d → Fin n,
        MvPolynomial.coeff (squarefreeExp n d) (∏ k : Fin d, (MvPolynomial.X (f k) : SymmetricPolynomial n)) =
          if (Function.Injective f ∧ ∀ k, (f k).val < d) then 1 else 0 := by
      intro f
      have hprod : (∏ k : Fin d, (MvPolynomial.X (f k) : SymmetricPolynomial n)) =
          MvPolynomial.monomial (∑ k : Fin d, Finsupp.single (f k) 1) 1 := by
        have hgen : ∀ s : Finset (Fin d),
            (∏ k ∈ s, (MvPolynomial.X (f k) : SymmetricPolynomial n)) =
              MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (f k) 1) 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
                MvPolynomial.monomial_mul, one_mul]
        exact hgen Finset.univ
      rw [hprod, MvPolynomial.coeff_monomial]
      have hiff : (∑ k : Fin d, Finsupp.single (f k) 1) = squarefreeExp n d ↔
          Function.Injective f ∧ ∀ k, (f k).val < d := by
        constructor
        · intro heq
          have hcount : ∀ i : Fin n, (Finset.univ.filter (fun k : Fin d => f k = i)).card =
              if i.val < d then 1 else 0 := by
            intro i
            have hi := congr_arg (fun g : Fin n →₀ ℕ => g i) heq
            rw [Finsupp.finsetSum_apply, squarefreeExp_apply] at hi
            simp only [Finsupp.single_apply] at hi
            rw [Finset.card_filter]
            simpa only [eq_comm] using hi
          refine ⟨fun k₁ k₂ hfk => ?_, fun k => ?_⟩
          · by_contra hne
            have hge : 2 ≤ (Finset.univ.filter (fun k : Fin d => f k = f k₁)).card := by
              have hsub : ({k₁, k₂} : Finset (Fin d)) ⊆ Finset.univ.filter (fun k => f k = f k₁) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hx with rfl | rfl <;> [rfl; exact hfk.symm]
              calc 2 = ({k₁, k₂} : Finset (Fin d)).card := (Finset.card_pair hne).symm
                _ ≤ _ := Finset.card_le_card hsub
            have hle := hcount (f k₁)
            split_ifs at hle <;> omega
          · by_contra hge
            have h0 := hcount (f k)
            rw [if_neg hge, Finset.card_eq_zero] at h0
            have hmem : k ∈ Finset.univ.filter (fun j : Fin d => f j = f k) := by simp
            rw [h0] at hmem
            exact Finset.notMem_empty k hmem
        · rintro ⟨hinj, hlt⟩
          ext i
          rw [Finsupp.finsetSum_apply, squarefreeExp_apply]
          simp only [Finsupp.single_apply]
          have hcard_eq : ∑ x : Fin d, (if f x = i then 1 else 0) =
              (Finset.univ.filter (fun x : Fin d => f x = i)).card := by
            rw [Finset.card_filter]
          rw [hcard_eq]
          by_cases hi : i.val < d
          · rw [if_pos hi]
            let g : Fin d → Fin d := fun k => ⟨(f k).val, hlt k⟩
            have hginj : Function.Injective g := fun k₁ k₂ h =>
              hinj (Fin.ext (by simpa [g] using congrArg (fun x : Fin d => x.val) h))
            have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
            obtain ⟨k₀, hk₀⟩ := hgsurj ⟨i.val, hi⟩
            have hfk₀ : f k₀ = i := Fin.ext (by simpa [g] using congrArg (fun x : Fin d => x.val) hk₀)
            rw [Finset.card_eq_one]
            refine ⟨k₀, ?_⟩
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hfk => hinj (hfk.trans hfk₀.symm), fun h => h ▸ hfk₀⟩
          · rw [if_neg hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _ hfk
            exact hi (hfk ▸ hlt k)
      simp [hiff]
    simp_rw [hterm, Finset.sum_boole]
    -- Count of injective functions Fin d → {i : Fin n | i.val < d} is d!
    have hcard : (Finset.univ.filter (fun f : Fin d → Fin n => Function.Injective f ∧ ∀ k, (f k).val < d)).card =
        d.factorial := by
      let e : Equiv.Perm (Fin d) ≃ {f : Fin d → Fin n // Function.Injective f ∧ ∀ k, (f k).val < d} :=
        { toFun := fun σ => ⟨fun k => ⟨(σ k).val, (σ k).isLt.trans_le hd⟩,
            fun k₁ k₂ h => σ.injective (Fin.ext (by simpa using congrArg (fun x : Fin n => x.val) h)),
            fun k => (σ k).isLt⟩
          invFun := fun f => Equiv.ofBijective (fun k => ⟨(f.1 k).val, f.2.2 k⟩)
            (Finite.injective_iff_bijective.mp fun k₁ k₂ h =>
              f.2.1 (Fin.ext (by simpa using congrArg (fun x : Fin d => x.val) h)))
          left_inv := fun σ => by ext k; rfl
          right_inv := fun f => by ext k; rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
    rw [hcard]
  · rw [if_neg hcol]
    -- Since μ ≠ singleCol d and μ.card = d, μ must have a row of length ≥ 2!
    have hrow2 : ∃ r < μ.rowLens.length, 2 ≤ μ.rowLen r := by
      by_contra hall
      push Not at hall
      apply hcol
      have hlen : μ.rowLens.length = d := by
        have hsum := card_eq_sum_rowLen μ
        rw [hμ] at hsum
        have heq1 : ∀ r ∈ Finset.range μ.rowLens.length, μ.rowLen r = 1 := fun r hr => by
          have hrlt := Finset.mem_range.mp hr
          have hpos := lt_rowLens_length_iff.mp hrlt
          have hle := hall r hrlt
          omega
        rw [Finset.sum_congr rfl heq1] at hsum
        simpa using hsum.symm
      apply ext_rowLen
      intro i
      by_cases hi : i < d
      · have hi1 : i < μ.rowLens.length := by omega
        have hpos := lt_rowLens_length_iff.mp hi1
        have hle := hall i hi1
        have hi2 : i < (singleCol d).rowLens.length := by rw [singleCol_rowLens, List.length_replicate]; exact hi
        rw [← YoungDiagram.get_rowLens (h := hi2)]
        simp only [singleCol_rowLens, List.getElem_replicate]
        omega
      · rw [rowLen_eq_zero_of_ge (by omega), rowLen_eq_zero_of_ge (by rw [singleCol_rowLens, List.length_replicate]; omega)]
    obtain ⟨r₀, hr₀, hge2⟩ := hrow2
    unfold powerSymmetric
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hr₀)]
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : ¬ (μ.rowLen r₀ ≤ squarefreeExp n d i) := by
      have h1 : squarefreeExp n d i ≤ 1 := by
        rw [squarefreeExp_apply]; split_ifs <;> omega
      omega
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with ha
    · exfalso
      have hge : μ.rowLen r₀ ≤ (ab.1 + ab.2) i := by
        rw [← ha, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      rw [hab] at hge
      exact hle hge
    · exact zero_mul _

/-! ### 1.5 Exact geometric characterization of `Pivot s t h` -/

lemma ratFunc_X_add_nat_eq_iff {a₁ b₁ a₂ b₂ : ℕ}
    (h : (RatFunc.X : Coefficient) * (a₁ : Coefficient) + (b₁ : Coefficient) =
         (RatFunc.X : Coefficient) * (a₂ : Coefficient) + (b₂ : Coefficient)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hpoly : algebraMap (Polynomial ℚ) Coefficient (Polynomial.X * Polynomial.C (a₁ : ℚ) + Polynomial.C (b₁ : ℚ)) =
               algebraMap (Polynomial ℚ) Coefficient (Polynomial.X * Polynomial.C (a₂ : ℚ) + Polynomial.C (b₂ : ℚ)) := by
    simpa [map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have heq := IsFractionRing.injective (Polynomial ℚ) Coefficient hpoly
  have hc1 := congr_arg (fun p => p.coeff 1) heq
  have hc0 := congr_arg (fun p => p.coeff 0) heq
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C] at hc1 hc0
  exact ⟨by simpa using hc1, by simpa using hc0⟩

/-- Exact combinatorial structure of `Pivot s t h`. -/
lemma pivot_structure {s t : YoungDiagram} {h : Coefficient} (hp : Pivot s t h) :
    ∃ r₀ r₁ c₀ c₁ : ℕ,
      r₀ < r₁ ∧ c₀ < c₁ ∧
      s.rowLen r₀ = c₁ ∧ t.rowLen r₀ = c₁ + 1 ∧
      s.rowLen r₁ = c₀ + 1 ∧ t.rowLen r₁ = c₀ ∧
      (∀ r, r ≠ r₀ → r ≠ r₁ → s.rowLen r = t.rowLen r) ∧
      (∀ r, r < r₀ → c₁ < s.rowLen r) ∧
      (∀ r, r₁ < r → s.rowLen r ≤ c₀) ∧
      h = (RatFunc.X : Coefficient) * ((c₁ - c₀ : ℕ) : Coefficient) + ((r₁ - r₀ : ℕ) : Coefficient) := by
  rcases hp with ⟨hcard_st, hcard_ts, b, hbs, hbt, hhs, hht⟩
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_st
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_ts
  have hu_mem : u ∈ s.cells ∧ u ∉ t.cells := by
    have : u ∈ s.cells \ t.cells := by rw [hu]; exact Finset.mem_singleton_self u
    exact Finset.mem_sdiff.mp this
  have hv_mem : v ∈ t.cells ∧ v ∉ s.cells := by
    have : v ∈ t.cells \ s.cells := by rw [hv]; exact Finset.mem_singleton_self v
    exact Finset.mem_sdiff.mp this
  have hcell_iff : ∀ x, x ∈ t.cells ↔ (x ∈ s.cells ∧ x ≠ u) ∨ x = v := by
    intro x
    constructor
    · intro hxt
      by_cases hxs : x ∈ s.cells
      · left; exact ⟨hxs, fun hxu => hu_mem.2 (hxu ▸ hxt)⟩
      · right
        have : x ∈ t.cells \ s.cells := Finset.mem_sdiff.mpr ⟨hxt, hxs⟩
        rw [hv, Finset.mem_singleton] at this
        exact this
    · rintro (⟨hxs, hxu⟩ | rfl)
      · by_contra hxt
        have : x ∈ s.cells \ t.cells := Finset.mem_sdiff.mpr ⟨hxs, hxt⟩
        rw [hu, Finset.mem_singleton] at this
        exact hxu this
      · exact hv_mem.1
  -- Extract arm and leg equalities from `hook s b true = hook t b false`
  have hhook_eq : hook s b true = hook t b false := hhs.trans hht.symm
  simp only [hook, ↓reduceIte, Bool.false_eq_true] at hhook_eq
  have hhook_norm : (RatFunc.X : Coefficient) * ((arm s b + 1 : ℕ) : Coefficient) + (leg s b : Coefficient) =
      (RatFunc.X : Coefficient) * (arm t b : Coefficient) + ((leg t b + 1 : ℕ) : Coefficient) := by
    push_cast; linear_combination hhook_eq
  obtain ⟨harm, hleg⟩ := ratFunc_X_add_nat_eq_iff hhook_norm
  have hbs' : b ∈ s := hbs
  have hbt' : b ∈ t := hbt
  have hb_row_s : b.2 < s.rowLen b.1 := YoungDiagram.mem_iff_lt_rowLen.mp hbs'
  have hb_row_t : b.2 < t.rowLen b.1 := YoungDiagram.mem_iff_lt_rowLen.mp hbt'
  have hb_col_s : b.1 < s.colLen b.2 := YoungDiagram.mem_iff_lt_colLen.mp hbs'
  have hb_col_t : b.1 < t.colLen b.2 := YoungDiagram.mem_iff_lt_colLen.mp hbt'
  have hrow_b : t.rowLen b.1 = s.rowLen b.1 + 1 := by
    unfold arm at harm; omega
  have hcol_b : s.colLen b.2 = t.colLen b.2 + 1 := by
    unfold leg at hleg; omega
  -- Therefore `(b.1, s.rowLen b.1) ∈ t \ s`, so `v = (b.1, s.rowLen b.1)`!
  have hv_eq : v = (b.1, s.rowLen b.1) := by
    have hmem_t : (b.1, s.rowLen b.1) ∈ t.cells := by
      change (b.1, s.rowLen b.1) ∈ t
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hnot_s : (b.1, s.rowLen b.1) ∉ s.cells := by
      change (b.1, s.rowLen b.1) ∉ s
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hdiff : (b.1, s.rowLen b.1) ∈ t.cells \ s.cells := Finset.mem_sdiff.mpr ⟨hmem_t, hnot_s⟩
    rw [hv, Finset.mem_singleton] at hdiff
    exact hdiff.symm
  -- Similarly `(t.colLen b.2, b.2) ∈ s \ t`, so `u = (t.colLen b.2, b.2)`!
  have hu_eq : u = (t.colLen b.2, b.2) := by
    have hmem_s : (t.colLen b.2, b.2) ∈ s.cells := by
      change (t.colLen b.2, b.2) ∈ s
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hnot_t : (t.colLen b.2, b.2) ∉ t.cells := by
      change (t.colLen b.2, b.2) ∉ t
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hdiff : (t.colLen b.2, b.2) ∈ s.cells \ t.cells := Finset.mem_sdiff.mpr ⟨hmem_s, hnot_t⟩
    rw [hu, Finset.mem_singleton] at hdiff
    exact hdiff.symm
  refine ⟨b.1, t.colLen b.2, b.2, s.rowLen b.1, hb_col_t, hb_row_s, rfl, hrow_b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- s.rowLen (t.colLen b.2) = b.2 + 1
    have hmem : (t.colLen b.2, b.2) ∈ s := hu_eq ▸ hu_mem.1
    have hlt : b.2 < s.rowLen (t.colLen b.2) := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    by_contra hne
    have hmem2 : (t.colLen b.2, b.2 + 1) ∈ s.cells := by
      change (t.colLen b.2, b.2 + 1) ∈ s
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hne_u : (t.colLen b.2, b.2 + 1) ≠ u := by rw [hu_eq]; simp
    have hmem2_t : (t.colLen b.2, b.2 + 1) ∈ t := (hcell_iff _).mpr (Or.inl ⟨hmem2, hne_u⟩)
    have hu_t : (t.colLen b.2, b.2) ∈ t := t.up_left_mem le_rfl (Nat.le_succ _) hmem2_t
    exact hu_mem.2 (hu_eq ▸ hu_t)
  · -- t.rowLen (t.colLen b.2) = b.2
    have hnot : (t.colLen b.2, b.2) ∉ t := hu_eq ▸ hu_mem.2
    have hle : t.rowLen (t.colLen b.2) ≤ b.2 := by
      rw [YoungDiagram.mem_iff_lt_rowLen] at hnot; omega
    by_contra hne
    have hlt : t.rowLen (t.colLen b.2) < b.2 := by omega
    have hmem_s : (t.colLen b.2, t.rowLen (t.colLen b.2)) ∈ s.cells := by
      change (t.colLen b.2, t.rowLen (t.colLen b.2)) ∈ s
      have hmem_u : (t.colLen b.2, b.2) ∈ s := hu_eq ▸ hu_mem.1
      exact s.up_left_mem le_rfl hlt.le hmem_u
    have hne_u : (t.colLen b.2, t.rowLen (t.colLen b.2)) ≠ u := by rw [hu_eq]; intro h; simp at h; omega
    have hmem_t : (t.colLen b.2, t.rowLen (t.colLen b.2)) ∈ t := (hcell_iff _).mpr (Or.inl ⟨hmem_s, hne_u⟩)
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hmem_t)
  · -- unchanged rows
    intro r hr0 hr1
    have hiff : ∀ j, (r, j) ∈ s ↔ (r, j) ∈ t := fun j => by
      have hne_u : (r, j) ≠ u := by rw [hu_eq]; intro h; exact hr1 (congr_arg Prod.fst h)
      have hne_v : (r, j) ≠ v := by rw [hv_eq]; intro h; exact hr0 (congr_arg Prod.fst h)
      change (r, j) ∈ s.cells ↔ (r, j) ∈ t.cells
      rw [hcell_iff]
      simp [hne_u, hne_v]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (r, s.rowLen r) ∈ t := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ((hiff _).mpr h1))
    · have h1 : (r, t.rowLen r) ∈ s := YoungDiagram.mem_iff_lt_rowLen.mpr hgt
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ((hiff _).mp h1))
  · -- r < b.1 → s.rowLen b.1 < s.rowLen r
    intro r hr
    have hv_t : (b.1, s.rowLen b.1) ∈ t := hv_eq ▸ hv_mem.1
    have hr_t : (r, s.rowLen b.1) ∈ t.cells := t.up_left_mem hr.le le_rfl hv_t
    have hne_v : (r, s.rowLen b.1) ≠ v := by rw [hv_eq]; intro h; have := congr_arg Prod.fst h; omega
    have hr_s : (r, s.rowLen b.1) ∈ s := by
      rcases (hcell_iff _).mp hr_t with ⟨hxs, _⟩ | hxv
      · exact hxs
      · exact absurd hxv hne_v
    exact YoungDiagram.mem_iff_lt_rowLen.mp hr_s
  · -- t.colLen b.2 < r → s.rowLen r ≤ b.2
    intro r hr
    by_contra hgt
    push Not at hgt
    have hr_s : (r, b.2) ∈ s.cells := YoungDiagram.mem_iff_lt_rowLen.mpr hgt
    have hne_u : (r, b.2) ≠ u := by rw [hu_eq]; intro h; have := congr_arg Prod.fst h; omega
    have hr_t : (r, b.2) ∈ t := (hcell_iff _).mpr (Or.inl ⟨hr_s, hne_u⟩)
    have hcol : r < t.colLen b.2 := YoungDiagram.mem_iff_lt_colLen.mp hr_t
    omega
  · -- h = X * (c1 - c0) + (r1 - r0)
    rw [← hhs]
    simp only [hook, ↓reduceIte, arm, leg]
    have ha : s.rowLen b.1 - (b.2 + 1) + 1 = s.rowLen b.1 - b.2 := by omega
    have hl : s.colLen b.2 - (b.1 + 1) = t.colLen b.2 - b.1 := by omega
    rw [← hl]
    have hcast : ((s.rowLen b.1 - (b.2 + 1) : ℕ) : Coefficient) + 1 = ((s.rowLen b.1 - b.2 : ℕ) : Coefficient) := by
      exact_mod_cast ha
    rw [hcast]

end Section1

/-!
## Section 2: Sekiguchi–Debiard Operator & Cauchy Kernel Symmetry
-/

section Section2
open MvPolynomial Finset

/-! ### 2.1 Cauchy Determinant Formula -/

/-- The Cauchy determinant identity:
`det (1 / (1 - x_i y_j)) = (∏_{i<j} (x_j - x_i)) * (∏_{i<j} (y_j - y_i)) / ∏_{i,j} (1 - x_i y_j)`. -/
lemma det_cauchy_one_sub {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K)
    (h : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    Matrix.det (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j - y i)) /
      (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Step 1: Subtract column 0 from columns j.succ (column ops preserving det)
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j => (1 - x i * y j)⁻¹
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j =>
        if j = 0 then (1 - x i * y 0)⁻¹
        else (1 - x i * y j)⁻¹ - (1 - x i * y 0)⁻¹
    have hAB : A.det = B.det := by
      -- Multiply A on the right by upper-triangular unipotent matrix U:
      -- U_{0, j} = -1 for j ≠ 0, U_{j, j} = 1, else 0. det U = 1!
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
        Matrix.of fun k j => if k = j then 1 else if k = 0 then -1 else 0
      have hU_tri : U.BlockTriangular id := by
        intro i j hij
        simp only [id_eq] at hij
        have hne : i ≠ j := ne_of_gt hij
        have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero j.val hij
        simp [U, hne, hi0]
      have hU_det : U.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hU_tri]
        simp [U]
      have hAU : A * U = B := by
        ext i j
        rw [Matrix.mul_apply]
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_eq_single 0]
          · simp [A, B, U]
          · intro k _ hk; simp [U, hk]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase 0).erase j, A i k * U k j = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            simp [U, hk1.1, hk2.1]
          rw [hrest, add_zero]
          simp [A, B, U, hj, Ne.symm hj, sub_eq_add_neg, add_comm]
      rw [← mul_one A.det, ← hU_det, ← Matrix.det_mul, hAU]
    -- Step 2: Subtract `(1 - x 0 * y 0) / (1 - x i * y 0)` times row 0 from row i (i ≠ 0)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i k =>
        if i = k then 1
        else if k = 0 then -((1 - x 0 * y 0) / (1 - x i * y 0))
        else 0
    have hLT_tri : L.transpose.BlockTriangular id := by
      intro i j hij
      simp only [id_eq] at hij
      have hne : j ≠ i := ne_of_lt hij
      have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero j.val hij
      simp [L, Matrix.transpose_apply, hne, hi0]
    have hL_det : L.det = 1 := by
      rw [← Matrix.det_transpose L, Matrix.det_of_isUpperTriangular hLT_tri]
      simp [L, Matrix.transpose_apply]
    let C := L * B
    have hBC : B.det = C.det := by
      rw [← one_mul B.det, ← hL_det, ← Matrix.det_mul]
    have hC0 : ∀ j : Fin (n + 1), C 0 j = B 0 j := by
      intro j
      dsimp only [C]
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [L]
      · intro k _ hk; simp [L, hk, Ne.symm hk]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hCi0 : ∀ i : Fin n, C i.succ 0 = 0 := by
      intro i
      dsimp only [C]
      rw [Matrix.mul_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ i.succ⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase 0).erase i.succ, L i.succ k * B k 0 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 := Finset.mem_erase.mp hk
        have hk2 := Finset.mem_erase.mp hk1.2
        simp [L, hk2.1, Ne.symm hk1.1]
      rw [hrest, add_zero]
      simp only [L, B, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      have h00 := h 0 0
      have hi0 := h i.succ 0
      field_simp
      ring
    have hCij : ∀ i j : Fin n,
        C i.succ j.succ =
          ((x i.succ - x 0) / (1 - x i.succ * y 0)) *
          ((y j.succ - y 0) / (1 - x 0 * y j.succ)) *
          (1 - x i.succ * y j.succ)⁻¹ := by
      intro i j
      dsimp only [C]
      rw [Matrix.mul_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ i.succ⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase 0).erase i.succ, L i.succ k * B k j.succ = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 := Finset.mem_erase.mp hk
        have hk2 := Finset.mem_erase.mp hk1.2
        simp [L, hk2.1, Ne.symm hk1.1]
      rw [hrest, add_zero]
      simp only [L, B, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      have h00 := h 0 0
      have hi0 := h i.succ 0
      have hi0' : 1 - y 0 * x i.succ ≠ 0 := by rwa [mul_comm]
      have h0j := h 0 j.succ
      have hij := h i.succ j.succ
      field_simp [h00, hi0, hi0', h0j, hij]
      ring
    -- Expand `det C` along column 0 (wait: `det_succ_column_zero`!)
    have hCdet : C.det = (1 - x 0 * y 0)⁻¹ * (C.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
      · simp [hC0, B, Fin.succAbove_zero]
      · intro i _ hi
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        simp [hCi0 k]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    -- Factor out row & column scalars from `C.submatrix Fin.succ Fin.succ`
    have hsub : C.submatrix Fin.succ Fin.succ =
        Matrix.of fun i j : Fin n =>
          ((x i.succ - x 0) / (1 - x i.succ * y 0)) *
            (((y j.succ - y 0) / (1 - x 0 * y j.succ)) * (1 - x i.succ * y j.succ)⁻¹) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply, hCij]; ring
    have hdet_sub : (C.submatrix Fin.succ Fin.succ).det =
        (∏ i : Fin n, (x i.succ - x 0) / (1 - x i.succ * y 0)) *
        (∏ j : Fin n, (y j.succ - y 0) / (1 - x 0 * y j.succ)) *
        (Matrix.of fun i j : Fin n => (1 - x i.succ * y j.succ)⁻¹).det := by
      let M0 : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (1 - x i.succ * y j.succ)⁻¹
      let M1 : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ((y j.succ - y 0) / (1 - x 0 * y j.succ)) * M0 i j
      have hsub' : C.submatrix Fin.succ Fin.succ =
          Matrix.of fun i j : Fin n => ((x i.succ - x 0) / (1 - x i.succ * y 0)) * M1 i j := by
        ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply, M1, M0, hCij]; ring
      rw [hsub', Matrix.det_mul_column, Matrix.det_mul_row]
      ring
    have hih : (Matrix.of fun i j : Fin n => (1 - x i.succ * y j.succ)⁻¹).det =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j.succ - x i.succ)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j.succ - y i.succ)) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)) :=
      ih (fun i => x i.succ) (fun j => y j.succ) (fun i j => h i.succ j.succ)
    rw [show (Matrix.of fun i j : Fin (n + 1) => (1 - x i * y j)⁻¹) = A from rfl,
        hAB, hBC, hCdet, hdet_sub, hih]
    simp only [Finset.prod_div_distrib]
    have hprod_x : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x j - x i)) =
        (∏ i : Fin n, (x i.succ - x 0)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j.succ - x i.succ)) := by
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
      simp [Fin.prod_Ioi_succ]
    have hprod_y : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (y j - y i)) =
        (∏ j : Fin n, (y j.succ - y 0)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j.succ - y i.succ)) := by
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
      simp [Fin.prod_Ioi_succ]
    have hprod_xy : (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 - x i * y j)) =
        (1 - x 0 * y 0) * (∏ j : Fin n, (1 - x 0 * y j.succ)) *
        (∏ i : Fin n, (1 - x i.succ * y 0)) *
        (∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
      ring
    rw [hprod_x, hprod_y, hprod_xy]
    have hne0 : 1 - x 0 * y 0 ≠ 0 := h 0 0
    have hnex : (∏ i : Fin n, (1 - x i.succ * y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => h i.succ 0
    have hney : (∏ j : Fin n, (1 - x 0 * y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => h 0 j.succ
    have hnexy : (∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => h i.succ j.succ
    field_simp

/-! ### 2.2 Euler Derivations on `MvPolynomial` and its `FractionRing` -/

/-- Euler derivation `x_s * ∂/∂x_s` on `MvPolynomial σ K`. -/
def eulerPoly {σ K : Type*} [CommRing K] (s : σ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  MvPolynomial.X s * MvPolynomial.pderiv s p

lemma eulerPoly_add {σ K : Type*} [CommRing K] (s : σ) (p q : MvPolynomial σ K) :
    eulerPoly s (p + q) = eulerPoly s p + eulerPoly s q := by
  simp [eulerPoly, map_add, mul_add]

lemma eulerPoly_sub {σ K : Type*} [CommRing K] (s : σ) (p q : MvPolynomial σ K) :
    eulerPoly s (p - q) = eulerPoly s p - eulerPoly s q := by
  simp [eulerPoly, map_sub, mul_sub]

lemma eulerPoly_mul {σ K : Type*} [CommRing K] (s : σ) (p q : MvPolynomial σ K) :
    eulerPoly s (p * q) = eulerPoly s p * q + p * eulerPoly s q := by
  simp only [eulerPoly, MvPolynomial.pderiv_mul]
  ring

lemma eulerPoly_C {σ K : Type*} [CommRing K] (s : σ) (c : K) :
    eulerPoly s (MvPolynomial.C c) = 0 := by
  simp [eulerPoly]

lemma eulerPoly_X {σ K : Type*} [CommRing K] (s t : σ) :
    eulerPoly s (MvPolynomial.X t : MvPolynomial σ K) = if t = s then MvPolynomial.X s else 0 := by
  by_cases h : t = s
  · subst h; simp [eulerPoly]
  · simp [eulerPoly, h]

lemma eulerPoly_monomial {σ K : Type*} [CommRing K] (s : σ) (e : σ →₀ ℕ) (c : K) :
    eulerPoly s (MvPolynomial.monomial e c) = (e s : K) • MvPolynomial.monomial e c := by
  rw [eulerPoly, MvPolynomial.X_mul_pderiv_monomial, smul_monomial, smul_monomial, nsmul_eq_mul,
      smul_eq_mul]

/-- Lift `eulerPoly s` to a derivation on `FractionRing (MvPolynomial σ K)`. -/
def eulerFrac {σ K : Type*} [Field K] (s : σ) (x : FractionRing (MvPolynomial σ K)) :
    FractionRing (MvPolynomial σ K) :=
  Localization.liftOn x
    (fun (p : MvPolynomial σ K) (q : nonZeroDivisors (MvPolynomial σ K)) =>
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
        (eulerPoly s p * q.1 - p * eulerPoly s q.1) /
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1) ^ 2)
    (by
      intro p₁ p₂ q₁ q₂ hrel
      rw [Localization.r_iff_exists] at hrel
      obtain ⟨c, hc⟩ := hrel
      have hq1 : (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q₁.1) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2 : (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q₂.1) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      have hceq : c.1 * (p₁ * q₂.1) = c.1 * (p₂ * q₁.1) := by simpa [mul_assoc, mul_comm, mul_left_comm] using hc
      have hpq : p₁ * q₂.1 = p₂ * q₁.1 := mul_left_cancel₀ (nonZeroDivisors.ne_zero c.2) hceq
      have hdiff := congr_arg (eulerPoly s) hpq
      simp only [eulerPoly_mul] at hdiff
      have hpoly : (eulerPoly s p₁ * q₁.1 - p₁ * eulerPoly s q₁.1) * q₂.1 ^ 2 =
          (eulerPoly s p₂ * q₂.1 - p₂ * eulerPoly s q₂.1) * q₁.1 ^ 2 := by
        have h1 : (eulerPoly s p₁ * q₂.1 + p₁ * eulerPoly s q₂.1) * (q₁.1 * q₂.1) =
            (eulerPoly s p₂ * q₁.1 + p₂ * eulerPoly s q₁.1) * (q₁.1 * q₂.1) := by
          rw [hdiff]
        linear_combination h1 - (eulerPoly s q₂.1 * q₁.1 + eulerPoly s q₁.1 * q₂.1) * hpq
      rw [div_eq_div_iff (pow_ne_zero 2 hq1) (pow_ne_zero 2 hq2)]
      have hmap := congr_arg (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) hpoly
      simpa [map_mul, map_pow] using hmap)

lemma eulerFrac_mk {σ K : Type*} [Field K] (s : σ) (p : MvPolynomial σ K)
    (q : nonZeroDivisors (MvPolynomial σ K)) :
    eulerFrac s (Localization.mk p q) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
        (eulerPoly s p * q.1 - p * eulerPoly s q.1) /
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1) ^ 2 := by
  unfold eulerFrac
  exact Localization.liftOn_mk _ _ p q

lemma eulerFrac_algebraMap {σ K : Type*} [Field K] (s : σ) (p : MvPolynomial σ K) :
    eulerFrac s (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (eulerPoly s p) := by
  have hmk : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p = Localization.mk p 1 :=
    (Localization.mk_one_eq_algebraMap p).symm
  rw [hmk, eulerFrac_mk]
  have he1 : eulerPoly s (1 : MvPolynomial σ K) = 0 := by simp [eulerPoly]
  simp [he1]

lemma eulerFrac_zero {σ K : Type*} [Field K] (s : σ) :
    eulerFrac s (0 : FractionRing (MvPolynomial σ K)) = 0 := by
  rw [← map_zero (algebraMap (MvPolynomial σ K) _), eulerFrac_algebraMap]
  simp [eulerPoly]

lemma eulerFrac_one {σ K : Type*} [Field K] (s : σ) :
    eulerFrac s (1 : FractionRing (MvPolynomial σ K)) = 0 := by
  rw [← map_one (algebraMap (MvPolynomial σ K) _), eulerFrac_algebraMap]
  simp [eulerPoly]

lemma eulerFrac_add {σ K : Type*} [Field K] (s : σ)
    (a b : FractionRing (MvPolynomial σ K)) :
    eulerFrac s (a + b) = eulerFrac s a + eulerFrac s b := by
  induction a using Localization.induction_on with | _ pq =>
  induction b using Localization.induction_on with | _ rs =>
  rcases pq with ⟨p, q⟩; rcases rs with ⟨r, t⟩
  rw [Localization.add_mk, eulerFrac_mk, eulerFrac_mk, eulerFrac_mk]
  have hq : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
  have ht : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) t.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2
  simp only [Submonoid.coe_mul, eulerPoly_add, eulerPoly_mul, map_add, map_sub, map_mul]
  field_simp
  ring

lemma eulerFrac_mul {σ K : Type*} [Field K] (s : σ)
    (a b : FractionRing (MvPolynomial σ K)) :
    eulerFrac s (a * b) = eulerFrac s a * b + a * eulerFrac s b := by
  induction a using Localization.induction_on with | _ pq =>
  induction b using Localization.induction_on with | _ rs =>
  rcases pq with ⟨p, q⟩; rcases rs with ⟨r, t⟩
  rw [Localization.mk_mul, eulerFrac_mk, eulerFrac_mk, eulerFrac_mk]
  have hq : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
  have ht : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) t.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2
  have ha : Localization.mk p q = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p /
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have hb : Localization.mk r t = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) r /
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) t.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [ha, hb]
  simp only [Submonoid.coe_mul, eulerPoly_mul, map_add, map_sub, map_mul]
  field_simp
  ring

lemma eulerFrac_neg {σ K : Type*} [Field K] (s : σ) (a : FractionRing (MvPolynomial σ K)) :
    eulerFrac s (-a) = -eulerFrac s a := by
  have h := eulerFrac_add s a (-a)
  rw [add_neg_cancel, eulerFrac_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma eulerFrac_sub {σ K : Type*} [Field K] (s : σ) (a b : FractionRing (MvPolynomial σ K)) :
    eulerFrac s (a - b) = eulerFrac s a - eulerFrac s b := by
  rw [sub_eq_add_neg, eulerFrac_add, eulerFrac_neg, ← sub_eq_add_neg]

lemma eulerFrac_inv {σ K : Type*} [Field K] (s : σ) {a : FractionRing (MvPolynomial σ K)}
    (ha : a ≠ 0) :
    eulerFrac s a⁻¹ = -eulerFrac s a / a ^ 2 := by
  have h := eulerFrac_mul s a a⁻¹
  rw [mul_inv_cancel₀ ha, eulerFrac_one] at h
  have h1 : a * eulerFrac s a⁻¹ = -eulerFrac s a * a⁻¹ := by linear_combination -h
  rw [eq_div_iff (pow_ne_zero 2 ha)]
  calc eulerFrac s a⁻¹ * a ^ 2 = a * (a * eulerFrac s a⁻¹) := by ring
    _ = a * (-eulerFrac s a * a⁻¹) := by rw [h1]
    _ = -eulerFrac s a := by field_simp [ha]

lemma eulerFrac_sum {σ K ι : Type*} [Field K] (s : σ) (S : Finset ι)
    (f : ι → FractionRing (MvPolynomial σ K)) :
    eulerFrac s (∑ i ∈ S, f i) = ∑ i ∈ S, eulerFrac s (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [eulerFrac_zero]
  | insert a S ha ih => simp [Finset.sum_insert ha, eulerFrac_add, ih]

lemma eulerFrac_prod_div {σ K ι : Type*} [Field K] (s : σ) (S : Finset ι)
    (f : ι → FractionRing (MvPolynomial σ K)) (hf : ∀ i ∈ S, f i ≠ 0) :
    eulerFrac s (∏ i ∈ S, f i) = (∑ i ∈ S, eulerFrac s (f i) / f i) * ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp [eulerFrac_one]
  | insert a S ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, eulerFrac_mul, ih hfS]
    field_simp [hfa]

/-- Apply a finite list of shifted Euler operators `∏_{s ∈ l} (c s + eulerFrac s)` to an element. -/
def applyShiftList {σ K : Type*} [Field K] (c : σ → FractionRing (MvPolynomial σ K)) :
    List σ → FractionRing (MvPolynomial σ K) → FractionRing (MvPolynomial σ K)
  | [], a => a
  | s :: l, a =>
      let b := applyShiftList c l a
      c s * b + eulerFrac s b

lemma applyShiftList_add {σ K : Type*} [Field K] (c : σ → FractionRing (MvPolynomial σ K))
    (l : List σ) (a b : FractionRing (MvPolynomial σ K)) :
    applyShiftList c l (a + b) = applyShiftList c l a + applyShiftList c l b := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [applyShiftList, ih, mul_add, eulerFrac_add]; ring

lemma applyShiftList_sum {σ K ι : Type*} [Field K] (c : σ → FractionRing (MvPolynomial σ K))
    (l : List σ) (S : Finset ι) (f : ι → FractionRing (MvPolynomial σ K)) :
    applyShiftList c l (∑ i ∈ S, f i) = ∑ i ∈ S, applyShiftList c l (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction l with
    | nil => rfl
    | cons s l ih => simp [applyShiftList, ih, eulerFrac_zero]
  | insert a S ha ih => simp [Finset.sum_insert ha, applyShiftList_add, ih]

lemma applyShiftList_const_mul {σ K : Type*} [Field K] (c : σ → FractionRing (MvPolynomial σ K))
    (l : List σ) (k a : FractionRing (MvPolynomial σ K))
    (hk : ∀ s ∈ l, eulerFrac s k = 0) :
    applyShiftList c l (k * a) = k * applyShiftList c l a := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [applyShiftList]
    rw [ih (fun t ht => hk t (List.mem_cons_of_mem s ht)), eulerFrac_mul,
        hk s (List.mem_cons_self), zero_mul, zero_add]
    ring

lemma applyShiftList_zsmul {σ K : Type*} [Field K] (c : σ → FractionRing (MvPolynomial σ K))
    (l : List σ) (z : ℤ) (a : FractionRing (MvPolynomial σ K)) :
    applyShiftList c l (z • a) = z • applyShiftList c l a := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  apply applyShiftList_const_mul
  intro s _
  have hz : (z : FractionRing (MvPolynomial σ K)) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.C (z : K)) := by
    simp
  rw [hz, eulerFrac_algebraMap, eulerPoly_C, map_zero]

lemma eulerPoly_comm {σ K : Type*} [CommRing K] (s t : σ) (p : MvPolynomial σ K) :
    eulerPoly s (eulerPoly t p) = eulerPoly t (eulerPoly s p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [eulerPoly_add, hp, hq]
  | monomial e c =>
    simp only [eulerPoly_monomial, smul_monomial, smul_eq_mul]
    congr 1; ring

lemma eulerFrac_comm {σ K : Type*} [Field K] (s t : σ) (a : FractionRing (MvPolynomial σ K)) :
    eulerFrac s (eulerFrac t a) = eulerFrac t (eulerFrac s a) := by
  induction a using Localization.induction_on with | _ pq =>
  rcases pq with ⟨p, q⟩
  have hq : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
  have hmk : Localization.mk p q = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p *
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1)⁻¹ := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, div_eq_mul_inv]
  rw [hmk]
  -- Expand using Leibniz rule + inv rule!
  have hstep : ∀ u v : σ,
      eulerFrac u (eulerFrac v (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p *
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1)⁻¹)) =
      (algebraMap _ _ (eulerPoly u (eulerPoly v p)) * algebraMap _ _ q.1 ^ 2 -
       algebraMap _ _ (eulerPoly u p) * algebraMap _ _ (eulerPoly v q.1) * algebraMap _ _ q.1 -
       algebraMap _ _ (eulerPoly v p) * algebraMap _ _ (eulerPoly u q.1) * algebraMap _ _ q.1 -
       algebraMap _ _ p * algebraMap _ _ (eulerPoly u (eulerPoly v q.1)) * algebraMap _ _ q.1 +
       2 * algebraMap _ _ p * algebraMap _ _ (eulerPoly u q.1) * algebraMap _ _ (eulerPoly v q.1)) /
      algebraMap _ _ q.1 ^ 3 := by
    intro u v
    simp only [eulerFrac_mul, eulerFrac_inv _ hq, eulerFrac_algebraMap, eulerFrac_add]
    have hpow2 : (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 hq
    have hdiv : ∀ x y : FractionRing (MvPolynomial σ K), y ≠ 0 →
        eulerFrac u (x / y) = (eulerFrac u x * y - x * eulerFrac u y) / y ^ 2 := fun x y hy => by
      rw [div_eq_mul_inv, eulerFrac_mul, eulerFrac_inv _ hy]; field_simp; ring
    have hsq : eulerFrac u ((algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q.1) ^ 2) =
        2 * algebraMap _ _ q.1 * algebraMap _ _ (eulerPoly u q.1) := by
      rw [sq, eulerFrac_mul, eulerFrac_algebraMap]; ring
    rw [hdiv _ _ hpow2, eulerFrac_neg, eulerFrac_algebraMap, hsq]
    field_simp [hq]
    ring
  rw [hstep s t, hstep t s, eulerPoly_comm s t p, eulerPoly_comm s t q.1]
  ring

lemma applyShiftList_prod_indep {σ K : Type*} [Field K]
    (c : σ → FractionRing (MvPolynomial σ K))
    (l : List σ) (hl : l.Nodup)
    (g : σ → FractionRing (MvPolynomial σ K))
    (hc : ∀ s ∈ l, ∀ t ∈ l, s ≠ t → eulerFrac s (c t) = 0)
    (hind : ∀ s ∈ l, ∀ t ∈ l, s ≠ t → eulerFrac s (g t) = 0) :
    applyShiftList c l (l.map g).prod =
      (l.map fun s => c s * g s + eulerFrac s (g s)).prod := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, applyShiftList]
    have hgs : ∀ t ∈ l, eulerFrac t (g s) = 0 := fun t ht =>
      hind t (List.mem_cons_of_mem s ht) s List.mem_cons_self (fun h => hl.1 (h ▸ ht))
    rw [applyShiftList_const_mul c l (g s) (l.map g).prod hgs]
    have ih' := ih hl.2
      (fun a ha b hb hab => hc a (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb) hab)
      (fun a ha b hb hab => hind a (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb) hab)
    rw [ih', eulerFrac_mul]
    have hprod0 : eulerFrac s (l.map fun t => c t * g t + eulerFrac t (g t)).prod = 0 := by
      have hgen : ∀ l' : List σ,
          (∀ t ∈ l', eulerFrac s (c t * g t + eulerFrac t (g t)) = 0) →
          eulerFrac s (l'.map fun t => c t * g t + eulerFrac t (g t)).prod = 0 := by
        intro l' hl'
        induction l' with
        | nil => simp [eulerFrac_one]
        | cons a r ihr =>
          simp only [List.map_cons, List.prod_cons, eulerFrac_mul]
          rw [hl' a List.mem_cons_self, ihr (fun t ht => hl' t (List.mem_cons_of_mem a ht))]
          ring
      apply hgen
      intro t ht
      have hne : s ≠ t := fun h => hl.1 (h ▸ ht)
      rw [eulerFrac_add, eulerFrac_mul, eulerFrac_comm s t (g t),
          hc s List.mem_cons_self t (List.mem_cons_of_mem s ht) hne,
          hind s List.mem_cons_self t (List.mem_cons_of_mem s ht) hne,
          eulerFrac_zero]
      ring
    rw [hprod0]
    ring

lemma applyShiftList_mul_logDeriv {σ K : Type*} [Field K]
    (c φ : σ → FractionRing (MvPolynomial σ K))
    (l : List σ) (P f : FractionRing (MvPolynomial σ K))
    (hP : ∀ s ∈ l, eulerFrac s P = φ s * P) :
    applyShiftList c l (f * P) = applyShiftList (fun s => c s + φ s) l f * P := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [applyShiftList]
    rw [ih (fun t ht => hP t (List.mem_cons_of_mem s ht)), eulerFrac_mul, hP s List.mem_cons_self]
    ring

lemma applyShiftList_det_rows {σ K : Type*} [Field K] {n : ℕ}
    (s : Fin n → σ) (hs : Function.Injective s)
    (c : σ → FractionRing (MvPolynomial σ K))
    (M : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial σ K)))
    (hc : ∀ i k : Fin n, k ≠ i → eulerFrac (s k) (c (s i)) = 0)
    (hM : ∀ i j k : Fin n, k ≠ i → eulerFrac (s k) (M i j) = 0) :
    applyShiftList c ((List.finRange n).map s) M.det =
      Matrix.det (Matrix.of fun i j => c (s i) * M i j + eulerFrac (s i) (M i j)) := by
  simp only [Matrix.det_apply, Units.smul_def, applyShiftList_sum, applyShiftList_zsmul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  simp only [Matrix.of_apply]
  have hprod : ∀ g : Fin n → FractionRing (MvPolynomial σ K),
      (∏ i : Fin n, g i) = ((List.finRange n).map g).prod := fun g => by
    have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
    change (Finset.univ.val.map g).prod = _
    rw [hfin]
    rfl
  rw [hprod (fun i => M (τ i) i), hprod (fun i => c (s (τ i)) * M (τ i) i + eulerFrac (s (τ i)) (M (τ i) i))]
  -- Reindex product by τ⁻¹ so factor i is M i (τ⁻¹ i), which depends ONLY on s i!
  have hreidx : ∀ f : Fin n → Fin n → FractionRing (MvPolynomial σ K),
      ((List.finRange n).map fun i => f (τ i) i).prod =
      ((List.finRange n).map fun i => f i (τ.symm i)).prod := fun f => by
    rw [← hprod, ← hprod, ← Equiv.prod_comp τ (fun i => f i (τ.symm i))]
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hreidx (fun a b => M a b), hreidx (fun a b => c (s a) * M a b + eulerFrac (s a) (M a b))]
  -- Wait: in `M (τ i) i`, row is `τ i`, so applying `c (s i) + eulerFrac (s i)` to row `i` puts `c (s (τ i))`!
  -- Wait: check `Matrix.det_apply`: `det M = ∑ τ, sign τ • ∏ i, M (τ i) i`!
  -- So in `det (c (s i) * M i j + eulerFrac (s i) (M i j))`, factor `i` is `c (s (τ i)) * M (τ i) i + eulerFrac (s (τ i)) (M (τ i) i)`!
  -- That matches `hreidx` with `f a b = c (s a) * M a b + eulerFrac (s a) (M a b)`!
  let g : σ → FractionRing (MvPolynomial σ K) := fun x =>
    if h : ∃ i : Fin n, s i = x then M (Classical.choose h) (τ.symm (Classical.choose h)) else 0
  have hg : ∀ i : Fin n, g (s i) = M i (τ.symm i) := fun i => by
    have hex : ∃ k : Fin n, s k = s i := ⟨i, rfl⟩
    simp only [g, dif_pos hex]
    have hch : Classical.choose hex = i := hs (Classical.choose_spec hex)
    rw [hch]
  have hl_nodup : ((List.finRange n).map s).Nodup := (List.nodup_finRange n).map hs
  have hmap1 : ((List.finRange n).map fun i => M i (τ.symm i)) = ((List.finRange n).map s).map g := by
    rw [List.map_map]; exact List.map_congr_left fun i _ => (hg i).symm
  have hmap2 : ((List.finRange n).map fun i => c (s i) * M i (τ.symm i) + eulerFrac (s i) (M i (τ.symm i))) =
      ((List.finRange n).map s).map (fun x => c x * g x + eulerFrac x (g x)) := by
    rw [List.map_map]; exact List.map_congr_left fun i _ => by simp [hg i]
  rw [hmap1, hmap2]
  apply applyShiftList_prod_indep c _ hl_nodup g
  · intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    obtain ⟨k, _, rfl⟩ := hx
    obtain ⟨i, _, rfl⟩ := hy
    exact hc i k (fun h => hxy (h ▸ rfl))
  · intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    obtain ⟨k, _, rfl⟩ := hx
    obtain ⟨i, _, rfl⟩ := hy
    rw [hg i]
    exact hM i (τ.symm i) k (fun h => hxy (h ▸ rfl))

/-! ### 2.3 Sekiguchi–Debiard Cauchy Kernel Rational-Function Symmetry (T1) -/

/-- The core rational-function symmetry of the Sekiguchi–Debiard kernel (`T1`):
in `FractionRing (MvPolynomial (Fin n ⊕ Fin n) Coefficient)`,
`(1 / Δ(x)) * det(x_i^r * (u + r + ∑_k x_i y_k / (1 - x_i y_k)))` is symmetric under `x ↔ y`. -/
lemma SD_cauchy_symmetry_frac (n : ℕ) (u : Coefficient) :
    let Rxy := MvPolynomial (Fin n ⊕ Fin n) Coefficient
    let Kxy := FractionRing Rxy
    let ι : Rxy →+* Kxy := algebraMap Rxy Kxy
    let x : Fin n → Kxy := fun i => ι (MvPolynomial.X (Sum.inl i))
    let y : Fin n → Kxy := fun j => ι (MvPolynomial.X (Sum.inr j))
    let uK : Kxy := ι (MvPolynomial.C u)
    let φ : Fin n → Kxy := fun i => ∑ k : Fin n, x i * y k / (1 - x i * y k)
    let ψ : Fin n → Kxy := fun j => ∑ k : Fin n, x k * y j / (1 - x k * y j)
    (Matrix.vandermonde y).det *
      Matrix.det (Matrix.of fun i r : Fin n => x i ^ r.val * (uK + (r.val : Kxy) + φ i)) =
    (Matrix.vandermonde x).det *
      Matrix.det (Matrix.of fun j r : Fin n => y j ^ r.val * (uK + (r.val : Kxy) + ψ j)) := by
  intro Rxy Kxy ι x y uK φ ψ
  have h1sub_ne : ∀ i j : Fin n, (1 : Kxy) - x i * y j ≠ 0 := by
    intro i j h0
    have hpoly : ι ((1 : Rxy) - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) = 0 := by
      simpa [x, y, map_sub, map_one, map_mul] using h0
    have hp0 : (1 : Rxy) - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) = 0 :=
      IsFractionRing.injective Rxy Kxy (by simpa using hpoly)
    have hc := congr_arg (MvPolynomial.coeff 0) hp0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, if_pos rfl, MvPolynomial.coeff_zero] at hc
    have hmul0 : MvPolynomial.coeff 0 (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) : Rxy) = 0 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
      rw [if_neg]
      intro h
      have h1 := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inl i)) h
      simp at h1
    rw [hmul0, sub_zero] at hc
    exact one_ne_zero hc
  let Cmat : Matrix (Fin n) (Fin n) Kxy := Matrix.of fun i j => (1 - x i * y j)⁻¹
  let Hmat : Matrix (Fin n) (Fin n) Kxy := Matrix.of fun i j =>
    uK * (1 - x i * y j)⁻¹ + x i * y j / (1 - x i * y j) ^ 2
  have heuler_x_x : ∀ k i : Fin n, eulerFrac (Sum.inl k) (x i) = if i = k then x k else 0 := by
    intro k i; dsimp only [x]; rw [eulerFrac_algebraMap, eulerPoly_X]
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (fun h' => h (Sum.inl.inj h')), map_zero]
  have heuler_x_y : ∀ k j : Fin n, eulerFrac (Sum.inl k) (y j) = 0 := by
    intro k j; dsimp only [y]; rw [eulerFrac_algebraMap, eulerPoly_X]; simp
  have heuler_y_x : ∀ k i : Fin n, eulerFrac (Sum.inr k) (x i) = 0 := by
    intro k i; dsimp only [x]; rw [eulerFrac_algebraMap, eulerPoly_X]; simp
  have heuler_y_y : ∀ k j : Fin n, eulerFrac (Sum.inr k) (y j) = if j = k then y k else 0 := by
    intro k j; dsimp only [y]; rw [eulerFrac_algebraMap, eulerPoly_X]
    by_cases h : j = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (fun h' => h (Sum.inr.inj h')), map_zero]
  have heuler_uK : ∀ s : Fin n ⊕ Fin n, eulerFrac s uK = 0 := by
    intro s; dsimp only [uK]; rw [eulerFrac_algebraMap, eulerPoly_C, map_zero]
  have heuler_x_C : ∀ k i j : Fin n,
      eulerFrac (Sum.inl k) (Cmat i j) = if k = i then x i * y j / (1 - x i * y j) ^ 2 else 0 := by
    intro k i j
    change eulerFrac (Sum.inl k) (1 - x i * y j)⁻¹ = _
    rw [eulerFrac_inv _ (h1sub_ne i j), eulerFrac_sub, eulerFrac_one,
        eulerFrac_mul, heuler_x_x, heuler_x_y]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Ne.symm hki]
  have heuler_y_C : ∀ k i j : Fin n,
      eulerFrac (Sum.inr k) (Cmat i j) = if k = j then x i * y j / (1 - x i * y j) ^ 2 else 0 := by
    intro k i j
    change eulerFrac (Sum.inr k) (1 - x i * y j)⁻¹ = _
    rw [eulerFrac_inv _ (h1sub_ne i j), eulerFrac_sub, eulerFrac_one,
        eulerFrac_mul, heuler_y_x, heuler_y_y]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  -- Core computation: apply `∏ (uK + D_{x_i})` to `det Cmat` in two ways!
  let Pinv : Kxy := (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j))⁻¹
  have hP_ne : (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => h1sub_ne i j
  have hdetC : Cmat.det = (Matrix.vandermonde x).det * (Matrix.vandermonde y).det * Pinv := by
    rw [det_cauchy_one_sub x y h1sub_ne, Matrix.det_vandermonde, Matrix.det_vandermonde, div_eq_mul_inv]
  have hPinv_x : ∀ i : Fin n, eulerFrac (Sum.inl i) Pinv = φ i * Pinv := by
    intro i
    dsimp only [Pinv]
    rw [eulerFrac_inv _ hP_ne]
    have hprod_d : eulerFrac (Sum.inl i) (∏ r : Fin n, ∏ s : Fin n, (1 - x r * y s)) =
        -(φ i) * (∏ r : Fin n, ∏ s : Fin n, (1 - x r * y s)) := by
      rw [eulerFrac_prod_div (Sum.inl i) Finset.univ _
            (fun r _ => Finset.prod_ne_zero_iff.mpr fun s _ => h1sub_ne r s)]
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [eulerFrac_prod_div (Sum.inl i) Finset.univ _ (fun s _ => h1sub_ne i s)]
        have hne_i : (∏ s : Fin n, (1 - x i * y s)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun s _ => h1sub_ne i s
        rw [mul_div_cancel_right₀ _ hne_i]
        dsimp only [φ]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [eulerFrac_sub, eulerFrac_one, eulerFrac_mul, heuler_x_x, heuler_x_y, if_pos rfl]
        ring
      · intro r _ hri
        rw [eulerFrac_prod_div (Sum.inl i) Finset.univ _ (fun s _ => h1sub_ne r s)]
        have h0 : ∑ s : Fin n, eulerFrac (Sum.inl i) (1 - x r * y s) / (1 - x r * y s) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [eulerFrac_sub, eulerFrac_one, eulerFrac_mul, heuler_x_x, heuler_x_y, if_neg hri]
          ring
        rw [h0, zero_mul, zero_div]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hprod_d]
    field_simp [hP_ne]
  have hPinv_y : ∀ j : Fin n, eulerFrac (Sum.inr j) Pinv = ψ j * Pinv := by
    intro j
    dsimp only [Pinv]
    rw [eulerFrac_inv _ hP_ne]
    have hprod_d : eulerFrac (Sum.inr j) (∏ r : Fin n, ∏ s : Fin n, (1 - x r * y s)) =
        -(ψ j) * (∏ r : Fin n, ∏ s : Fin n, (1 - x r * y s)) := by
      rw [Finset.prod_comm]
      rw [eulerFrac_prod_div (Sum.inr j) Finset.univ _
            (fun s _ => Finset.prod_ne_zero_iff.mpr fun r _ => h1sub_ne r s)]
      rw [Finset.prod_comm]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [eulerFrac_prod_div (Sum.inr j) Finset.univ _ (fun r _ => h1sub_ne r j)]
        have hne_j : (∏ r : Fin n, (1 - x r * y j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ => h1sub_ne r j
        rw [mul_div_cancel_right₀ _ hne_j]
        dsimp only [ψ]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [eulerFrac_sub, eulerFrac_one, eulerFrac_mul, heuler_y_x, heuler_y_y, if_pos rfl]
        ring
      · intro s _ hsj
        rw [eulerFrac_prod_div (Sum.inr j) Finset.univ _ (fun r _ => h1sub_ne r s)]
        have h0 : ∑ r : Fin n, eulerFrac (Sum.inr j) (1 - x r * y s) / (1 - x r * y s) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [eulerFrac_sub, eulerFrac_one, eulerFrac_mul, heuler_y_x, heuler_y_y, if_neg hsj]
          ring
        rw [h0, zero_mul, zero_div]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hprod_d]
    field_simp [hP_ne]
  have heuler_x_vy : ∀ i : Fin n, eulerFrac (Sum.inl i) (Matrix.vandermonde y).det = 0 := by
    intro i
    rw [Matrix.det_vandermonde]
    have hgen : ∀ (S : Finset (Fin n)) (f : Fin n → Kxy), (∀ a ∈ S, eulerFrac (Sum.inl i) (f a) = 0) →
        eulerFrac (Sum.inl i) (∏ a ∈ S, f a) = 0 := fun S f hf => by
      induction S using Finset.induction_on with
      | empty => simp [eulerFrac_one]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, eulerFrac_mul, hf a (Finset.mem_insert_self _ _),
            ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]; ring
    apply hgen; intro a _
    apply hgen; intro b _
    rw [eulerFrac_sub, heuler_x_y, heuler_x_y, sub_self]
  have heuler_y_vx : ∀ j : Fin n, eulerFrac (Sum.inr j) (Matrix.vandermonde x).det = 0 := by
    intro j
    rw [Matrix.det_vandermonde]
    have hgen : ∀ (S : Finset (Fin n)) (f : Fin n → Kxy), (∀ a ∈ S, eulerFrac (Sum.inr j) (f a) = 0) →
        eulerFrac (Sum.inr j) (∏ a ∈ S, f a) = 0 := fun S f hf => by
      induction S using Finset.induction_on with
      | empty => simp [eulerFrac_one]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, eulerFrac_mul, hf a (Finset.mem_insert_self _ _),
            ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]; ring
    apply hgen; intro a _
    apply hgen; intro b _
    rw [eulerFrac_sub, heuler_y_x, heuler_y_x, sub_self]
  -- Evaluate `Hmat.det` via x-derivations!
  let φ_ext : Fin n ⊕ Fin n → Kxy := fun s => match s with | Sum.inl i => φ i | Sum.inr _ => 0
  let ψ_ext : Fin n ⊕ Fin n → Kxy := fun s => match s with | Sum.inl _ => 0 | Sum.inr j => ψ j
  have hH_x : Hmat.det =
      (Matrix.vandermonde y).det *
        Matrix.det (Matrix.of fun i r : Fin n => x i ^ r.val * (uK + (r.val : Kxy) + φ i)) * Pinv := by
    have h1 := applyShiftList_det_rows Sum.inl Sum.inl_injective (fun _ => uK) Cmat
      (fun _ _ _ => heuler_uK _)
      (fun i j k hki => by rw [heuler_x_C, if_neg hki])
    have hH_eq : Matrix.of (fun i j => uK * Cmat i j + eulerFrac (Sum.inl i) (Cmat i j)) = Hmat := by
      ext i j; simp only [Matrix.of_apply]; rw [heuler_x_C, if_pos rfl]; rfl
    rw [hH_eq] at h1
    rw [← h1, hdetC, applyShiftList_mul_logDeriv (fun _ => uK) φ_ext _ Pinv _
          (by intro s hs; rw [List.mem_map] at hs; obtain ⟨i, _, rfl⟩ := hs; exact hPinv_x i)]
    rw [mul_comm (Matrix.vandermonde x).det (Matrix.vandermonde y).det,
        applyShiftList_const_mul _ _ (Matrix.vandermonde y).det _
          (by intro s hs; rw [List.mem_map] at hs; obtain ⟨i, _, rfl⟩ := hs; exact heuler_x_vy i)]
    congr 1; congr 1
    rw [applyShiftList_det_rows Sum.inl Sum.inl_injective (fun s => uK + φ_ext s) (Matrix.vandermonde x)]
    · congr 1; ext i r
      simp only [Matrix.of_apply, Matrix.vandermonde_apply, φ_ext]
      have hpow : eulerFrac (Sum.inl i) (x i ^ r.val) = (r.val : Kxy) * x i ^ r.val := by
        induction r.val with
        | zero => simp [eulerFrac_one]
        | succ m ihm =>
          rw [pow_succ, eulerFrac_mul, ihm, heuler_x_x, if_pos rfl]
          push_cast; ring
      rw [hpow]; ring
    · intro i k hki
      dsimp only [φ_ext, φ]
      rw [eulerFrac_add, heuler_uK, zero_add, eulerFrac_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [div_eq_mul_inv, eulerFrac_mul, eulerFrac_mul, heuler_x_x, if_neg (Ne.symm hki),
          heuler_x_y, eulerFrac_inv _ (h1sub_ne i r), eulerFrac_sub, eulerFrac_one,
          eulerFrac_mul, heuler_x_x, if_neg (Ne.symm hki), heuler_x_y]
      ring
    · intro i r k hki
      simp only [Matrix.vandermonde_apply]
      induction r.val with
      | zero => simp [eulerFrac_one]
      | succ m ihm =>
        rw [pow_succ, eulerFrac_mul, ihm, heuler_x_x, if_neg (Ne.symm hki)]; ring
  -- Evaluate `Hmat.det = Hmat.transpose.det` via y-derivations!
  have hH_y : Hmat.det =
      (Matrix.vandermonde x).det *
        Matrix.det (Matrix.of fun j r : Fin n => y j ^ r.val * (uK + (r.val : Kxy) + ψ j)) * Pinv := by
    rw [← Matrix.det_transpose Hmat]
    have h1 := applyShiftList_det_rows Sum.inr Sum.inr_injective (fun _ => uK) Cmat.transpose
      (fun _ _ _ => heuler_uK _)
      (fun j i k hkj => by simp only [Matrix.transpose_apply]; rw [heuler_y_C, if_neg hkj])
    have hH_eq : Matrix.of (fun j i => uK * Cmat.transpose j i + eulerFrac (Sum.inr j) (Cmat.transpose j i)) =
        Hmat.transpose := by
      ext j i; simp only [Matrix.of_apply, Matrix.transpose_apply]; rw [heuler_y_C, if_pos rfl]; rfl
    rw [hH_eq] at h1
    rw [← h1, Matrix.det_transpose Cmat, hdetC, applyShiftList_mul_logDeriv (fun _ => uK) ψ_ext _ Pinv _
          (by intro s hs; rw [List.mem_map] at hs; obtain ⟨j, _, rfl⟩ := hs; exact hPinv_y j)]
    rw [applyShiftList_const_mul _ _ (Matrix.vandermonde x).det _
          (by intro s hs; rw [List.mem_map] at hs; obtain ⟨j, _, rfl⟩ := hs; exact heuler_y_vx j)]
    congr 1; congr 1
    rw [applyShiftList_det_rows Sum.inr Sum.inr_injective (fun s => uK + ψ_ext s) (Matrix.vandermonde y)]
    · congr 1; ext j r
      simp only [Matrix.of_apply, Matrix.vandermonde_apply, ψ_ext]
      have hpow : eulerFrac (Sum.inr j) (y j ^ r.val) = (r.val : Kxy) * y j ^ r.val := by
        induction r.val with
        | zero => simp [eulerFrac_one]
        | succ m ihm =>
          rw [pow_succ, eulerFrac_mul, ihm, heuler_y_y, if_pos rfl]
          push_cast; ring
      rw [hpow]; ring
    · intro j k hkj
      dsimp only [ψ_ext, ψ]
      rw [eulerFrac_add, heuler_uK, zero_add, eulerFrac_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [div_eq_mul_inv, eulerFrac_mul, eulerFrac_mul, heuler_y_x, heuler_y_y, if_neg (Ne.symm hkj),
          eulerFrac_inv _ (h1sub_ne r j), eulerFrac_sub, eulerFrac_one,
          eulerFrac_mul, heuler_y_x, heuler_y_y, if_neg (Ne.symm hkj)]
      ring
    · intro j r k hkj
      simp only [Matrix.vandermonde_apply]
      induction r.val with
      | zero => simp [eulerFrac_one]
      | succ m ihm =>
        rw [pow_succ, eulerFrac_mul, ihm, heuler_y_y, if_neg (Ne.symm hkj)]; ring
  have hPinv_ne : Pinv ≠ 0 := inv_ne_zero hP_ne
  exact mul_right_cancel₀ hPinv_ne (hH_x.symm.trans hH_y)

/-! ### 2.4 Truncated Polynomials mod `t^{d+1}`, Truncated Cauchy Kernel, and `sekiguchiNum` Symmetry -/

/-- Congruence of polynomials modulo `X^{d+1}`. -/
def ModEq {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) : Prop :=
  ∀ k ≤ d, p.coeff k = q.coeff k

namespace ModEq

variable {R : Type*} [CommRing R] {d : ℕ}

lemma refl (p : Polynomial R) : ModEq d p p := fun _ _ => rfl
lemma symm {p q : Polynomial R} (h : ModEq d p q) : ModEq d q p := fun k hk => (h k hk).symm
lemma trans {p q r : Polynomial R} (h1 : ModEq d p q) (h2 : ModEq d q r) : ModEq d p r :=
  fun k hk => (h1 k hk).trans (h2 k hk)

lemma add {p₁ q₁ p₂ q₂ : Polynomial R} (h1 : ModEq d p₁ q₁) (h2 : ModEq d p₂ q₂) :
    ModEq d (p₁ + p₂) (q₁ + q₂) := fun k hk => by
  simp only [Polynomial.coeff_add, h1 k hk, h2 k hk]

lemma sub {p₁ q₁ p₂ q₂ : Polynomial R} (h1 : ModEq d p₁ q₁) (h2 : ModEq d p₂ q₂) :
    ModEq d (p₁ - p₂) (q₁ - q₂) := fun k hk => by
  simp only [Polynomial.coeff_sub, h1 k hk, h2 k hk]

lemma mul {p₁ q₁ p₂ q₂ : Polynomial R} (h1 : ModEq d p₁ q₁) (h2 : ModEq d p₂ q₂) :
    ModEq d (p₁ * p₂) (q₁ * q₂) := fun k hk => by
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [h1 a.1 (by omega), h2 a.2 (by omega)]

lemma sum {ι : Type*} (S : Finset ι) {f g : ι → Polynomial R}
    (h : ∀ i ∈ S, ModEq d (f i) (g i)) :
    ModEq d (∑ i ∈ S, f i) (∑ i ∈ S, g i) := fun k hk => by
  simp only [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => h i hi k hk

lemma prod {ι : Type*} (S : Finset ι) {f g : ι → Polynomial R}
    (h : ∀ i ∈ S, ModEq d (f i) (g i)) :
    ModEq d (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simp [ModEq.refl]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma X_pow_mul_zero {m : ℕ} (hm : d < m) (p : Polynomial R) :
    ModEq d (Polynomial.X ^ m * p) 0 := fun k hk => by
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_zero]

lemma cancel_one_sub_X_mul (g : Polynomial R) {p q : Polynomial R}
    (h : ModEq d ((1 - Polynomial.X * g) * p) ((1 - Polynomial.X * g) * q)) :
    ModEq d p q := by
  have hdiff : ModEq d ((1 - Polynomial.X * g) * (p - q)) 0 := by
    have h1 : (1 - Polynomial.X * g) * (p - q) = (1 - Polynomial.X * g) * p - (1 - Polynomial.X * g) * q := by ring
    rw [h1]
    have := h.sub (ModEq.refl ((1 - Polynomial.X * g) * q))
    simpa only [sub_self] using this
  have h0 : ∀ k ≤ d, (p - q).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hc := hdiff k hk
      rw [Polynomial.coeff_zero] at hc
      have hre : (1 - Polynomial.X * g) * (p - q) = (p - q) - Polynomial.X * (g * (p - q)) := by ring
      rw [hre, Polynomial.coeff_sub] at hc
      have hX : (Polynomial.X * (g * (p - q))).coeff k = 0 := by
        cases k with
        | zero => simp
        | succ m =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun a ha => ?_
          have hsum : a.1 + a.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
          rw [ih a.2 (by omega) (by omega), mul_zero]
      rw [hX, sub_zero] at hc
      exact hc
  intro k hk
  exact sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact h0 k hk)

end ModEq

/-- Coefficientwise Euler derivation on `Polynomial (MvPolynomial σ K)`. -/
def eulerPolyT {σ K : Type*} [CommRing K] (s : σ) (P : Polynomial (MvPolynomial σ K)) :
    Polynomial (MvPolynomial σ K) :=
  P.sum fun k p => Polynomial.monomial k (eulerPoly s p)

lemma coeff_eulerPolyT {σ K : Type*} [CommRing K] (s : σ) (P : Polynomial (MvPolynomial σ K)) (k : ℕ) :
    (eulerPolyT s P).coeff k = eulerPoly s (P.coeff k) := by
  unfold eulerPolyT
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk]
    · intro hn; exact absurd hk hn
  · rw [Polynomial.notMem_support_iff.mp hk, show eulerPoly s (0 : MvPolynomial σ K) = 0 by simp [eulerPoly]]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : b ≠ k := fun h => hk (h ▸ hb)
    simp [Polynomial.coeff_monomial, hbk]

lemma eulerPolyT_add {σ K : Type*} [CommRing K] (s : σ) (P Q : Polynomial (MvPolynomial σ K)) :
    eulerPolyT s (P + Q) = eulerPolyT s P + eulerPolyT s Q := by
  ext k; simp [coeff_eulerPolyT, eulerPoly_add]

lemma eulerPolyT_sub {σ K : Type*} [CommRing K] (s : σ) (P Q : Polynomial (MvPolynomial σ K)) :
    eulerPolyT s (P - Q) = eulerPolyT s P - eulerPolyT s Q := by
  ext k; simp [coeff_eulerPolyT, eulerPoly_sub]

lemma eulerPolyT_mul {σ K : Type*} [CommRing K] (s : σ) (P Q : Polynomial (MvPolynomial σ K)) :
    eulerPolyT s (P * Q) = eulerPolyT s P * Q + P * eulerPolyT s Q := by
  apply Polynomial.ext; intro k
  rw [coeff_eulerPolyT, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
  have hsum : ∀ (S : Finset (ℕ × ℕ)),
      eulerPoly s (∑ a ∈ S, P.coeff a.1 * Q.coeff a.2) =
      ∑ a ∈ S, eulerPoly s (P.coeff a.1 * Q.coeff a.2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [eulerPoly]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eulerPoly_add, ih]
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [eulerPoly_mul, coeff_eulerPolyT, coeff_eulerPolyT]

lemma eulerPolyT_C {σ K : Type*} [CommRing K] (s : σ) (p : MvPolynomial σ K) :
    eulerPolyT s (Polynomial.C p) = Polynomial.C (eulerPoly s p) := by
  ext k
  rw [coeff_eulerPolyT, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rfl
  · simp [eulerPoly]

lemma eulerPolyT_X_pow {σ K : Type*} [CommRing K] (s : σ) (m : ℕ) :
    eulerPolyT s (Polynomial.X ^ m : Polynomial (MvPolynomial σ K)) = 0 := by
  ext k
  rw [coeff_eulerPolyT, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
  split_ifs <;> simp [eulerPoly]

lemma eulerPolyT_sum {σ K ι : Type*} [CommRing K] (s : σ) (S : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ K)) :
    eulerPolyT s (∑ i ∈ S, f i) = ∑ i ∈ S, eulerPolyT s (f i) := by
  induction S using Finset.induction_on with
  | empty => ext k; simp [coeff_eulerPolyT, eulerPoly]
  | insert a S ha ih => simp [Finset.sum_insert ha, eulerPolyT_add, ih]

lemma ModEq.eulerPolyT {σ K : Type*} [CommRing K] {d : ℕ} (s : σ)
    {P Q : Polynomial (MvPolynomial σ K)} (h : ModEq d P Q) :
    ModEq d (eulerPolyT s P) (eulerPolyT s Q) := fun k hk => by
  rw [coeff_eulerPolyT, coeff_eulerPolyT, h k hk]

/-- Vandermonde polynomial `∏_{i<j} (X j - X i)` in `n` variables. -/
def vandermondePoly (n : ℕ) : SymmetricPolynomial n :=
  Matrix.det (Matrix.vandermonde (fun i : Fin n => MvPolynomial.X i))

/-- Numerator of the Sekiguchi–Debiard operator `Δ(x) * D_n^{SD}(u)(f)` on `SymmetricPolynomial n`. -/
def sekiguchiNum (n : ℕ) (u : Coefficient) (f : SymmetricPolynomial n) : SymmetricPolynomial n :=
  ∑ e ∈ f.support,
    MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e 1 *
      Matrix.det (Matrix.of fun i r : Fin n =>
        MvPolynomial.X i ^ r.val *
          MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e i : Coefficient)))

/-- Numerator of `D_n^{SD}(u)` acting on the `x`-variables (`Sum.inl`) of `Rxy`. -/
def sekiguchiNumX (n : ℕ) (u : Coefficient) (F : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    MvPolynomial (Fin n ⊕ Fin n) Coefficient :=
  ∑ e ∈ F.support,
    MvPolynomial.C (F.coeff e) * MvPolynomial.monomial e 1 *
      Matrix.det (Matrix.of fun i r : Fin n =>
        MvPolynomial.X (Sum.inl i) ^ r.val *
          MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inl i) : Coefficient)))

/-- Numerator of `D_n^{SD}(u)` acting on the `y`-variables (`Sum.inr`) of `Rxy`. -/
def sekiguchiNumY (n : ℕ) (u : Coefficient) (F : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    MvPolynomial (Fin n ⊕ Fin n) Coefficient :=
  ∑ e ∈ F.support,
    MvPolynomial.C (F.coeff e) * MvPolynomial.monomial e 1 *
      Matrix.det (Matrix.of fun j r : Fin n =>
        MvPolynomial.X (Sum.inr j) ^ r.val *
          MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inr j) : Coefficient)))

/-- Apply a list of operators `∏_{i ∈ l} (c i + α * eulerPoly (f i))` to `F ∈ MvPolynomial σ Coefficient`. -/
def applyAlphaEuler {σ : Type*} (f : Fin n → σ) (c : Fin n → Coefficient) :
    List (Fin n) → MvPolynomial σ Coefficient → MvPolynomial σ Coefficient
  | [], F => F
  | i :: l, F =>
      let G := applyAlphaEuler f c l F
      MvPolynomial.C (c i) * G + MvPolynomial.C RatFunc.X * eulerPoly (f i) G

lemma applyAlphaEuler_add {σ : Type*} (f : Fin n → σ) (c : Fin n → Coefficient)
    (l : List (Fin n)) (F₁ F₂ : MvPolynomial σ Coefficient) :
    applyAlphaEuler f c l (F₁ + F₂) = applyAlphaEuler f c l F₁ + applyAlphaEuler f c l F₂ := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [applyAlphaEuler, ih, eulerPoly_add]; ring

lemma applyAlphaEuler_monomial {σ : Type*} (f : Fin n → σ) (c : Fin n → Coefficient)
    (l : List (Fin n)) (e : σ →₀ ℕ) (a : Coefficient) :
    applyAlphaEuler f c l (MvPolynomial.monomial e a) =
      MvPolynomial.C (l.map fun i => c i + RatFunc.X * (e (f i) : Coefficient)).prod *
        MvPolynomial.monomial e a := by
  induction l with
  | nil => simp [applyAlphaEuler]
  | cons i l ih =>
    simp only [applyAlphaEuler, List.map_cons, List.prod_cons, ih]
    have hmul : MvPolynomial.C ((l.map fun j => c j + RatFunc.X * (e (f j) : Coefficient)).prod) *
        MvPolynomial.monomial e a = MvPolynomial.monomial e ((l.map fun j => c j + RatFunc.X * (e (f j) : Coefficient)).prod * a) := by
      rw [MvPolynomial.C_mul_monomial]
    rw [hmul, eulerPoly_monomial, smul_monomial, smul_eq_mul, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul_monomial, ← map_add (MvPolynomial.monomial e), MvPolynomial.C_mul_monomial]
    congr 1; ring

lemma sekiguchiNumX_eq_sum_applyAlphaEuler (n : ℕ) (u : Coefficient)
    (F : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumX n u F =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          ((∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ (τ i).val) *
            applyAlphaEuler Sum.inl (fun i => u + ((τ i).val : Coefficient)) (List.finRange n) F) := by
  have hmon : ∀ (e : (Fin n ⊕ Fin n) →₀ ℕ) (c : Coefficient),
      MvPolynomial.C c * MvPolynomial.monomial e 1 *
        Matrix.det (Matrix.of fun i r : Fin n =>
          MvPolynomial.X (Sum.inl i) ^ r.val *
            MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inl i) : Coefficient))) =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          ((∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ (τ i).val) *
            applyAlphaEuler Sum.inl (fun i => u + ((τ i).val : Coefficient)) (List.finRange n)
              (MvPolynomial.monomial e c)) := by
    intro e c
    rw [Matrix.det_apply]
    -- Reindex `τ ↦ τ⁻¹` in `det_apply`!
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, mul_smul_comm]
    congr 1
    rw [applyAlphaEuler_monomial]
    have hprod_fin : ∀ g : Fin n → MvPolynomial (Fin n ⊕ Fin n) Coefficient,
        (∏ i : Fin n, g i) = ((List.finRange n).map g).prod := fun g => by
      have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
      change (Finset.univ.val.map g).prod = _
      rw [hfin]; rfl
    have hreidx : (∏ i : Fin n, (Matrix.of fun a r : Fin n =>
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ r.val *
          MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inl a) : Coefficient))) (τ⁻¹ i) i) =
        ∏ i : Fin n, ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ (τ i).val *
          MvPolynomial.C (u + ((τ i).val : Coefficient) + RatFunc.X * (e (Sum.inl i) : Coefficient))) := by
      rw [← Equiv.prod_comp τ (fun i =>
        (Matrix.of fun a r : Fin n =>
          (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ r.val *
            MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inl a) : Coefficient))) (τ⁻¹ i) i)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Matrix.of_apply]
    rw [hreidx, Finset.prod_mul_distrib, ← map_prod]
    have hprod_eq : (∏ i : Fin n, (u + ((τ i).val : Coefficient) + RatFunc.X * (e (Sum.inl i) : Coefficient))) =
        ((List.finRange n).map fun i => u + ((τ i).val : Coefficient) + RatFunc.X * (e (Sum.inl i) : Coefficient)).prod := by
      have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
      change (Finset.univ.val.map _).prod = _
      rw [hfin]; rfl
    rw [hprod_eq, MvPolynomial.C_mul_monomial, mul_one]
    ring
  -- Sum over support of F
  unfold sekiguchiNumX
  have hF : F = ∑ e ∈ F.support, MvPolynomial.monomial e (F.coeff e) := F.as_sum
  conv_rhs => rw [hF]
  have hlin : ∀ (l : List (Fin n)) (c : Fin n → Coefficient) (S : Finset ((Fin n ⊕ Fin n) →₀ ℕ))
      (g : ((Fin n ⊕ Fin n) →₀ ℕ) → MvPolynomial (Fin n ⊕ Fin n) Coefficient),
      applyAlphaEuler Sum.inl c l (∑ e ∈ S, g e) = ∑ e ∈ S, applyAlphaEuler Sum.inl c l (g e) := by
    intro l c S g
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      induction l with
      | nil => rfl
      | cons i l ih => simp [applyAlphaEuler, ih, eulerPoly]
    | insert a S ha ih => simp [Finset.sum_insert ha, applyAlphaEuler_add, ih]
  simp_rw [hlin, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => hmon e (F.coeff e)

lemma sekiguchiNumY_eq_sum_applyAlphaEuler (n : ℕ) (u : Coefficient)
    (F : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumY n u F =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          ((∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (τ j).val) *
            applyAlphaEuler Sum.inr (fun j => u + ((τ j).val : Coefficient)) (List.finRange n) F) := by
  have hmon : ∀ (e : (Fin n ⊕ Fin n) →₀ ℕ) (c : Coefficient),
      MvPolynomial.C c * MvPolynomial.monomial e 1 *
        Matrix.det (Matrix.of fun j r : Fin n =>
          MvPolynomial.X (Sum.inr j) ^ r.val *
            MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inr j) : Coefficient))) =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          ((∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (τ j).val) *
            applyAlphaEuler Sum.inr (fun j => u + ((τ j).val : Coefficient)) (List.finRange n)
              (MvPolynomial.monomial e c)) := by
    intro e c
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, mul_smul_comm]
    congr 1
    rw [applyAlphaEuler_monomial]
    have hreidx : (∏ j : Fin n, (Matrix.of fun a r : Fin n =>
        (MvPolynomial.X (Sum.inr a) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ r.val *
          MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inr a) : Coefficient))) (τ⁻¹ j) j) =
        ∏ j : Fin n, ((MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ (τ j).val *
          MvPolynomial.C (u + ((τ j).val : Coefficient) + RatFunc.X * (e (Sum.inr j) : Coefficient))) := by
      rw [← Equiv.prod_comp τ (fun j =>
        (Matrix.of fun a r : Fin n =>
          (MvPolynomial.X (Sum.inr a) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ r.val *
            MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (Sum.inr a) : Coefficient))) (τ⁻¹ j) j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Matrix.of_apply]
    rw [hreidx, Finset.prod_mul_distrib, ← map_prod]
    have hprod_eq : (∏ j : Fin n, (u + ((τ j).val : Coefficient) + RatFunc.X * (e (Sum.inr j) : Coefficient))) =
        ((List.finRange n).map fun j => u + ((τ j).val : Coefficient) + RatFunc.X * (e (Sum.inr j) : Coefficient)).prod := by
      have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
      change (Finset.univ.val.map _).prod = _
      rw [hfin]; rfl
    rw [hprod_eq, MvPolynomial.C_mul_monomial, mul_one]
    ring
  unfold sekiguchiNumY
  have hF : F = ∑ e ∈ F.support, MvPolynomial.monomial e (F.coeff e) := F.as_sum
  conv_rhs => rw [hF]
  have hlin : ∀ (l : List (Fin n)) (c : Fin n → Coefficient) (S : Finset ((Fin n ⊕ Fin n) →₀ ℕ))
      (g : ((Fin n ⊕ Fin n) →₀ ℕ) → MvPolynomial (Fin n ⊕ Fin n) Coefficient),
      applyAlphaEuler Sum.inr c l (∑ e ∈ S, g e) = ∑ e ∈ S, applyAlphaEuler Sum.inr c l (g e) := by
    intro l c S g
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      induction l with
      | nil => rfl
      | cons i l ih => simp [applyAlphaEuler, ih, eulerPoly]
    | insert a S ha ih => simp [Finset.sum_insert ha, applyAlphaEuler_add, ih]
  simp_rw [hlin, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => hmon e (F.coeff e)

/-- Lift `applyAlphaEuler` to `Polynomial (MvPolynomial σ Coefficient)` coefficientwise. -/
def applyAlphaEulerT {σ : Type*} (f : Fin n → σ) (c : Fin n → Coefficient) :
    List (Fin n) → Polynomial (MvPolynomial σ Coefficient) → Polynomial (MvPolynomial σ Coefficient)
  | [], P => P
  | i :: l, P =>
      let G := applyAlphaEulerT f c l P
      Polynomial.C (MvPolynomial.C (c i)) * G + Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (f i) G

lemma coeff_applyAlphaEulerT {σ : Type*} (f : Fin n → σ) (c : Fin n → Coefficient)
    (l : List (Fin n)) (P : Polynomial (MvPolynomial σ Coefficient)) (k : ℕ) :
    (applyAlphaEulerT f c l P).coeff k = applyAlphaEuler f c l (P.coeff k) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [applyAlphaEulerT, applyAlphaEuler, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_eulerPolyT, ih]

lemma applyAlphaEulerT_modEq {σ : Type*} {d : ℕ} (f : Fin n → σ) (c : Fin n → Coefficient)
    (l : List (Fin n)) (F : Polynomial (MvPolynomial σ Coefficient))
    (φ : Fin n → Polynomial (MvPolynomial σ Coefficient))
    (hF : ∀ i ∈ l, ModEq d (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (f i) F) (φ i * F))
    (hφ : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → eulerPolyT (f i) (φ j) = 0)
    (hl : l.Nodup) :
    ModEq d (applyAlphaEulerT f c l F)
      ((l.map fun i => Polynomial.C (MvPolynomial.C (c i)) + φ i).prod * F) := by
  induction l with
  | nil => simp [applyAlphaEulerT, ModEq.refl]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [applyAlphaEulerT, List.map_cons, List.prod_cons]
    have hih := ih
      (fun j hj => hF j (List.mem_cons_of_mem i hj))
      (fun a ha b hb hab => hφ a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb) hab)
      hl.2
    have hderiv_prod : eulerPolyT (f i) (l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod = 0 := by
      have hgen : ∀ l' : List (Fin n),
          (∀ j ∈ l', eulerPolyT (f i) (Polynomial.C (MvPolynomial.C (c j)) + φ j) = 0) →
          eulerPolyT (f i) (l'.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod = 0 := by
        intro l' hl'
        induction l' with
        | nil => ext k; simp [coeff_eulerPolyT, eulerPoly, Polynomial.coeff_one]; split_ifs <;> simp
        | cons a r ihr =>
          simp only [List.map_cons, List.prod_cons, eulerPolyT_mul]
          rw [hl' a List.mem_cons_self, ihr (fun j hj => hl' j (List.mem_cons_of_mem a hj))]
          ring
      apply hgen
      intro j hj
      rw [eulerPolyT_add, eulerPolyT_C, eulerPoly_C, map_zero, zero_add]
      exact hφ i List.mem_cons_self j (List.mem_cons_of_mem i hj) (fun h => hl.1 (h ▸ hj))
    have h1 : ModEq d (Polynomial.C (MvPolynomial.C (c i)) * applyAlphaEulerT f c l F)
        (Polynomial.C (MvPolynomial.C (c i)) * ((l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * F)) :=
      (ModEq.refl _).mul hih
    have h2 : ModEq d (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (f i) (applyAlphaEulerT f c l F))
        (φ i * ((l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * F)) := by
      have h2a := (ModEq.refl (Polynomial.C (MvPolynomial.C RatFunc.X))).mul (hih.eulerPolyT (f i))
      rw [eulerPolyT_mul, hderiv_prod, zero_mul, zero_add] at h2a
      have h2b : Polynomial.C (MvPolynomial.C RatFunc.X) *
            ((l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * eulerPolyT (f i) F) =
          (l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod *
            (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (f i) F) := by ring
      rw [h2b] at h2a
      have h2c := (ModEq.refl (l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod).mul
        (hF i List.mem_cons_self)
      have h2d : (l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * (φ i * F) =
          φ i * ((l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * F) := by ring
      rw [h2d] at h2c
      exact h2a.trans h2c
    have hsum := h1.add h2
    have hrhs : Polynomial.C (MvPolynomial.C (c i)) * ((l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * F) +
        φ i * ((l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * F) =
        (Polynomial.C (MvPolynomial.C (c i)) + φ i) * (l.map fun j => Polynomial.C (MvPolynomial.C (c j)) + φ j).prod * F := by ring
    rwa [hrhs] at hsum

/-- The `k`-th factor of the truncated Cauchy kernel in `Polynomial Rxy`. -/
def cauchyFactor (n d k : ℕ) : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient) :=
  ∑ m ∈ Finset.range (d + 1),
    Polynomial.C
      (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
         MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) *
      Polynomial.X ^ (k * m)

/-- Truncated Cauchy kernel `∏_{k=1}^d cauchyFactor n d k` in `Polynomial Rxy`. -/
def cauchyKernelT (n d : ℕ) : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient) :=
  ∏ k ∈ (Finset.range (d + 1)).erase 0, cauchyFactor n d k

/-- The degree-`d` slice of the Cauchy kernel: `∑_{|μ|=d} (z_μ α^{ℓ(μ)})⁻¹ p_μ(x) p_μ(y)`. -/
def cauchySlice (n d : ℕ) : MvPolynomial (Fin n ⊕ Fin n) Coefficient :=
  ∑ μ ∈ shapesOfCard d,
    MvPolynomial.C (((centralizerSize μ : Coefficient) * (RatFunc.X : Coefficient) ^ μ.rowLens.length)⁻¹) *
      MvPolynomial.rename Sum.inl (powerSymmetric n μ) *
      MvPolynomial.rename Sum.inr (powerSymmetric n μ)

lemma ratFunc_X_ne_zero : (RatFunc.X : Coefficient) ≠ 0 := by
  intro h
  have h1 : algebraMap (Polynomial ℚ) Coefficient Polynomial.X = algebraMap (Polynomial ℚ) Coefficient 0 := by
    simpa [RatFunc.algebraMap_X] using h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial ℚ) Coefficient h1)

lemma eulerPoly_rename_inl_psum (n k : ℕ) (i : Fin n) :
    eulerPoly (@Sum.inl (Fin n) (Fin n) i)
      (MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (MvPolynomial.psum (Fin n) Coefficient k)) =
      MvPolynomial.C (k : Coefficient) * MvPolynomial.X (@Sum.inl (Fin n) (Fin n) i) ^ k := by
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.rename_X]
  have hsum : ∀ (S : Finset (Fin n)),
      eulerPoly (@Sum.inl (Fin n) (Fin n) i)
        (∑ j ∈ S, (MvPolynomial.X (@Sum.inl (Fin n) (Fin n) j) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ k) =
      ∑ j ∈ S, eulerPoly (@Sum.inl (Fin n) (Fin n) i)
        ((MvPolynomial.X (@Sum.inl (Fin n) (Fin n) j) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [eulerPoly]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eulerPoly_add, ih]
  rw [hsum Finset.univ, Finset.sum_eq_single i]
  · rw [MvPolynomial.X_pow_eq_monomial, eulerPoly_monomial, smul_monomial, smul_eq_mul,
        Finsupp.single_eq_same, mul_one, MvPolynomial.C_mul_monomial, mul_one]
  · intro j _ hji
    rw [MvPolynomial.X_pow_eq_monomial, eulerPoly_monomial,
        Finsupp.single_eq_of_ne (fun h => hji (Sum.inl.inj h).symm)]
    simp
  · intro hn; exact absurd (Finset.mem_univ _) hn

lemma eulerPoly_rename_inr_psum (n k : ℕ) (j : Fin n) :
    eulerPoly (@Sum.inr (Fin n) (Fin n) j)
      (MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (MvPolynomial.psum (Fin n) Coefficient k)) =
      MvPolynomial.C (k : Coefficient) * MvPolynomial.X (@Sum.inr (Fin n) (Fin n) j) ^ k := by
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.rename_X]
  have hsum : ∀ (S : Finset (Fin n)),
      eulerPoly (@Sum.inr (Fin n) (Fin n) j)
        (∑ i ∈ S, (MvPolynomial.X (@Sum.inr (Fin n) (Fin n) i) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ k) =
      ∑ i ∈ S, eulerPoly (@Sum.inr (Fin n) (Fin n) j)
        ((MvPolynomial.X (@Sum.inr (Fin n) (Fin n) i) : MvPolynomial (Fin n ⊕ Fin n) Coefficient) ^ k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [eulerPoly]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eulerPoly_add, ih]
  rw [hsum Finset.univ, Finset.sum_eq_single j]
  · rw [MvPolynomial.X_pow_eq_monomial, eulerPoly_monomial, smul_monomial, smul_eq_mul,
        Finsupp.single_eq_same, mul_one, MvPolynomial.C_mul_monomial, mul_one]
  · intro i _ hij
    rw [MvPolynomial.X_pow_eq_monomial, eulerPoly_monomial,
        Finsupp.single_eq_of_ne (fun h => hij (Sum.inr.inj h).symm)]
    simp
  · intro hn; exact absurd (Finset.mem_univ _) hn

lemma eulerPoly_rename_inl_of_inr (n : ℕ) (i : Fin n) (p : SymmetricPolynomial n) :
    eulerPoly (Sum.inl i) (MvPolynomial.rename Sum.inr p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, eulerPoly_add, hp, hq, add_zero]
  | monomial e c =>
    rw [MvPolynomial.rename_monomial, eulerPoly_monomial]
    have h0 : (Finsupp.mapDomain Sum.inr e) (Sum.inl i) = 0 :=
      Finsupp.mapDomain_of_notMem_range e (Sum.inl i) (by simp)
    simp [h0]

lemma eulerPoly_rename_inr_of_inl (n : ℕ) (j : Fin n) (p : SymmetricPolynomial n) :
    eulerPoly (Sum.inr j) (MvPolynomial.rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, eulerPoly_add, hp, hq, add_zero]
  | monomial e c =>
    rw [MvPolynomial.rename_monomial, eulerPoly_monomial]
    have h0 : (Finsupp.mapDomain Sum.inl e) (Sum.inr j) = 0 :=
      Finsupp.mapDomain_of_notMem_range e (Sum.inr j) (by simp)
    simp [h0]

private lemma c_mul_rearr_inl (c₁ c₂ c₃ c₄ d' : Coefficient)
    (a b : MvPolynomial (Fin n ⊕ Fin n) Coefficient) (h : c₁ * c₂ * c₃ * c₄ = d') :
    MvPolynomial.C c₁ * (MvPolynomial.C c₂ * (MvPolynomial.C c₃ * a * (MvPolynomial.C c₄ * b))) =
      MvPolynomial.C d' * (b * a) := by
  have : MvPolynomial.C c₁ * (MvPolynomial.C c₂ * (MvPolynomial.C c₃ * a * (MvPolynomial.C c₄ * b))) =
      MvPolynomial.C (c₁ * c₂ * c₃ * c₄) * (b * a) := by
    simp only [map_mul]; ring
  rw [this, h]

private lemma c_mul_rearr_inr (c₁ c₂ c₃ c₄ d' : Coefficient)
    (a b₁ b₂ : MvPolynomial (Fin n ⊕ Fin n) Coefficient) (h : c₁ * c₂ * c₃ * c₄ = d') :
    MvPolynomial.C c₁ * (MvPolynomial.C c₂ * (MvPolynomial.C c₃ * a * (b₁ * (MvPolynomial.C c₄ * b₂)))) =
      MvPolynomial.C d' * (b₂ * b₁ * a) := by
  have : MvPolynomial.C c₁ * (MvPolynomial.C c₂ * (MvPolynomial.C c₃ * a * (b₁ * (MvPolynomial.C c₄ * b₂)))) =
      MvPolynomial.C (c₁ * c₂ * c₃ * c₄) * (b₂ * b₁ * a) := by
    simp only [map_mul]; ring
  rw [this, h]

lemma eulerPolyT_cauchyFactor_inl {n d k : ℕ} (hk : 0 < k) (i : Fin n) :
    ModEq d
      (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inl i) (cauchyFactor n d k))
      (Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
        Polynomial.X ^ k * cauchyFactor n d k) := by
  unfold cauchyFactor
  rw [eulerPolyT_sum, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      Polynomial.C (MvPolynomial.C RatFunc.X) *
        eulerPolyT (Sum.inl i)
          (Polynomial.C (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) * Polynomial.X ^ (k * m)) =
      if m = 0 then 0 else
        Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
          Polynomial.X ^ k *
          (Polynomial.C (MvPolynomial.C ((((m - 1).factorial : Coefficient) * (k : Coefficient) ^ (m - 1) * (RatFunc.X : Coefficient) ^ (m - 1))⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ (m - 1)) * Polynomial.X ^ (k * (m - 1))) := by
    intro m _
    rw [eulerPolyT_mul, eulerPolyT_X_pow, mul_zero, add_zero, eulerPolyT_C, eulerPoly_mul, eulerPoly_C,
        zero_mul, zero_add]
    cases m with
    | zero => simp [eulerPoly]
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), Nat.succ_sub_one]
      have hpow_d : ∀ (a : MvPolynomial (Fin n ⊕ Fin n) Coefficient) (r : ℕ),
          eulerPoly (Sum.inl i) (a ^ (r + 1)) = MvPolynomial.C ((r + 1 : ℕ) : Coefficient) * a ^ r * eulerPoly (Sum.inl i) a := by
        intro a r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, eulerPoly_mul, ihr]
          push_cast
          simp only [map_add, map_one]
          ring
      rw [hpow_d, eulerPoly_mul, eulerPoly_rename_inl_psum, eulerPoly_rename_inl_of_inr, mul_zero, add_zero]
      have hk_ne : (k : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      have hm_ne : ((m + 1 : ℕ) : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac_ne : (m.factorial : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hX_ne : (RatFunc.X : Coefficient) ≠ 0 := ratFunc_X_ne_zero
      have hcoeff : RatFunc.X * ((((m + 1).factorial : Coefficient) * (k : Coefficient) ^ (m + 1) * (RatFunc.X : Coefficient) ^ (m + 1))⁻¹) *
          ((m + 1 : ℕ) : Coefficient) * (k : Coefficient) =
          (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) := by
        rw [Nat.factorial_succ, pow_succ, pow_succ]
        push_cast
        field_simp [hk_ne, hm_ne, hfac_ne, hX_ne]
      have hpowX : (Polynomial.X : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient)) ^ (k * (m + 1)) =
          Polynomial.X ^ k * Polynomial.X ^ (k * m) := by rw [mul_add, mul_one, pow_add, mul_comm (Polynomial.X ^ k)]
      rw [hpowX]
      have hmid :
          MvPolynomial.C RatFunc.X *
            (MvPolynomial.C ((((m + 1).factorial : Coefficient) * (k : Coefficient) ^ (m + 1) * (RatFunc.X : Coefficient) ^ (m + 1))⁻¹) *
              (MvPolynomial.C ((m + 1 : ℕ) : Coefficient) *
                (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
                  MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m *
                (MvPolynomial.C (k : Coefficient) * MvPolynomial.X (Sum.inl i) ^ k *
                  MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)))) =
          (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
            (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
              (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
                MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) := by
        rw [mul_assoc (MvPolynomial.C (k : Coefficient))]
        rw [c_mul_rearr_inl _ _ _ _ _ _ _ hcoeff]
        rw [mul_left_comm, mul_assoc]
      have hC_step : ∀ (u₁ u₂ u₃ : MvPolynomial (Fin n ⊕ Fin n) Coefficient) (q₁ q₂ : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient)),
          u₁ * u₂ = u₃ →
          Polynomial.C u₁ * (Polynomial.C u₂ * (q₁ * q₂)) = Polynomial.C u₃ * (q₁ * q₂) := fun _ _ _ _ _ h => by
        rw [← mul_assoc, ← Polynomial.C_mul, h]
      rw [hC_step _ _ _ _ _ hmid]
      rw [Polynomial.C_mul]
      generalize Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) = A
      generalize Polynomial.C (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
          MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) = B
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one]
  rw [← Finset.mul_sum]
  -- Compare `∑_{m=0}^{d-1}` with `∑_{m=0}^d`: they differ ONLY by `m = d`, which has `X ^ (k * (d + 1))`!
  rw [Finset.sum_range_succ (n := d), mul_add]
  have hdrop : ModEq d
      (Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
        Polynomial.X ^ k *
        (Polynomial.C (MvPolynomial.C (((d.factorial : Coefficient) * (k : Coefficient) ^ d * (RatFunc.X : Coefficient) ^ d)⁻¹) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ d) * Polynomial.X ^ (k * d)))
      0 := by
    have hre : Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
          Polynomial.X ^ k *
          (Polynomial.C (MvPolynomial.C (((d.factorial : Coefficient) * (k : Coefficient) ^ d * (RatFunc.X : Coefficient) ^ d)⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ d) * Polynomial.X ^ (k * d)) =
        Polynomial.X ^ (k * (d + 1)) *
          (Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
           Polynomial.C (MvPolynomial.C (((d.factorial : Coefficient) * (k : Coefficient) ^ d * (RatFunc.X : Coefficient) ^ d)⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ d)) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [hre]
    apply ModEq.X_pow_mul_zero
    have : d + 1 ≤ k * (d + 1) := Nat.le_mul_of_pos_left (d + 1) hk
    omega
  have hfinal := (ModEq.refl (d := d)
    (Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
      Polynomial.X ^ k *
      ∑ m ∈ Finset.range d,
        Polynomial.C (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) * Polynomial.X ^ (k * m))).add hdrop.symm
  simpa only [add_zero] using hfinal

lemma eulerPolyT_cauchyFactor_inr {n d k : ℕ} (hk : 0 < k) (j : Fin n) :
    ModEq d
      (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inr j) (cauchyFactor n d k))
      (Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
        Polynomial.X ^ k * cauchyFactor n d k) := by
  unfold cauchyFactor
  rw [eulerPolyT_sum, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      Polynomial.C (MvPolynomial.C RatFunc.X) *
        eulerPolyT (Sum.inr j)
          (Polynomial.C (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) * Polynomial.X ^ (k * m)) =
      if m = 0 then 0 else
        Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
          Polynomial.X ^ k *
          (Polynomial.C (MvPolynomial.C ((((m - 1).factorial : Coefficient) * (k : Coefficient) ^ (m - 1) * (RatFunc.X : Coefficient) ^ (m - 1))⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ (m - 1)) * Polynomial.X ^ (k * (m - 1))) := by
    intro m _
    rw [eulerPolyT_mul, eulerPolyT_X_pow, mul_zero, add_zero, eulerPolyT_C, eulerPoly_mul, eulerPoly_C,
        zero_mul, zero_add]
    cases m with
    | zero => simp [eulerPoly]
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), Nat.succ_sub_one]
      have hpow_d : ∀ (a : MvPolynomial (Fin n ⊕ Fin n) Coefficient) (r : ℕ),
          eulerPoly (Sum.inr j) (a ^ (r + 1)) = MvPolynomial.C ((r + 1 : ℕ) : Coefficient) * a ^ r * eulerPoly (Sum.inr j) a := by
        intro a r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, eulerPoly_mul, ihr]
          push_cast
          simp only [map_add, map_one]
          ring
      rw [hpow_d, eulerPoly_mul, eulerPoly_rename_inr_of_inl, zero_mul, zero_add, eulerPoly_rename_inr_psum]
      have hk_ne : (k : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      have hm_ne : ((m + 1 : ℕ) : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac_ne : (m.factorial : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hX_ne : (RatFunc.X : Coefficient) ≠ 0 := ratFunc_X_ne_zero
      have hcoeff : RatFunc.X * ((((m + 1).factorial : Coefficient) * (k : Coefficient) ^ (m + 1) * (RatFunc.X : Coefficient) ^ (m + 1))⁻¹) *
          ((m + 1 : ℕ) : Coefficient) * (k : Coefficient) =
          (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) := by
        rw [Nat.factorial_succ, pow_succ, pow_succ]
        push_cast
        field_simp [hk_ne, hm_ne, hfac_ne, hX_ne]
      have hpowX : (Polynomial.X : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient)) ^ (k * (m + 1)) =
          Polynomial.X ^ k * Polynomial.X ^ (k * m) := by rw [mul_add, mul_one, pow_add, mul_comm (Polynomial.X ^ k)]
      rw [hpowX]
      have hmid :
          MvPolynomial.C RatFunc.X *
            (MvPolynomial.C ((((m + 1).factorial : Coefficient) * (k : Coefficient) ^ (m + 1) * (RatFunc.X : Coefficient) ^ (m + 1))⁻¹) *
              (MvPolynomial.C ((m + 1 : ℕ) : Coefficient) *
                (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
                  MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m *
                (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
                  (MvPolynomial.C (k : Coefficient) * MvPolynomial.X (Sum.inr j) ^ k)))) =
          (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
            (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
              (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
                MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) := by
        rw [c_mul_rearr_inr _ _ _ _ _ _ _ _ hcoeff]
        rw [mul_left_comm, mul_assoc]
      have hC_step : ∀ (u₁ u₂ u₃ : MvPolynomial (Fin n ⊕ Fin n) Coefficient) (q₁ q₂ : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient)),
          u₁ * u₂ = u₃ →
          Polynomial.C u₁ * (Polynomial.C u₂ * (q₁ * q₂)) = Polynomial.C u₃ * (q₁ * q₂) := fun _ _ _ _ _ h => by
        rw [← mul_assoc, ← Polynomial.C_mul, h]
      rw [hC_step _ _ _ _ _ hmid]
      rw [Polynomial.C_mul]
      generalize Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) = A
      generalize Polynomial.C (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
          MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) = B
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one]
  rw [← Finset.mul_sum]
  rw [Finset.sum_range_succ (n := d), mul_add]
  have hdrop : ModEq d
      (Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
        Polynomial.X ^ k *
        (Polynomial.C (MvPolynomial.C (((d.factorial : Coefficient) * (k : Coefficient) ^ d * (RatFunc.X : Coefficient) ^ d)⁻¹) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ d) * Polynomial.X ^ (k * d)))
      0 := by
    have hre : Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
          Polynomial.X ^ k *
          (Polynomial.C (MvPolynomial.C (((d.factorial : Coefficient) * (k : Coefficient) ^ d * (RatFunc.X : Coefficient) ^ d)⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ d) * Polynomial.X ^ (k * d)) =
        Polynomial.X ^ (k * (d + 1)) *
          (Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
           Polynomial.C (MvPolynomial.C (((d.factorial : Coefficient) * (k : Coefficient) ^ d * (RatFunc.X : Coefficient) ^ d)⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ d)) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [hre]
    apply ModEq.X_pow_mul_zero
    have : d + 1 ≤ k * (d + 1) := Nat.le_mul_of_pos_left (d + 1) hk
    omega
  have hfinal := (ModEq.refl (d := d)
    (Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
      Polynomial.X ^ k *
      ∑ m ∈ Finset.range d,
        Polynomial.C (MvPolynomial.C (((m.factorial : Coefficient) * (k : Coefficient) ^ m * (RatFunc.X : Coefficient) ^ m)⁻¹) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) ^ m) * Polynomial.X ^ (k * m))).add hdrop.symm
  simpa only [add_zero] using hfinal

lemma eulerPolyT_cauchyKernelT_inl (n d : ℕ) (i : Fin n) :
    ModEq d
      (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inl i) (cauchyKernelT n d))
      ((∑ k ∈ (Finset.range (d + 1)).erase 0,
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
            Polynomial.X ^ k) * cauchyKernelT n d) := by
  have hgen : ∀ S : Finset ℕ, (∀ k ∈ S, 0 < k) →
      ModEq d
        (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inl i) (∏ k ∈ S, cauchyFactor n d k))
        ((∑ k ∈ S,
            Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
              Polynomial.X ^ k) * ∏ k ∈ S, cauchyFactor n d k) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, zero_mul]
      have h0 : eulerPolyT (Sum.inl i) (1 : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient)) = 0 := by
        ext k; simp [coeff_eulerPolyT, eulerPoly, Polynomial.coeff_one]; split_ifs <;> simp
      rw [h0, mul_zero]
      exact ModEq.refl 0
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, eulerPolyT_mul, mul_add]
      have h1 := (eulerPolyT_cauchyFactor_inl (n := n) (d := d) (hS a (Finset.mem_insert_self _ _)) i).mul
        (ModEq.refl (∏ k ∈ S, cauchyFactor n d k))
      have h2 := (ModEq.refl (cauchyFactor n d a)).mul
        (ih (fun k hk => hS k (Finset.mem_insert_of_mem hk)))
      have hre1 : Polynomial.C (MvPolynomial.C RatFunc.X) * (eulerPolyT (Sum.inl i) (cauchyFactor n d a) * ∏ k ∈ S, cauchyFactor n d k) =
          (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inl i) (cauchyFactor n d a)) * ∏ k ∈ S, cauchyFactor n d k := by ring
      have hre2 : Polynomial.C (MvPolynomial.C RatFunc.X) * (cauchyFactor n d a * eulerPolyT (Sum.inl i) (∏ k ∈ S, cauchyFactor n d k)) =
          cauchyFactor n d a * (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inl i) (∏ k ∈ S, cauchyFactor n d k)) := by ring
      rw [hre1, hre2]
      have hsum := h1.add h2
      have hrhs : Polynomial.C (MvPolynomial.X (Sum.inl i) ^ a * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient a)) *
            Polynomial.X ^ a * cauchyFactor n d a * ∏ k ∈ S, cauchyFactor n d k +
          cauchyFactor n d a * ((∑ k ∈ S, Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
            Polynomial.X ^ k) * ∏ k ∈ S, cauchyFactor n d k) =
          (Polynomial.C (MvPolynomial.X (Sum.inl i) ^ a * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient a)) *
            Polynomial.X ^ a +
           ∑ k ∈ S, Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
            Polynomial.X ^ k) * (cauchyFactor n d a * ∏ k ∈ S, cauchyFactor n d k) := by ring
      rwa [hrhs] at hsum
  exact hgen _ (fun k hk => Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1)

lemma eulerPolyT_cauchyKernelT_inr (n d : ℕ) (j : Fin n) :
    ModEq d
      (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inr j) (cauchyKernelT n d))
      ((∑ k ∈ (Finset.range (d + 1)).erase 0,
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
            Polynomial.X ^ k) * cauchyKernelT n d) := by
  have hgen : ∀ S : Finset ℕ, (∀ k ∈ S, 0 < k) →
      ModEq d
        (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inr j) (∏ k ∈ S, cauchyFactor n d k))
        ((∑ k ∈ S,
            Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
              Polynomial.X ^ k) * ∏ k ∈ S, cauchyFactor n d k) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, zero_mul]
      have h0 : eulerPolyT (Sum.inr j) (1 : Polynomial (MvPolynomial (Fin n ⊕ Fin n) Coefficient)) = 0 := by
        ext k; simp [coeff_eulerPolyT, eulerPoly, Polynomial.coeff_one]; split_ifs <;> simp
      rw [h0, mul_zero]
      exact ModEq.refl 0
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, eulerPolyT_mul, mul_add]
      have h1 := (eulerPolyT_cauchyFactor_inr (n := n) (d := d) (hS a (Finset.mem_insert_self _ _)) j).mul
        (ModEq.refl (∏ k ∈ S, cauchyFactor n d k))
      have h2 := (ModEq.refl (cauchyFactor n d a)).mul
        (ih (fun k hk => hS k (Finset.mem_insert_of_mem hk)))
      have hre1 : Polynomial.C (MvPolynomial.C RatFunc.X) * (eulerPolyT (Sum.inr j) (cauchyFactor n d a) * ∏ k ∈ S, cauchyFactor n d k) =
          (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inr j) (cauchyFactor n d a)) * ∏ k ∈ S, cauchyFactor n d k := by ring
      have hre2 : Polynomial.C (MvPolynomial.C RatFunc.X) * (cauchyFactor n d a * eulerPolyT (Sum.inr j) (∏ k ∈ S, cauchyFactor n d k)) =
          cauchyFactor n d a * (Polynomial.C (MvPolynomial.C RatFunc.X) * eulerPolyT (Sum.inr j) (∏ k ∈ S, cauchyFactor n d k)) := by ring
      rw [hre1, hre2]
      have hsum := h1.add h2
      have hrhs : Polynomial.C (MvPolynomial.X (Sum.inr j) ^ a * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient a)) *
            Polynomial.X ^ a * cauchyFactor n d a * ∏ k ∈ S, cauchyFactor n d k +
          cauchyFactor n d a * ((∑ k ∈ S, Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
            Polynomial.X ^ k) * ∏ k ∈ S, cauchyFactor n d k) =
          (Polynomial.C (MvPolynomial.X (Sum.inr j) ^ a * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient a)) *
            Polynomial.X ^ a +
           ∑ k ∈ S, Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
            Polynomial.X ^ k) * (cauchyFactor n d a * ∏ k ∈ S, cauchyFactor n d k) := by ring
      rwa [hrhs] at hsum
  exact hgen _ (fun k hk => Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1)

lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma list_prod_flatMap {α M : Type*} [CommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma finset_sum_map_toList {α M : Type*} [AddCommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

lemma finset_prod_map_toList {α M : Type*} [CommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).prod = ∏ x ∈ S, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

lemma coeff_cauchyKernelT (n d : ℕ) : (cauchyKernelT n d).coeff d = cauchySlice n d := by
  unfold cauchyKernelT cauchyFactor cauchySlice
  let S := (Finset.range (d + 1)).erase 0
  rw [Finset.prod_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ g ∈ S.pi (fun _ => Finset.range (d + 1)),
      (∏ k ∈ S.attach,
        Polynomial.C
          (MvPolynomial.C ((((g k.1 k.2).factorial : Coefficient) * (k.1 : Coefficient) ^ (g k.1 k.2) *
            (RatFunc.X : Coefficient) ^ (g k.1 k.2))⁻¹) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k.1) *
             MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k.1)) ^ (g k.1 k.2)) *
          Polynomial.X ^ (k.1 * g k.1 k.2)).coeff d =
      if ∑ k ∈ S.attach, k.1 * g k.1 k.2 = d then
        ∏ k ∈ S.attach,
          MvPolynomial.C ((((g k.1 k.2).factorial : Coefficient) * (k.1 : Coefficient) ^ (g k.1 k.2) *
            (RatFunc.X : Coefficient) ^ (g k.1 k.2))⁻¹) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k.1) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k.1)) ^ (g k.1 k.2)
      else 0 := by
    intro g _
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
    by_cases h : ∑ k ∈ S.attach, k.1 * g k.1 k.2 = d
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun g _ => shapeOfList (S.attach.toList.flatMap fun k => List.replicate (g k.1 k.2) k.1))
    (fun μ _ => fun k _ => μ.rowLens.count k)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg
    rw [mem_shapesOfCard]
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun k => List.replicate (g k.1 k.2) k.1), 0 < x := by
      intro x hx
      rw [List.mem_flatMap] at hx
      obtain ⟨k, _, hxk⟩ := hx
      rw [List.mem_replicate] at hxk
      rw [hxk.2]
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp k.2).1
    rw [shapeOfList_card _ hpos, list_sum_flatMap]
    have hsum_list : (S.attach.toList.map fun k => (List.replicate (g k.1 k.2) k.1).sum).sum =
        ∑ k ∈ S.attach, k.1 * g k.1 k.2 := by
      have h1 : ∀ k : {x // x ∈ S}, (List.replicate (g k.1 k.2) k.1).sum = k.1 * g k.1 k.2 := fun k => by
        simp [List.sum_replicate, mul_comm]
      simp_rw [h1]
      exact finset_sum_map_toList S.attach (fun k => k.1 * g k.1 k.2)
    rw [hsum_list, hg.2]
  · intro μ hμ
    have hμd : μ.card = d := mem_shapesOfCard.mp hμ
    rw [Finset.mem_filter, Finset.mem_pi]
    have hcount_sum : ∑ k ∈ S.attach, k.1 * μ.rowLens.count k.1 = d := by
      rw [← hμd, card_eq_sum_rowLen, sum_range_eq_list_sum, YoungDiagram.length_rowLens]
      have hrl : ((List.range (μ.colLen 0)).map μ.rowLen).sum = μ.rowLens.sum := rfl
      rw [hrl, Finset.sum_attach S (fun k => k * μ.rowLens.count k)]
      have hmemS : ∀ x ∈ μ.rowLens, x ∈ S := fun x hx => by
        rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨Nat.ne_of_gt (YoungDiagram.pos_of_mem_rowLens μ x hx), ?_⟩
        rw [YoungDiagram.rowLens, List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact Nat.lt_succ_of_le ((rowLen_le_card μ i).trans hμd.le)
      have hlist_sum : ∀ l : List ℕ, (∀ x ∈ l, x ∈ S) → ∑ k ∈ S, k * l.count k = l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.sum_cons, ← ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          have haS : a ∈ S := hl a List.mem_cons_self
          rw [← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ haS]
          simp only [List.count_cons_self]
          have hother : ∑ k ∈ S.erase a, k * (a :: t).count k = ∑ k ∈ S.erase a, k * t.count k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hk).1)]
          rw [hother]; ring
      exact hlist_sum μ.rowLens hmemS
    refine ⟨fun k hk => Finset.mem_range.mpr ?_, hcount_sum⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    have hle : k * μ.rowLens.count k ≤ d := by
      rw [← hcount_sum]
      exact Finset.single_le_sum (f := fun x : {x // x ∈ S} => x.1 * μ.rowLens.count x.1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_attach S ⟨k, hk⟩)
    have : μ.rowLens.count k ≤ k * μ.rowLens.count k := Nat.le_mul_of_pos_left _ hk_pos
    omega
  · intro g hg
    funext k hk
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (g a.1 a.2) a.1), 0 < x := by
      intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
      rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
    have hfilt : (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1).filter (· ≠ 0) =
        S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1 :=
      List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
    have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1)
    rw [hfilt] at hperm
    rw [hperm.count_eq]
    have hcount_flat : ∀ (l : List {x // x ∈ S}), l.Nodup →
        (l.flatMap fun a => List.replicate (g a.1 a.2) a.1).count k =
          if ⟨k, hk⟩ ∈ l then g k hk else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
        by_cases hak : a.1 = k
        · have ha_eq : a = ⟨k, hk⟩ := Subtype.ext hak
          subst ha_eq
          simp [hl.1]
        · have hne : a ≠ ⟨k, hk⟩ := fun h => hak (congr_arg Subtype.val h)
          simp [hak, Ne.symm hne]
    rw [hcount_flat _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.mpr (Finset.mem_attach S ⟨k, hk⟩))]
  · intro μ hμ
    have hμd : μ.card = d := mem_shapesOfCard.mp hμ
    have hmemS : ∀ x ∈ μ.rowLens, x ∈ S := fun x hx => by
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨Nat.ne_of_gt (YoungDiagram.pos_of_mem_rowLens μ x hx), ?_⟩
      rw [YoungDiagram.rowLens, List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact Nat.lt_succ_of_le ((rowLen_le_card μ i).trans hμd.le)
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (μ.rowLens.count a.1) a.1), 0 < x := by
      intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
      rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
    have hfilt : (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1).filter (· ≠ 0) =
        S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1 :=
      List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
    have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1)
    rw [hfilt] at hperm
    have hperm2 : (shapeOfList (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1)).rowLens.Perm μ.rowLens := by
      rw [List.perm_iff_count]
      intro x
      rw [hperm.count_eq]
      have hcount_flat : ∀ (l : List {a // a ∈ S}), l.Nodup →
          (l.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1).count x =
            if hx : x ∈ S then (if ⟨x, hx⟩ ∈ l then μ.rowLens.count x else 0) else 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
          by_cases hax : a.1 = x
          · subst hax
            simp [a.2, hl.1]
          · by_cases hxS : x ∈ S
            · have hne : a ≠ ⟨x, hxS⟩ := fun h => hax (congr_arg Subtype.val h)
              simp [hxS, hax, Ne.symm hne]
            · simp [hxS, hax]
      rw [hcount_flat _ (Finset.nodup_toList _)]
      by_cases hxS : x ∈ S
      · simp [hxS, Finset.mem_toList]
      · rw [dif_neg hxS]
        symm
        exact List.count_eq_zero.mpr fun hx => hxS (hmemS x hx)
    have hrl_eq : (shapeOfList (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1)).rowLens = μ.rowLens :=
      hperm2.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
        (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
        (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
    exact YoungDiagram.equivListRowLens.injective (Subtype.ext hrl_eq)
  · intro g hg
    let μ := shapeOfList (S.attach.toList.flatMap fun k => List.replicate (g k.1 k.2) k.1)
    have hμd : μ.card = d := by
      rw [Finset.mem_filter] at hg
      have hpos : ∀ x ∈ S.attach.toList.flatMap (fun k => List.replicate (g k.1 k.2) k.1), 0 < x := by
        intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨k, _, hxk⟩ := hx
        rw [List.mem_replicate] at hxk; rw [hxk.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp k.2).1
      rw [shapeOfList_card _ hpos, list_sum_flatMap]
      have h1 : ∀ k : {x // x ∈ S}, (List.replicate (g k.1 k.2) k.1).sum = k.1 * g k.1 k.2 := fun k => by
        simp [List.sum_replicate, mul_comm]
      simp_rw [h1]
      rw [finset_sum_map_toList S.attach (fun k => k.1 * g k.1 k.2), hg.2]
    have hcount_eq : ∀ k : {x // x ∈ S}, μ.rowLens.count k.1 = g k.1 k.2 := by
      intro k
      have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (g a.1 a.2) a.1), 0 < x := by
        intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
        rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
      have hfilt : (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1).filter (· ≠ 0) =
          S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1 :=
        List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
      have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1)
      rw [hfilt] at hperm
      rw [hperm.count_eq]
      have hcount_flat : ∀ (l : List {a // a ∈ S}), l.Nodup →
          (l.flatMap fun a => List.replicate (g a.1 a.2) a.1).count k.1 =
            if k ∈ l then g k.1 k.2 else 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
          by_cases hak : a.1 = k.1
          · have ha_eq : a = k := Subtype.ext hak
            subst ha_eq; simp [hl.1]
          · have hne : a ≠ k := fun h => hak (congr_arg Subtype.val h)
            simp [hak, Ne.symm hne]
      rw [hcount_flat _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.mpr (Finset.mem_attach S k))]
    have hcent : centralizerSize μ = ∏ k ∈ S.attach, k.1 ^ (g k.1 k.2) * (g k.1 k.2).factorial := by
      unfold centralizerSize
      rw [hμd]
      change ∏ r ∈ S, r ^ μ.rowLens.count r * (μ.rowLens.count r).factorial = _
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun k _ => by rw [hcount_eq k]
    have hlen : μ.rowLens.length = ∑ k ∈ S.attach, g k.1 k.2 := by
      have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (g a.1 a.2) a.1), 0 < x := by
        intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
        rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
      have hfilt : (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1).filter (· ≠ 0) =
          S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1 :=
        List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
      have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1)
      rw [hfilt] at hperm
      rw [hperm.length_eq, List.length_flatMap]
      have h1 : ∀ k : {x // x ∈ S}, (List.replicate (g k.1 k.2) k.1).length = g k.1 k.2 := fun k => by simp
      simp_rw [h1]
      exact finset_sum_map_toList S.attach (fun k => g k.1 k.2)
    have hpow : powerSymmetric n μ = ∏ k ∈ S.attach, (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2) := by
      rw [← powerSymmetricR_eq, powerSymmetricR_eq_list_prod]
      have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (g a.1 a.2) a.1), 0 < x := by
        intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
        rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
      have hfilt : (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1).filter (· ≠ 0) =
          S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1 :=
        List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
      have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1)
      rw [hfilt] at hperm
      rw [(hperm.map _).prod_eq, List.map_flatMap, list_prod_flatMap]
      have h1 : ∀ k : {x // x ∈ S}, ((List.replicate (g k.1 k.2) k.1).map (MvPolynomial.psum (Fin n) Coefficient)).prod =
          (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2) := fun k => by
        rw [List.map_replicate, List.prod_replicate]
      simp_rw [h1]
      exact finset_prod_map_toList S.attach (fun k => (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2))
    rw [hcent, hlen, hpow]
    have hscal : (∏ k ∈ S.attach, (((g k.1 k.2).factorial : Coefficient) * (k.1 : Coefficient) ^ (g k.1 k.2) *
          (RatFunc.X : Coefficient) ^ (g k.1 k.2))⁻¹) =
        (((∏ k ∈ S.attach, k.1 ^ g k.1 k.2 * (g k.1 k.2).factorial : ℕ) : Coefficient) *
          (RatFunc.X : Coefficient) ^ ∑ k ∈ S.attach, g k.1 k.2)⁻¹ := by
      rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, Nat.cast_pow]; ring
    have hpol : (∏ k ∈ S.attach,
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k.1) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k.1)) ^ (g k.1 k.2)) =
        MvPolynomial.rename Sum.inl (∏ k ∈ S.attach, (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2)) *
        MvPolynomial.rename Sum.inr (∏ k ∈ S.attach, (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2)) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, hscal, hpol, mul_assoc]

/-- Helper 1 for `sekiguchiNum_cauchy_symm`: clear denominators in `SD_cauchy_symmetry_frac` to `Rxy`. -/
private lemma sekiguchi_poly_Rxy (n : ℕ) (u : Coefficient) :
    let Rxy := MvPolynomial (Fin n ⊕ Fin n) Coefficient
    let Qx : Fin n → Rxy := fun i => ∏ k : Fin n, (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k))
    let Qy : Fin n → Rxy := fun j => ∏ k : Fin n, (1 - MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j))
    let Φpoly : Fin n → Rxy := fun i =>
      ∑ k : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k) *
        ∏ r ∈ Finset.univ.erase k, (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr r))
    let Ψpoly : Fin n → Rxy := fun j =>
      ∑ k : Fin n, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j) *
        ∏ r ∈ Finset.univ.erase k, (1 - MvPolynomial.X (Sum.inl r) * MvPolynomial.X (Sum.inr j))
    MvPolynomial.rename Sum.inr (vandermondePoly n) *
      Matrix.det (Matrix.of fun i r : Fin n =>
        MvPolynomial.X (Sum.inl i) ^ r.val *
          (MvPolynomial.C (u + (r.val : Coefficient)) * Qx i + Φpoly i)) =
    MvPolynomial.rename Sum.inl (vandermondePoly n) *
      Matrix.det (Matrix.of fun j r : Fin n =>
        MvPolynomial.X (Sum.inr j) ^ r.val *
          (MvPolynomial.C (u + (r.val : Coefficient)) * Qy j + Ψpoly j)) := by
  intro Rxy Qx Qy Φpoly Ψpoly
  let Kxy := FractionRing Rxy
  let ι : Rxy →+* Kxy := algebraMap Rxy Kxy
  let Qall : Rxy := ∏ i : Fin n, Qx i
  have hQall_y : Qall = ∏ j : Fin n, Qy j := Finset.prod_comm
  apply IsFractionRing.injective Rxy Kxy
  have hfrac := SD_cauchy_symmetry_frac n u
  dsimp only at hfrac
  have h1sub_ne : ∀ i j : Fin n, (1 : Kxy) - ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr j)) ≠ 0 := by
    intro i j h0
    have hpoly : ι ((1 : Rxy) - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) = 0 := by
      simpa [map_sub, map_one, map_mul] using h0
    have hp0 : (1 : Rxy) - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) = 0 :=
      IsFractionRing.injective Rxy Kxy (by simpa using hpoly)
    have hc := congr_arg (MvPolynomial.coeff 0) hp0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, if_pos rfl, MvPolynomial.coeff_zero] at hc
    have hmul0 : MvPolynomial.coeff 0 (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) : Rxy) = 0 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, if_neg]
      intro h; have := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inl i)) h; simp at this
    rw [hmul0, sub_zero] at hc; exact one_ne_zero hc
  have hΦ_eq : ∀ i : Fin n,
      ι (Φpoly i) = ι (Qx i) * ∑ k : Fin n, ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr k)) /
        (1 - ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr k))) := by
    intro i
    simp only [Φpoly, Qx, map_sum, map_mul, map_prod, map_sub, map_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hne := h1sub_ne i k
    rw [mul_comm (1 - _), mul_assoc (∏ x ∈ Finset.univ.erase k, _), mul_div_cancel₀ _ hne]
    ring
  have hΨ_eq : ∀ j : Fin n,
      ι (Ψpoly j) = ι (Qy j) * ∑ k : Fin n, ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inr j)) /
        (1 - ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inr j))) := by
    intro j
    simp only [Ψpoly, Qy, map_sum, map_mul, map_prod, map_sub, map_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hne := h1sub_ne k j
    rw [mul_comm (1 - _), mul_assoc (∏ x ∈ Finset.univ.erase k, _), mul_div_cancel₀ _ hne]
    ring
  have hvx : ι (MvPolynomial.rename Sum.inl (vandermondePoly n)) =
      (Matrix.vandermonde fun i : Fin n => ι (MvPolynomial.X (Sum.inl i))).det := by
    rw [vandermondePoly, AlgHom.map_det, RingHom.map_det]
    congr 1; ext i r; simp [Matrix.vandermonde_apply]
  have hvy : ι (MvPolynomial.rename Sum.inr (vandermondePoly n)) =
      (Matrix.vandermonde fun j : Fin n => ι (MvPolynomial.X (Sum.inr j))).det := by
    rw [vandermondePoly, AlgHom.map_det, RingHom.map_det]
    congr 1; ext j r; simp [Matrix.vandermonde_apply]
  have hdetL : ι (Matrix.det (Matrix.of fun i r : Fin n =>
        MvPolynomial.X (Sum.inl i) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qx i + Φpoly i))) =
      ι Qall * Matrix.det (Matrix.of fun i r : Fin n =>
        ι (MvPolynomial.X (Sum.inl i)) ^ r.val *
          (ι (MvPolynomial.C u) + (r.val : Kxy) +
            ∑ k : Fin n, ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr k)) /
              (1 - ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr k))))) := by
    rw [RingHom.map_det]
    have hmat : ι.mapMatrix (Matrix.of fun i r : Fin n =>
          MvPolynomial.X (Sum.inl i) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qx i + Φpoly i)) =
        Matrix.of fun i r : Fin n => ι (Qx i) *
          ((Matrix.of fun i r : Fin n =>
            ι (MvPolynomial.X (Sum.inl i)) ^ r.val *
              (ι (MvPolynomial.C u) + (r.val : Kxy) +
                ∑ k : Fin n, ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr k)) /
                  (1 - ι (MvPolynomial.X (Sum.inl i)) * ι (MvPolynomial.X (Sum.inr k))))) i r) := by
      ext i r
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
        map_add, map_natCast, hΦ_eq i]
      ring
    rw [hmat, Matrix.det_mul_column]
    simp [Qall, map_prod]
  have hdetR : ι (Matrix.det (Matrix.of fun j r : Fin n =>
        MvPolynomial.X (Sum.inr j) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qy j + Ψpoly j))) =
      ι Qall * Matrix.det (Matrix.of fun j r : Fin n =>
        ι (MvPolynomial.X (Sum.inr j)) ^ r.val *
          (ι (MvPolynomial.C u) + (r.val : Kxy) +
            ∑ k : Fin n, ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inr j)) /
              (1 - ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inr j))))) := by
    rw [RingHom.map_det, hQall_y]
    have hmat : ι.mapMatrix (Matrix.of fun j r : Fin n =>
          MvPolynomial.X (Sum.inr j) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qy j + Ψpoly j)) =
        Matrix.of fun j r : Fin n => ι (Qy j) *
          ((Matrix.of fun j r : Fin n =>
            ι (MvPolynomial.X (Sum.inr j)) ^ r.val *
              (ι (MvPolynomial.C u) + (r.val : Kxy) +
                ∑ k : Fin n, ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inr j)) /
                  (1 - ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inr j))))) j r) := by
      ext j r
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
        map_add, map_natCast, hΨ_eq j]
      ring
    rw [hmat, Matrix.det_mul_column]
    simp [map_prod]
  change ι _ = ι _
  rw [map_mul, map_mul, hvx, hvy, hdetL, hdetR]
  linear_combination ι Qall * hfrac

/-- Helper 2 for `sekiguchiNum_cauchy_symm`: truncated determinant symmetry mod `X^{d+1}`. -/
private lemma sekiguchi_trunc_sym (n d : ℕ) (u : Coefficient) :
    let Rxy := MvPolynomial (Fin n ⊕ Fin n) Coefficient
    let φT : Fin n → Polynomial Rxy := fun i =>
      ∑ k ∈ (Finset.range (d + 1)).erase 0,
        Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
          Polynomial.X ^ k
    let ψT : Fin n → Polynomial Rxy := fun j =>
      ∑ k ∈ (Finset.range (d + 1)).erase 0,
        Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
          Polynomial.X ^ k
    ModEq d
      (Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        (Matrix.of fun i r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)).det)
      (Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) *
        (Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)).det) := by
  intro Rxy φT ψT
  let Qx : Fin n → Rxy := fun i => ∏ k : Fin n, (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k))
  let Qy : Fin n → Rxy := fun j => ∏ k : Fin n, (1 - MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j))
  have hQall_y : (∏ i : Fin n, Qx i) = ∏ j : Fin n, Qy j := Finset.prod_comm
  let Φpoly : Fin n → Rxy := fun i =>
    ∑ k : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k) *
      ∏ r ∈ Finset.univ.erase k, (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr r))
  let Ψpoly : Fin n → Rxy := fun j =>
    ∑ k : Fin n, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j) *
      ∏ r ∈ Finset.univ.erase k, (1 - MvPolynomial.X (Sum.inl r) * MvPolynomial.X (Sum.inr j))
  have hpoly_Rxy := sekiguchi_poly_Rxy n u
  dsimp only at hpoly_Rxy
  let substT : Rxy →+* Polynomial Rxy :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun s => match s with
        | Sum.inl i => Polynomial.C (MvPolynomial.X (Sum.inl i))
        | Sum.inr j => Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr j)))
  have hsubst_C : ∀ c : Coefficient, substT (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
    dsimp only [substT]; rw [MvPolynomial.eval₂Hom_C]; rfl
  have hsubst_inl : ∀ i : Fin n, substT (MvPolynomial.X (Sum.inl i)) = Polynomial.C (MvPolynomial.X (Sum.inl i)) := fun i => by
    dsimp only [substT]; rw [MvPolynomial.eval₂Hom_X']
  have hsubst_inr : ∀ j : Fin n, substT (MvPolynomial.X (Sum.inr j)) = Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr j)) := fun j => by
    dsimp only [substT]; rw [MvPolynomial.eval₂Hom_X']
  have hsubst_vx : substT (MvPolynomial.rename Sum.inl (vandermondePoly n)) =
      Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) := by
    rw [vandermondePoly, AlgHom.map_det, RingHom.map_det, RingHom.map_det]
    congr 1; ext i r; simp [Matrix.vandermonde_apply, hsubst_inl]
  have hsubst_vy : substT (MvPolynomial.rename Sum.inr (vandermondePoly n)) =
      Polynomial.X ^ (∑ r : Fin n, r.val) * Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) := by
    rw [vandermondePoly, AlgHom.map_det, RingHom.map_det, RingHom.map_det]
    have hmat : substT.mapMatrix ((MvPolynomial.rename Sum.inr).mapMatrix (Matrix.vandermonde fun i : Fin n => MvPolynomial.X i)) =
        Matrix.of fun j r : Fin n => Polynomial.X ^ r.val *
          ((Polynomial.C.mapMatrix ((MvPolynomial.rename Sum.inr).mapMatrix (Matrix.vandermonde fun i : Fin n => MvPolynomial.X i))) j r) := by
      apply Matrix.ext; intro j r
      simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.vandermonde_apply, Matrix.of_apply, map_pow, MvPolynomial.rename_X, hsubst_inr, mul_pow]
    rw [hmat, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum, ← RingHom.map_det]
  let QxT : Fin n → Polynomial Rxy := fun i => substT (Qx i)
  let QyT : Fin n → Polynomial Rxy := fun j => substT (Qy j)
  let ΦpolyT : Fin n → Polynomial Rxy := fun i => substT (Φpoly i)
  let ΨpolyT : Fin n → Polynomial Rxy := fun j => substT (Ψpoly j)
  have hsubst_eq := congr_arg substT hpoly_Rxy
  simp only [map_mul, hsubst_vx, hsubst_vy, RingHom.map_det] at hsubst_eq
  have hrhs_det :
      (substT.mapMatrix (Matrix.of fun j r : Fin n =>
        MvPolynomial.X (Sum.inr j) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qy j + Ψpoly j))).det =
      Polynomial.X ^ (∑ r : Fin n, r.val) *
        (Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QyT j + ΨpolyT j)).det := by
    have hmat : substT.mapMatrix (Matrix.of fun j r : Fin n =>
          MvPolynomial.X (Sum.inr j) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qy j + Ψpoly j)) =
        Matrix.of fun j r : Fin n => Polynomial.X ^ r.val *
          ((Matrix.of fun j r : Fin n =>
            Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
              (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QyT j + ΨpolyT j)) j r) := by
      apply Matrix.ext; intro j r
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
        map_add, hsubst_inr, hsubst_C, mul_pow, QyT, ΨpolyT]
      ring
    rw [hmat, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]
  have hlhs_det :
      (substT.mapMatrix (Matrix.of fun i r : Fin n =>
        MvPolynomial.X (Sum.inl i) ^ r.val * (MvPolynomial.C (u + (r.val : Coefficient)) * Qx i + Φpoly i))).det =
      (Matrix.of fun i r : Fin n =>
        Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QxT i + ΦpolyT i)).det := by
    congr 1; apply Matrix.ext; intro i r
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
      map_add, hsubst_inl, hsubst_C, QxT, ΦpolyT]
  rw [hlhs_det, hrhs_det] at hsubst_eq
  have hXpow_ne : (Polynomial.X : Polynomial Rxy) ^ (∑ r : Fin n, r.val) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hcancel_X :
      Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        (Matrix.of fun i r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QxT i + ΦpolyT i)).det =
      Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) *
        (Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QyT j + ΨpolyT j)).det := by
    apply mul_left_cancel₀ hXpow_ne
    linear_combination hsubst_eq
  have hgeom : ∀ (a : Rxy),
      ModEq d ((1 - Polynomial.X * Polynomial.C a) *
        ∑ k ∈ (Finset.range (d + 1)).erase 0, Polynomial.C (a ^ k) * Polynomial.X ^ k)
        (Polynomial.X * Polynomial.C a) := by
    intro a
    have htele : (1 - Polynomial.X * Polynomial.C a) *
          (∑ k ∈ (Finset.range (d + 1)).erase 0, (Polynomial.X * Polynomial.C a) ^ k) =
        Polynomial.X * Polynomial.C a - (Polynomial.X * Polynomial.C a) ^ (d + 1) := by
      have hsum_full : (1 - Polynomial.X * Polynomial.C a) *
            (∑ k ∈ Finset.range (d + 1), (Polynomial.X * Polynomial.C a) ^ k) =
          1 - (Polynomial.X * Polynomial.C a) ^ (d + 1) := by
        have := geom_sum_mul (Polynomial.X * Polynomial.C a) (d + 1)
        linear_combination -this
      have herase : ∑ k ∈ Finset.range (d + 1), (Polynomial.X * Polynomial.C a) ^ k =
          1 + ∑ k ∈ (Finset.range (d + 1)).erase 0, (Polynomial.X * Polynomial.C a) ^ k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos d)), pow_zero]
      rw [herase, mul_add, mul_one] at hsum_full
      linear_combination hsum_full
    have hrew : ∑ k ∈ (Finset.range (d + 1)).erase 0, Polynomial.C (a ^ k) * Polynomial.X ^ k =
        ∑ k ∈ (Finset.range (d + 1)).erase 0, (Polynomial.X * Polynomial.C a) ^ k := by
      refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, map_pow, mul_comm]
    rw [hrew, htele]
    have hdrop : ModEq d ((Polynomial.X * Polynomial.C a) ^ (d + 1)) 0 := by
      rw [mul_pow]
      exact ModEq.X_pow_mul_zero (Nat.lt_succ_self d) _
    have := (ModEq.refl (Polynomial.X * Polynomial.C a)).sub hdrop
    simpa only [sub_zero] using this
  have hsubst_1sub : ∀ i k : Fin n,
      substT (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k)) =
        1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k)) := fun i k => by
    rw [map_sub, map_one, map_mul, hsubst_inl, hsubst_inr, Polynomial.C_mul]; ring
  have hΦ_mod : ∀ i : Fin n, ModEq d (QxT i * φT i) (ΦpolyT i) := by
    intro i
    have hφ_swap : φT i = ∑ k : Fin n, ∑ m ∈ (Finset.range (d + 1)).erase 0,
        Polynomial.C ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k)) ^ m) * Polynomial.X ^ m := by
      dsimp only [φT]
      trans ∑ m ∈ (Finset.range (d + 1)).erase 0, ∑ k : Fin n,
          Polynomial.C ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k)) ^ m) * Polynomial.X ^ m
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.rename_X, Finset.mul_sum,
          Finset.sum_mul, mul_pow]
      · exact Finset.sum_comm
    rw [hφ_swap, Finset.mul_sum]
    have hΦ_exp : ΦpolyT i = ∑ k : Fin n,
        (Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k))) *
          ∏ r ∈ Finset.univ.erase k, (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr r))) := by
      dsimp only [ΦpolyT, Φpoly]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, hsubst_inl, hsubst_inr, map_prod]
      have h1 : Polynomial.C (MvPolynomial.X (Sum.inl i) : Rxy) *
            (Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr k) : Rxy)) =
          Polynomial.X * Polynomial.C ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k) : Rxy)) := by
        rw [Polynomial.C_mul]; ring
      rw [h1]
      congr 1
      exact Finset.prod_congr rfl fun r _ => hsubst_1sub i r
    rw [hΦ_exp]
    apply ModEq.sum
    intro k _
    have hQx_exp : QxT i = (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k))) *
        ∏ r ∈ Finset.univ.erase k, (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr r))) := by
      dsimp only [QxT, Qx]
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hsubst_1sub i k]
      congr 1
      exact Finset.prod_congr rfl fun r _ => hsubst_1sub i r
    rw [hQx_exp, mul_right_comm]
    exact (hgeom _).mul (ModEq.refl _)
  have hΨ_mod : ∀ j : Fin n, ModEq d (QyT j * ψT j) (ΨpolyT j) := by
    intro j
    have hψ_swap : ψT j = ∑ k : Fin n, ∑ m ∈ (Finset.range (d + 1)).erase 0,
        Polynomial.C ((MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j)) ^ m) * Polynomial.X ^ m := by
      dsimp only [ψT]
      trans ∑ m ∈ (Finset.range (d + 1)).erase 0, ∑ k : Fin n,
          Polynomial.C ((MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j)) ^ m) * Polynomial.X ^ m
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.rename_X, Finset.mul_sum,
          Finset.sum_mul, mul_pow]
        refine Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_comm
    rw [hψ_swap, Finset.mul_sum]
    have hΨ_exp : ΨpolyT j = ∑ k : Fin n,
        (Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j))) *
          ∏ r ∈ Finset.univ.erase k, (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl r) * MvPolynomial.X (Sum.inr j))) := by
      dsimp only [ΨpolyT, Ψpoly]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, hsubst_inl, hsubst_inr, map_prod]
      have h1 : Polynomial.C (MvPolynomial.X (Sum.inl k) : Rxy) *
            (Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr j) : Rxy)) =
          Polynomial.X * Polynomial.C ((MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j) : Rxy)) := by
        rw [Polynomial.C_mul]; ring
      rw [h1]
      congr 1
      exact Finset.prod_congr rfl fun r _ => hsubst_1sub r j
    rw [hΨ_exp]
    apply ModEq.sum
    intro k _
    have hQy_exp : QyT j = (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr j))) *
        ∏ r ∈ Finset.univ.erase k, (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl r) * MvPolynomial.X (Sum.inr j))) := by
      dsimp only [QyT, Qy]
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hsubst_1sub k j]
      congr 1
      exact Finset.prod_congr rfl fun r _ => hsubst_1sub r j
    rw [hQy_exp, mul_right_comm]
    exact (hgeom _).mul (ModEq.refl _)
  have hdet_mod : ∀ (M₁ M₂ : Matrix (Fin n) (Fin n) (Polynomial Rxy)),
      (∀ i j, ModEq d (M₁ i j) (M₂ i j)) → ModEq d M₁.det M₂.det := by
    intro M₁ M₂ hM
    simp only [Matrix.det_apply]
    apply ModEq.sum
    intro τ _
    simp only [Units.smul_def, zsmul_eq_mul]
    exact (ModEq.refl _).mul (ModEq.prod Finset.univ fun i _ => hM (τ i) i)
  let QallT : Polynomial Rxy := ∏ i : Fin n, QxT i
  have hQallT_y : QallT = ∏ j : Fin n, QyT j := by
    dsimp only [QallT, QxT, QyT]
    rw [← map_prod, ← map_prod]
    exact congr_arg substT hQall_y
  have hdetL_mod : ModEq d
      (QallT * (Matrix.of fun i r : Fin n =>
        Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)).det)
      ((Matrix.of fun i r : Fin n =>
        Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QxT i + ΦpolyT i)).det) := by
    rw [show QallT = ∏ i : Fin n, QxT i from rfl, ← Matrix.det_mul_column]
    apply hdet_mod
    intro i r
    simp only [Matrix.of_apply]
    have h1 : QxT i * (Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)) =
        Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QxT i + QxT i * φT i) := by ring
    rw [h1]
    exact (ModEq.refl _).mul ((ModEq.refl _).add (hΦ_mod i))
  have hdetR_mod : ModEq d
      (QallT * (Matrix.of fun j r : Fin n =>
        Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)).det)
      ((Matrix.of fun j r : Fin n =>
        Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QyT j + ΨpolyT j)).det) := by
    rw [hQallT_y, ← Matrix.det_mul_column]
    apply hdet_mod
    intro j r
    simp only [Matrix.of_apply]
    have h1 : QyT j * (Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)) =
        Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
          (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) * QyT j + QyT j * ψT j) := by ring
    rw [h1]
    exact (ModEq.refl _).mul ((ModEq.refl _).add (hΨ_mod j))
  have hQallT_cancel : ∀ p q : Polynomial Rxy, ModEq d (QallT * p) (QallT * q) → ModEq d p q := by
    intro p q hEq
    have hQexp : QallT = ∏ s : Fin n × Fin n,
        (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl s.1) * MvPolynomial.X (Sum.inr s.2))) := by
      dsimp only [QallT, QxT, Qx]
      trans ∏ i : Fin n, ∏ k : Fin n,
          (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k)))
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ => hsubst_1sub i k
      · rw [← Finset.prod_product']; rfl
    rw [hQexp] at hEq
    have hgen : ∀ (S : Finset (Fin n × Fin n)) (p q : Polynomial Rxy),
        ModEq d ((∏ s ∈ S, (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl s.1) * MvPolynomial.X (Sum.inr s.2)))) * p)
                ((∏ s ∈ S, (1 - Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inl s.1) * MvPolynomial.X (Sum.inr s.2)))) * q) →
        ModEq d p q := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro p q h; simpa using h
      | insert a S ha ih =>
        intro p q h
        rw [Finset.prod_insert ha, mul_assoc, mul_assoc] at h
        exact ih p q (ModEq.cancel_one_sub_X_mul _ h)
    exact hgen Finset.univ p q hEq
  apply hQallT_cancel
  have h1 : QallT * (Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        (Matrix.of fun i r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)).det) =
      Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        (QallT * (Matrix.of fun i r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)).det) := by ring
  have h2 : QallT * (Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) *
        (Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)).det) =
      Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) *
        (QallT * (Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)).det) := by ring
  rw [h1, h2]
  have hL := (ModEq.refl (Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)))).mul hdetL_mod
  have hR := (ModEq.refl (Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)))).mul hdetR_mod
  exact hL.trans (by rw [hcancel_X]; exact hR.symm)

/-- The main Section 2 theorem: `Δ(y) * sekiguchiNumX n u (cauchySlice n d) = Δ(x) * sekiguchiNumY n u (cauchySlice n d)`. -/
theorem sekiguchiNum_cauchy_symm (n d : ℕ) (u : Coefficient) :
    MvPolynomial.rename Sum.inr (vandermondePoly n) * sekiguchiNumX n u (cauchySlice n d) =
    MvPolynomial.rename Sum.inl (vandermondePoly n) * sekiguchiNumY n u (cauchySlice n d) := by
  let Rxy := MvPolynomial (Fin n ⊕ Fin n) Coefficient
  let φT : Fin n → Polynomial Rxy := fun i =>
    ∑ k ∈ (Finset.range (d + 1)).erase 0,
      Polynomial.C (MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k)) *
        Polynomial.X ^ k
  let ψT : Fin n → Polynomial Rxy := fun j =>
    ∑ k ∈ (Finset.range (d + 1)).erase 0,
      Polynomial.C (MvPolynomial.X (Sum.inr j) ^ k * MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k)) *
        Polynomial.X ^ k
  have htrunc_sym : ModEq d
      (Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        (Matrix.of fun i r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)).det)
      (Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) *
        (Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)).det) :=
    sekiguchi_trunc_sym n d u
  -- Step 5: Multiply `htrunc_sym` by `cauchyKernelT n d`, rewrite via `applyAlphaEulerT_modEq`, and read `.coeff d`!
  have hmul_ker := htrunc_sym.mul (ModEq.refl (cauchyKernelT n d))
  -- Identify `(det_x) * cauchyKernelT` mod `X^{d+1}` with `sekiguchiNumX` lifted to `Polynomial Rxy`!
  have hsekX_T : ModEq d
      (∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          (Polynomial.C (∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ (τ i).val) *
            applyAlphaEulerT Sum.inl (fun i => u + ((τ i).val : Coefficient)) (List.finRange n) (cauchyKernelT n d)))
      ((Matrix.of fun i r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl i) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT i)).det * cauchyKernelT n d) := by
    conv_rhs => rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))), Finset.sum_mul]
    apply ModEq.sum
    intro τ _
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul, mul_assoc]
    apply (ModEq.refl _).mul
    have hreidx : (∏ i : Fin n, (Matrix.of fun a r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl a) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT a)) (τ⁻¹ i) i) =
        Polynomial.C (∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ (τ i).val) *
          ((List.finRange n).map fun i => Polynomial.C (MvPolynomial.C (u + ((τ i).val : Coefficient))) + φT i).prod := by
      rw [← Equiv.prod_comp τ (fun i => (Matrix.of fun a r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inl a) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT a)) (τ⁻¹ i) i)]
      have hsimp : (∏ i : Fin n,
          (Matrix.of fun a r : Fin n =>
            Polynomial.C (MvPolynomial.X (Sum.inl a) ^ r.val) *
              (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + φT a)) (τ⁻¹ (τ i)) (τ i)) =
          ∏ i : Fin n,
            Polynomial.C (MvPolynomial.X (Sum.inl i) ^ (τ i).val) *
              (Polynomial.C (MvPolynomial.C (u + ((τ i).val : Coefficient))) + φT i) := by
        refine Finset.prod_congr rfl fun i _ => by simp [Matrix.of_apply]
      rw [hsimp, Finset.prod_mul_distrib, map_prod]
      congr 1
    rw [hreidx, mul_assoc]
    apply (ModEq.refl _).mul
    apply applyAlphaEulerT_modEq Sum.inl _ (List.finRange n) (cauchyKernelT n d) φT
    · intro i _; exact eulerPolyT_cauchyKernelT_inl n d i
    · intro i _ j _ hij
      dsimp only [φT]
      rw [eulerPolyT_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [eulerPolyT_mul, eulerPolyT_X_pow, mul_zero, add_zero, eulerPolyT_C, eulerPoly_mul,
          eulerPoly_rename_inl_of_inr, mul_zero, add_zero]
      have hpow0 : eulerPoly (Sum.inl i) (MvPolynomial.X (Sum.inl j) ^ k : Rxy) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, eulerPoly_monomial,
            Finsupp.single_eq_of_ne (fun h => hij (Sum.inl.inj h))]
        simp
      rw [hpow0, zero_mul, map_zero, zero_mul]
    · exact List.nodup_finRange n
  have hsekY_T : ModEq d
      (∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          (Polynomial.C (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (τ j).val) *
            applyAlphaEulerT Sum.inr (fun j => u + ((τ j).val : Coefficient)) (List.finRange n) (cauchyKernelT n d)))
      ((Matrix.of fun j r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr j) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT j)).det * cauchyKernelT n d) := by
    conv_rhs => rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))), Finset.sum_mul]
    apply ModEq.sum
    intro τ _
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul, mul_assoc]
    apply (ModEq.refl _).mul
    have hreidx : (∏ j : Fin n, (Matrix.of fun a r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr a) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT a)) (τ⁻¹ j) j) =
        Polynomial.C (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (τ j).val) *
          ((List.finRange n).map fun j => Polynomial.C (MvPolynomial.C (u + ((τ j).val : Coefficient))) + ψT j).prod := by
      rw [← Equiv.prod_comp τ (fun j => (Matrix.of fun a r : Fin n =>
          Polynomial.C (MvPolynomial.X (Sum.inr a) ^ r.val) *
            (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT a)) (τ⁻¹ j) j)]
      have hsimp : (∏ j : Fin n,
          (Matrix.of fun a r : Fin n =>
            Polynomial.C (MvPolynomial.X (Sum.inr a) ^ r.val) *
              (Polynomial.C (MvPolynomial.C (u + (r.val : Coefficient))) + ψT a)) (τ⁻¹ (τ j)) (τ j)) =
          ∏ j : Fin n,
            Polynomial.C (MvPolynomial.X (Sum.inr j) ^ (τ j).val) *
              (Polynomial.C (MvPolynomial.C (u + ((τ j).val : Coefficient))) + ψT j) := by
        refine Finset.prod_congr rfl fun j _ => by simp [Matrix.of_apply]
      rw [hsimp, Finset.prod_mul_distrib, map_prod]
      congr 1
    rw [hreidx, mul_assoc]
    apply (ModEq.refl _).mul
    apply applyAlphaEulerT_modEq Sum.inr _ (List.finRange n) (cauchyKernelT n d) ψT
    · intro j _; exact eulerPolyT_cauchyKernelT_inr n d j
    · intro j _ i _ hji
      dsimp only [ψT]
      rw [eulerPolyT_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [eulerPolyT_mul, eulerPolyT_X_pow, mul_zero, add_zero, eulerPolyT_C, eulerPoly_mul,
          eulerPoly_rename_inr_of_inl, mul_zero, add_zero]
      have hpow0 : eulerPoly (Sum.inr j) (MvPolynomial.X (Sum.inr i) ^ k : Rxy) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, eulerPoly_monomial,
            Finsupp.single_eq_of_ne (fun h => hji (Sum.inr.inj h))]
        simp
      rw [hpow0, zero_mul, map_zero, zero_mul]
    · exact List.nodup_finRange n
  have hfinal_mod : ModEq d
      (Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        ∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign τ : ℤ) •
            (Polynomial.C (∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ (τ i).val) *
              applyAlphaEulerT Sum.inl (fun i => u + ((τ i).val : Coefficient)) (List.finRange n) (cauchyKernelT n d)))
      (Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)) *
        ∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign τ : ℤ) •
            (Polynomial.C (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (τ j).val) *
              applyAlphaEulerT Sum.inr (fun j => u + ((τ j).val : Coefficient)) (List.finRange n) (cauchyKernelT n d))) := by
    have hL := (ModEq.refl (Polynomial.C (MvPolynomial.rename Sum.inr (vandermondePoly n)))).mul hsekX_T
    have hR := (ModEq.refl (Polynomial.C (MvPolynomial.rename Sum.inl (vandermondePoly n)))).mul hsekY_T
    rw [mul_assoc, mul_assoc] at hmul_ker
    exact hL.trans (hmul_ker.trans hR.symm)
  -- Read off coefficient of `X ^ d`!
  have hcoeff := hfinal_mod d le_rfl
  simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    coeff_applyAlphaEulerT, coeff_cauchyKernelT] at hcoeff
  rw [sekiguchiNumX_eq_sum_applyAlphaEuler, sekiguchiNumY_eq_sum_applyAlphaEuler]
  exact hcoeff

/-! ### 2.5 Self-adjointness corollary for operators satisfying `Δ * Op f = sekiguchiNum n u f` -/

lemma vandermondePoly_ne_zero (n : ℕ) : vandermondePoly n ≠ 0 := by
  unfold vandermondePoly
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hc := congr_arg (MvPolynomial.coeff (Finsupp.single i 1)) hij
  rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl] at hc
  by_contra hne
  have hne' : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
    intro h
    have := congr_arg (fun f : Fin n →₀ ℕ => f j) h
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this
    exact one_ne_zero this
  rw [if_neg hne'] at hc
  exact one_ne_zero hc

lemma eulerPoly_rename_inl (n : ℕ) (i : Fin n) (p : SymmetricPolynomial n) :
    eulerPoly (@Sum.inl (Fin n) (Fin n) i) (MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) p) =
      MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (eulerPoly i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, eulerPoly_add, eulerPoly_add, map_add, hp, hq]
  | monomial e c =>
    rw [MvPolynomial.rename_monomial, eulerPoly_monomial, eulerPoly_monomial, smul_monomial,
        smul_monomial, MvPolynomial.rename_monomial, Finsupp.mapDomain_apply Sum.inl_injective]

lemma eulerPoly_rename_inr (n : ℕ) (j : Fin n) (p : SymmetricPolynomial n) :
    eulerPoly (@Sum.inr (Fin n) (Fin n) j) (MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) p) =
      MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (eulerPoly j p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, eulerPoly_add, eulerPoly_add, map_add, hp, hq]
  | monomial e c =>
    rw [MvPolynomial.rename_monomial, eulerPoly_monomial, eulerPoly_monomial, smul_monomial,
        smul_monomial, MvPolynomial.rename_monomial, Finsupp.mapDomain_apply Sum.inr_injective]

lemma sekiguchiNum_eq_sum_applyAlphaEuler (n : ℕ) (u : Coefficient) (f : SymmetricPolynomial n) :
    sekiguchiNum n u f =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          ((∏ i : Fin n, MvPolynomial.X i ^ (τ i).val) *
            applyAlphaEuler id (fun i => u + ((τ i).val : Coefficient)) (List.finRange n) f) := by
  have hmon : ∀ (e : Fin n →₀ ℕ) (c : Coefficient),
      MvPolynomial.C c * MvPolynomial.monomial e 1 *
        Matrix.det (Matrix.of fun i r : Fin n =>
          MvPolynomial.X i ^ r.val *
            MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e i : Coefficient))) =
      ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) •
          ((∏ i : Fin n, MvPolynomial.X i ^ (τ i).val) *
            applyAlphaEuler id (fun i => u + ((τ i).val : Coefficient)) (List.finRange n)
              (MvPolynomial.monomial e c)) := by
    intro e c
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, mul_smul_comm]
    congr 1
    rw [applyAlphaEuler_monomial]
    have hreidx : (∏ i : Fin n, (Matrix.of fun a r : Fin n =>
        (MvPolynomial.X a : SymmetricPolynomial n) ^ r.val *
          MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e a : Coefficient))) (τ⁻¹ i) i) =
        ∏ i : Fin n, ((MvPolynomial.X i : SymmetricPolynomial n) ^ (τ i).val *
          MvPolynomial.C (u + ((τ i).val : Coefficient) + RatFunc.X * (e i : Coefficient))) := by
      rw [← Equiv.prod_comp τ (fun i =>
        (Matrix.of fun a r : Fin n =>
          (MvPolynomial.X a : SymmetricPolynomial n) ^ r.val *
            MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e a : Coefficient))) (τ⁻¹ i) i)]
      refine Finset.prod_congr rfl fun i _ => by simp [Matrix.of_apply]
    rw [hreidx, Finset.prod_mul_distrib, ← map_prod]
    have hprod_eq : (∏ i : Fin n, (u + ((τ i).val : Coefficient) + RatFunc.X * (e i : Coefficient))) =
        ((List.finRange n).map fun i => u + ((τ i).val : Coefficient) + RatFunc.X * (e i : Coefficient)).prod := by
      have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
      change (Finset.univ.val.map _).prod = _
      rw [hfin]; rfl
    rw [hprod_eq, MvPolynomial.C_mul_monomial, mul_one]
    dsimp only [id]
    ring
  unfold sekiguchiNum
  have hF : f = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) := f.as_sum
  conv_rhs => rw [hF]
  have hlin : ∀ (l : List (Fin n)) (c : Fin n → Coefficient) (S : Finset (Fin n →₀ ℕ))
      (g : (Fin n →₀ ℕ) → SymmetricPolynomial n),
      applyAlphaEuler id c l (∑ e ∈ S, g e) = ∑ e ∈ S, applyAlphaEuler id c l (g e) := by
    intro l c S g
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      induction l with
      | nil => rfl
      | cons i l ih => simp [applyAlphaEuler, ih, eulerPoly]
    | insert a S ha ih => simp [Finset.sum_insert ha, applyAlphaEuler_add, ih]
  simp_rw [hlin, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => hmon e (f.coeff e)

lemma applyAlphaEuler_C_mul {σ : Type*} (f : Fin n → σ) (c : Fin n → Coefficient)
    (l : List (Fin n)) (a : Coefficient) (F : MvPolynomial σ Coefficient) :
    applyAlphaEuler f c l (MvPolynomial.C a * F) = MvPolynomial.C a * applyAlphaEuler f c l F := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [applyAlphaEuler, ih, eulerPoly_mul, eulerPoly_C, zero_mul, zero_add]
    ring

lemma sekiguchiNumX_add (n : ℕ) (u : Coefficient) (F G : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumX n u (F + G) = sekiguchiNumX n u F + sekiguchiNumX n u G := by
  simp only [sekiguchiNumX_eq_sum_applyAlphaEuler, applyAlphaEuler_add, mul_add, smul_add,
    Finset.sum_add_distrib]

lemma sekiguchiNumY_add (n : ℕ) (u : Coefficient) (F G : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumY n u (F + G) = sekiguchiNumY n u F + sekiguchiNumY n u G := by
  simp only [sekiguchiNumY_eq_sum_applyAlphaEuler, applyAlphaEuler_add, mul_add, smul_add,
    Finset.sum_add_distrib]

lemma sekiguchiNumX_C_mul (n : ℕ) (u : Coefficient) (a : Coefficient)
    (F : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumX n u (MvPolynomial.C a * F) = MvPolynomial.C a * sekiguchiNumX n u F := by
  simp only [sekiguchiNumX_eq_sum_applyAlphaEuler, applyAlphaEuler_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [zsmul_eq_mul]; ring

lemma sekiguchiNumY_C_mul (n : ℕ) (u : Coefficient) (a : Coefficient)
    (F : MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumY n u (MvPolynomial.C a * F) = MvPolynomial.C a * sekiguchiNumY n u F := by
  simp only [sekiguchiNumY_eq_sum_applyAlphaEuler, applyAlphaEuler_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [zsmul_eq_mul]; ring

lemma sekiguchiNumX_sum {ι : Type*} (n : ℕ) (u : Coefficient) (S : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumX n u (∑ i ∈ S, f i) = ∑ i ∈ S, sekiguchiNumX n u (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [sekiguchiNumX]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sekiguchiNumX_add, ih]

lemma sekiguchiNumY_sum {ι : Type*} (n : ℕ) (u : Coefficient) (S : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) Coefficient) :
    sekiguchiNumY n u (∑ i ∈ S, f i) = ∑ i ∈ S, sekiguchiNumY n u (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [sekiguchiNumY]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sekiguchiNumY_add, ih]

lemma sekiguchiNumX_rename_mul (n : ℕ) (u : Coefficient) (f g : SymmetricPolynomial n) :
    sekiguchiNumX n u (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      MvPolynomial.rename Sum.inl (sekiguchiNum n u f) * MvPolynomial.rename Sum.inr g := by
  have happ : ∀ (c : Fin n → Coefficient) (l : List (Fin n)),
      applyAlphaEuler Sum.inl c l (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
        MvPolynomial.rename Sum.inl (applyAlphaEuler id c l f) * MvPolynomial.rename Sum.inr g := by
    intro c l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [applyAlphaEuler, ih, eulerPoly_mul, eulerPoly_rename_inl_of_inr, mul_zero,
        add_zero, eulerPoly_rename_inl, map_add, map_mul, MvPolynomial.rename_C, id_eq]
      ring
  rw [sekiguchiNumX_eq_sum_applyAlphaEuler, sekiguchiNum_eq_sum_applyAlphaEuler, map_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [happ, map_zsmul, smul_mul_assoc, map_mul, map_prod]
  simp only [map_pow, MvPolynomial.rename_X, mul_assoc]

lemma sekiguchiNumY_rename_mul (n : ℕ) (u : Coefficient) (f g : SymmetricPolynomial n) :
    sekiguchiNumY n u (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr (sekiguchiNum n u g) := by
  have happ : ∀ (c : Fin n → Coefficient) (l : List (Fin n)),
      applyAlphaEuler Sum.inr c l (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
        MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr (applyAlphaEuler id c l g) := by
    intro c l
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [applyAlphaEuler, ih, eulerPoly_mul, eulerPoly_rename_inr_of_inl, zero_mul,
        zero_add, eulerPoly_rename_inr, map_add, map_mul, MvPolynomial.rename_C, id_eq]
      ring
  rw [sekiguchiNumY_eq_sum_applyAlphaEuler, sekiguchiNum_eq_sum_applyAlphaEuler, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [happ, map_zsmul, mul_smul_comm, map_mul, map_prod]
  simp only [map_pow, MvPolynomial.rename_X]
  congr 1; ring

lemma coeff_mapDomain_inl_add_inr (n : ℕ) (p q : SymmetricPolynomial n) (e₁ e₂ : Fin n →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q).coeff
      (Finsupp.mapDomain Sum.inl e₁ + Finsupp.mapDomain Sum.inr e₂) =
      p.coeff e₁ * q.coeff e₂ := by
  rw [MvPolynomial.coeff_mul]
  let a₀ := Finsupp.mapDomain (@Sum.inl (Fin n) (Fin n)) e₁
  let b₀ := Finsupp.mapDomain (@Sum.inr (Fin n) (Fin n)) e₂
  have hmem : (a₀, b₀) ∈ Finset.HasAntidiagonal.antidiagonal (a₀ + b₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single (a₀, b₀)]
  · have hc1 : (MvPolynomial.rename Sum.inl p).coeff a₀ = p.coeff e₁ := by
      rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    have hc2 : (MvPolynomial.rename Sum.inr q).coeff b₀ = q.coeff e₂ := by
      rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
    rw [hc1, hc2]
  · intro x hx hne
    have hsum : x.1 + x.2 = a₀ + b₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : ∀ j : Fin n, x.1 (Sum.inr j) = 0
    · by_cases h2 : ∀ i : Fin n, x.2 (Sum.inl i) = 0
      · exfalso; apply hne
        have hx1 : x.1 = a₀ := by
          ext s
          cases s with
          | inl i =>
            have hi := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inl i)) hsum
            have hb0 : b₀ (Sum.inl i) = 0 :=
              Finsupp.mapDomain_of_notMem_range e₂ (Sum.inl i) (by simp)
            simp only [Finsupp.add_apply, h2 i, add_zero, hb0] at hi
            exact hi
          | inr j =>
            rw [h1 j]
            exact (Finsupp.mapDomain_of_notMem_range e₁ (Sum.inr j) (by simp)).symm
        have hx2 : x.2 = b₀ := by
          have := hsum; rw [hx1] at this; exact add_left_cancel this
        exact Prod.ext hx1 hx2
      · push Not at h2
        obtain ⟨i, hi⟩ := h2
        have hc0 : (MvPolynomial.rename Sum.inr q).coeff x.2 = 0 := by
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro d hd
          have := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inl i)) hd
          rw [Finsupp.mapDomain_of_notMem_range d (Sum.inl i) (by simp)] at this
          exact absurd this.symm hi
        rw [hc0, mul_zero]
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      have hc0 : (MvPolynomial.rename Sum.inl p).coeff x.1 = 0 := by
        rw [MvPolynomial.coeff_rename_eq_zero]
        intro d hd
        have := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inr j)) hd
        rw [Finsupp.mapDomain_of_notMem_range d (Sum.inr j) (by simp)] at this
        exact absurd this.symm hj
      rw [hc0, zero_mul]
  · intro hn; exact absurd hmem hn

/-- Uniqueness of coefficients in `∑ μ, ∑ ν, C (c μ ν) * p_μ(x) * p_ν(y)` for `d ≤ n`. -/
lemma sum_powerSymmetric_xy_inj {n d : ℕ} (hd : d ≤ n)
    (c₁ c₂ : YoungDiagram → YoungDiagram → Coefficient)
    (heq : ∑ μ ∈ shapesOfCard d, ∑ ν ∈ shapesOfCard d,
        MvPolynomial.C (c₁ μ ν) * MvPolynomial.rename Sum.inl (powerSymmetric n μ) *
          MvPolynomial.rename Sum.inr (powerSymmetric n ν) =
      ∑ μ ∈ shapesOfCard d, ∑ ν ∈ shapesOfCard d,
        MvPolynomial.C (c₂ μ ν) * MvPolynomial.rename Sum.inl (powerSymmetric n μ) *
          MvPolynomial.rename Sum.inr (powerSymmetric n ν)) :
    ∀ μ ∈ shapesOfCard d, ∀ ν ∈ shapesOfCard d, c₁ μ ν = c₂ μ ν := by
  have h1 : ∀ e₂ : Fin n →₀ ℕ, ∀ μ ∈ shapesOfCard d,
      (∑ ν ∈ shapesOfCard d, c₁ μ ν * (powerSymmetric n ν).coeff e₂) =
      (∑ ν ∈ shapesOfCard d, c₂ μ ν * (powerSymmetric n ν).coeff e₂) := by
    intro e₂
    let a₁ : ShapeCoefficients := Finsupp.onFinset (shapesOfCard d)
      (fun μ => if μ.card = d then ∑ ν ∈ shapesOfCard d, c₁ μ ν * (powerSymmetric n ν).coeff e₂ else 0)
      (by intro μ h; rw [mem_shapesOfCard]; by_contra hne; exact h (if_neg hne))
    let a₂ : ShapeCoefficients := Finsupp.onFinset (shapesOfCard d)
      (fun μ => if μ.card = d then ∑ ν ∈ shapesOfCard d, c₂ μ ν * (powerSymmetric n ν).coeff e₂ else 0)
      (by intro μ h; rw [mem_shapesOfCard]; by_contra hne; exact h (if_neg hne))
    have ha₁ : IsHomogeneousOf a₁ d := fun μ h => by
      by_contra hne; exact (Finsupp.mem_support_iff.mp h) (by simp [a₁, hne])
    have ha₂ : IsHomogeneousOf a₂ d := fun μ h => by
      by_contra hne; exact (Finsupp.mem_support_iff.mp h) (by simp [a₂, hne])
    have hpoly : a₁.sum (fun μ a => MvPolynomial.C a * powerSymmetric n μ) =
        a₂.sum (fun μ a => MvPolynomial.C a * powerSymmetric n μ) := by
      ext e₁
      have hce := congr_arg (MvPolynomial.coeff (Finsupp.mapDomain Sum.inl e₁ + Finsupp.mapDomain Sum.inr e₂)) heq
      simp only [MvPolynomial.coeff_sum, mul_assoc, MvPolynomial.coeff_C_mul,
        coeff_mapDomain_inl_add_inr] at hce
      rw [Finsupp.sum_of_support_subset a₁ (fun μ h => mem_shapesOfCard.mpr (ha₁ μ h)) _ (by simp),
          Finsupp.sum_of_support_subset a₂ (fun μ h => mem_shapesOfCard.mpr (ha₂ μ h)) _ (by simp)]
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      have hrew : ∀ (c : YoungDiagram → YoungDiagram → Coefficient),
          (∑ μ ∈ shapesOfCard d,
            (if μ.card = d then ∑ ν ∈ shapesOfCard d, c μ ν * (powerSymmetric n ν).coeff e₂ else 0) *
              (powerSymmetric n μ).coeff e₁) =
          ∑ μ ∈ shapesOfCard d, ∑ ν ∈ shapesOfCard d,
            c μ ν * ((powerSymmetric n μ).coeff e₁ * (powerSymmetric n ν).coeff e₂) := fun c => by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [if_pos (mem_shapesOfCard.mp hμ), Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => by ring
      simpa only [a₁, a₂, Finsupp.onFinset_apply, hrew] using hce
    have haeq := sum_powerSymmetric_inj hd ha₁ ha₂ hpoly
    intro μ hμ
    have := congr_arg (fun f : ShapeCoefficients => f μ) haeq
    simpa [a₁, a₂, mem_shapesOfCard.mp hμ] using this
  intro μ hμ
  let b₁ : ShapeCoefficients := Finsupp.onFinset (shapesOfCard d)
    (fun ν => if ν.card = d then c₁ μ ν else 0)
    (by intro ν h; rw [mem_shapesOfCard]; by_contra hne; exact h (if_neg hne))
  let b₂ : ShapeCoefficients := Finsupp.onFinset (shapesOfCard d)
    (fun ν => if ν.card = d then c₂ μ ν else 0)
    (by intro ν h; rw [mem_shapesOfCard]; by_contra hne; exact h (if_neg hne))
  have hb₁ : IsHomogeneousOf b₁ d := fun ν h => by
    by_contra hne; exact (Finsupp.mem_support_iff.mp h) (by simp [b₁, hne])
  have hb₂ : IsHomogeneousOf b₂ d := fun ν h => by
    by_contra hne; exact (Finsupp.mem_support_iff.mp h) (by simp [b₂, hne])
  have hpoly : b₁.sum (fun ν a => MvPolynomial.C a * powerSymmetric n ν) =
      b₂.sum (fun ν a => MvPolynomial.C a * powerSymmetric n ν) := by
    ext e₂
    rw [Finsupp.sum_of_support_subset b₁ (fun ν h => mem_shapesOfCard.mpr (hb₁ ν h)) _ (by simp),
        Finsupp.sum_of_support_subset b₂ (fun ν h => mem_shapesOfCard.mpr (hb₂ ν h)) _ (by simp)]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    have hrew : ∀ (c : YoungDiagram → YoungDiagram → Coefficient),
        (∑ ν ∈ shapesOfCard d, (if ν.card = d then c μ ν else 0) * (powerSymmetric n ν).coeff e₂) =
        ∑ ν ∈ shapesOfCard d, c μ ν * (powerSymmetric n ν).coeff e₂ := fun c =>
      Finset.sum_congr rfl fun ν hν => by rw [if_pos (mem_shapesOfCard.mp hν)]
    simpa only [b₁, b₂, Finsupp.onFinset_apply, hrew] using h1 e₂ μ hμ
  have hbeq := sum_powerSymmetric_inj hd hb₁ hb₂ hpoly
  intro ν hν
  have := congr_arg (fun f : ShapeCoefficients => f ν) hbeq
  simpa [b₁, b₂, mem_shapesOfCard.mp hν] using this

lemma pCoords_powerSymmetric {n d : ℕ} (hd : d ≤ n) {μ : YoungDiagram} (hμ : μ.card = d) :
    pCoords n d (powerSymmetric n μ) = Finsupp.single μ 1 := by
  symm
  apply pCoords_unique hd
  · intro ν hν
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hν
    exact hν ▸ hμ
  · rw [Finsupp.sum_single_index (by simp), map_one, one_mul]

/-- Helper for `sekiguchi_selfAdjoint_of_mul_vandermonde`: self-adjointness on `powerSymmetric` basis. -/
private lemma sekiguchi_selfAdjoint_basis {n d : ℕ} (hd : d ≤ n) (u : Coefficient)
    (Op : SymmetricPolynomial n → SymmetricPolynomial n)
    (hpres : ∀ f, f.IsSymmetric → f.IsHomogeneous d → (Op f).IsSymmetric ∧ (Op f).IsHomogeneous d)
    (hsek : ∀ f, f.IsSymmetric → f.IsHomogeneous d →
      vandermondePoly n * Op f = sekiguchiNum n u f)
    {μ ν : YoungDiagram} (hμ : μ ∈ shapesOfCard d) (hν : ν ∈ shapesOfCard d) :
    powerPairing (pCoords n d (Op (powerSymmetric n μ))) (pCoords n d (powerSymmetric n ν)) =
      powerPairing (pCoords n d (powerSymmetric n μ)) (pCoords n d (Op (powerSymmetric n ν))) := by
  let w : YoungDiagram → Coefficient := fun μ =>
    ((centralizerSize μ : Coefficient) * (RatFunc.X : Coefficient) ^ μ.rowLens.length)⁻¹
  have hsym_cauchy := sekiguchiNum_cauchy_symm n d u
  have hLHS : MvPolynomial.rename Sum.inr (vandermondePoly n) * sekiguchiNumX n u (cauchySlice n d) =
      (MvPolynomial.rename Sum.inl (vandermondePoly n) * MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        ∑ ρ ∈ shapesOfCard d, ∑ μ ∈ shapesOfCard d,
          MvPolynomial.C (w μ * pCoords n d (Op (powerSymmetric n μ)) ρ) *
            MvPolynomial.rename Sum.inl (powerSymmetric n ρ) *
            MvPolynomial.rename Sum.inr (powerSymmetric n μ) := by
    unfold cauchySlice
    rw [sekiguchiNumX_sum, Finset.mul_sum]
    trans ∑ μ ∈ shapesOfCard d,
        (MvPolynomial.rename Sum.inl (vandermondePoly n) * MvPolynomial.rename Sum.inr (vandermondePoly n)) *
          ∑ ρ ∈ shapesOfCard d,
            MvPolynomial.C (w μ * pCoords n d (Op (powerSymmetric n μ)) ρ) *
              MvPolynomial.rename Sum.inl (powerSymmetric n ρ) *
              MvPolynomial.rename Sum.inr (powerSymmetric n μ)
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμd : μ.card = d := mem_shapesOfCard.mp hμ
      have hpsym : (powerSymmetric n μ).IsSymmetric := powerSymmetricR_isSymmetric Coefficient n μ
      have hphom : (powerSymmetric n μ).IsHomogeneous d := hμd ▸ powerSymmetricR_isHomogeneous Coefficient n μ
      rw [mul_assoc, sekiguchiNumX_C_mul, sekiguchiNumX_rename_mul, ← hsek _ hpsym hphom, map_mul]
      have hOp_eq := eq_sum_powerSymmetric_pCoords hd (hpres _ hpsym hphom).1 (hpres _ hpsym hphom).2
      rw [Finsupp.sum_of_support_subset _ (fun ρ hρ => mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d _ ρ hρ)) _ (by simp)] at hOp_eq
      conv_lhs => rw [hOp_eq]
      simp only [map_sum, map_mul, MvPolynomial.rename_C, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      generalize MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (vandermondePoly n) = Vx
      generalize MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (vandermondePoly n) = Vy
      generalize MvPolynomial.C (w μ) = Cw
      generalize MvPolynomial.C (pCoords n d (Op (powerSymmetric n μ)) ρ) = Cp
      generalize MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (powerSymmetric n ρ) = Px
      generalize MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (powerSymmetric n μ) = Py
      change Vy * (Cw * (Vx * (Cp * Px) * Py)) = Vx * Vy * (Cw * Cp * Px * Py)
      ring
    · rw [← Finset.mul_sum, Finset.sum_comm]
  have hRHS : MvPolynomial.rename Sum.inl (vandermondePoly n) * sekiguchiNumY n u (cauchySlice n d) =
      (MvPolynomial.rename Sum.inl (vandermondePoly n) * MvPolynomial.rename Sum.inr (vandermondePoly n)) *
        ∑ ρ ∈ shapesOfCard d, ∑ μ ∈ shapesOfCard d,
          MvPolynomial.C (w ρ * pCoords n d (Op (powerSymmetric n ρ)) μ) *
            MvPolynomial.rename Sum.inl (powerSymmetric n ρ) *
            MvPolynomial.rename Sum.inr (powerSymmetric n μ) := by
    unfold cauchySlice
    rw [sekiguchiNumY_sum, Finset.mul_sum]
    trans ∑ ρ ∈ shapesOfCard d,
        (MvPolynomial.rename Sum.inl (vandermondePoly n) * MvPolynomial.rename Sum.inr (vandermondePoly n)) *
          ∑ μ ∈ shapesOfCard d,
            MvPolynomial.C (w ρ * pCoords n d (Op (powerSymmetric n ρ)) μ) *
              MvPolynomial.rename Sum.inl (powerSymmetric n ρ) *
              MvPolynomial.rename Sum.inr (powerSymmetric n μ)
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρd : ρ.card = d := mem_shapesOfCard.mp hρ
      have hpsym : (powerSymmetric n ρ).IsSymmetric := powerSymmetricR_isSymmetric Coefficient n ρ
      have hphom : (powerSymmetric n ρ).IsHomogeneous d := hρd ▸ powerSymmetricR_isHomogeneous Coefficient n ρ
      rw [mul_assoc, sekiguchiNumY_C_mul, sekiguchiNumY_rename_mul, ← hsek _ hpsym hphom, map_mul]
      have hOp_eq := eq_sum_powerSymmetric_pCoords hd (hpres _ hpsym hphom).1 (hpres _ hpsym hphom).2
      rw [Finsupp.sum_of_support_subset _ (fun μ hμ => mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d _ μ hμ)) _ (by simp)] at hOp_eq
      conv_lhs => rw [hOp_eq]
      simp only [map_sum, map_mul, MvPolynomial.rename_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      generalize MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (vandermondePoly n) = Vx
      generalize MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (vandermondePoly n) = Vy
      generalize MvPolynomial.C (w ρ) = Cw
      generalize MvPolynomial.C (pCoords n d (Op (powerSymmetric n ρ)) μ) = Cp
      generalize MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (powerSymmetric n ρ) = Px
      generalize MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (powerSymmetric n μ) = Py
      change Vx * (Cw * (Px * (Vy * (Cp * Py)))) = Vx * Vy * (Cw * Cp * Px * Py)
      ring
    · rw [← Finset.mul_sum]
  rw [hLHS, hRHS] at hsym_cauchy
  have hV_ne : MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (vandermondePoly n) *
      MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (vandermondePoly n) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h
      exact vandermondePoly_ne_zero n
        (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h))
    · intro h
      exact vandermondePoly_ne_zero n
        (MvPolynomial.rename_injective Sum.inr Sum.inr_injective (by simpa using h))
  have hsum_eq := mul_left_cancel₀ hV_ne hsym_cauchy
  have hcoeff_eq := sum_powerSymmetric_xy_inj hd _ _ hsum_eq
  have hμd : μ.card = d := mem_shapesOfCard.mp hμ
  have hνd : ν.card = d := mem_shapesOfCard.mp hν
  have hcm := hcoeff_eq ν hν μ hμ
  rw [pCoords_powerSymmetric hd hμd, pCoords_powerSymmetric hd hνd,
      powerPairing_comm _ (Finsupp.single ν 1), powerPairing_single_left,
      powerPairing_single_left, one_mul, one_mul]
  have hwμ : (centralizerSize μ : Coefficient) * (RatFunc.X : Coefficient) ^ μ.rowLens.length ≠ 0 :=
    mul_ne_zero (centralizerSize_ne_zero_coeff μ) (pow_ne_zero _ ratFunc_X_ne_zero)
  have hwν : (centralizerSize ν : Coefficient) * (RatFunc.X : Coefficient) ^ ν.rowLens.length ≠ 0 :=
    mul_ne_zero (centralizerSize_ne_zero_coeff ν) (pow_ne_zero _ ratFunc_X_ne_zero)
  dsimp only [w] at hcm
  let aμ : Coefficient := (centralizerSize μ : Coefficient) * (RatFunc.X : Coefficient) ^ μ.rowLens.length
  let aν : Coefficient := (centralizerSize ν : Coefficient) * (RatFunc.X : Coefficient) ^ ν.rowLens.length
  have hmul : aμ * aν * (aμ⁻¹ * pCoords n d (Op (powerSymmetric n μ)) ν) =
      aμ * aν * (aν⁻¹ * pCoords n d (Op (powerSymmetric n ν)) μ) := congr_arg (fun z => aμ * aν * z) hcm
  have hL : aμ * aν * (aμ⁻¹ * pCoords n d (Op (powerSymmetric n μ)) ν) =
      pCoords n d (Op (powerSymmetric n μ)) ν * aν := by
    calc aμ * aν * (aμ⁻¹ * pCoords n d (Op (powerSymmetric n μ)) ν)
        = (aμ * aμ⁻¹) * (pCoords n d (Op (powerSymmetric n μ)) ν * aν) := by ring
      _ = 1 * (pCoords n d (Op (powerSymmetric n μ)) ν * aν) := by rw [mul_inv_cancel₀ hwμ]
      _ = pCoords n d (Op (powerSymmetric n μ)) ν * aν := one_mul _
  have hR : aμ * aν * (aν⁻¹ * pCoords n d (Op (powerSymmetric n ν)) μ) =
      pCoords n d (Op (powerSymmetric n ν)) μ * aμ := by
    calc aμ * aν * (aν⁻¹ * pCoords n d (Op (powerSymmetric n ν)) μ)
        = (aν * aν⁻¹) * (pCoords n d (Op (powerSymmetric n ν)) μ * aμ) := by ring
      _ = 1 * (pCoords n d (Op (powerSymmetric n ν)) μ * aμ) := by rw [mul_inv_cancel₀ hwν]
      _ = pCoords n d (Op (powerSymmetric n ν)) μ * aμ := one_mul _
  rw [hL, hR] at hmul
  dsimp only [aμ, aν] at hmul
  linear_combination hmul

/-- Any linear operator `Op` preserving homogeneous degree-`d` symmetric polynomials (`d ≤ n`)
whose multiplication by `vandermondePoly n` equals `sekiguchiNum n u` is self-adjoint under `powerPairing`. -/
theorem sekiguchi_selfAdjoint_of_mul_vandermonde {n d : ℕ} (hd : d ≤ n) (u : Coefficient)
    (Op : SymmetricPolynomial n → SymmetricPolynomial n)
    (hadd : ∀ f g, Op (f + g) = Op f + Op g)
    (hC : ∀ (c : Coefficient) f, Op (MvPolynomial.C c * f) = MvPolynomial.C c * Op f)
    (hpres : ∀ f, f.IsSymmetric → f.IsHomogeneous d → (Op f).IsSymmetric ∧ (Op f).IsHomogeneous d)
    (hsek : ∀ f, f.IsSymmetric → f.IsHomogeneous d →
      vandermondePoly n * Op f = sekiguchiNum n u f)
    {f g : SymmetricPolynomial n}
    (hf_sym : f.IsSymmetric) (hf_hom : f.IsHomogeneous d)
    (hg_sym : g.IsSymmetric) (hg_hom : g.IsHomogeneous d) :
    powerPairing (pCoords n d (Op f)) (pCoords n d g) =
      powerPairing (pCoords n d f) (pCoords n d (Op g)) := by
  have hbasis : ∀ μ ∈ shapesOfCard d, ∀ ν ∈ shapesOfCard d,
      powerPairing (pCoords n d (Op (powerSymmetric n μ))) (pCoords n d (powerSymmetric n ν)) =
        powerPairing (pCoords n d (powerSymmetric n μ)) (pCoords n d (Op (powerSymmetric n ν))) :=
    fun _ hμ _ hν => sekiguchi_selfAdjoint_basis hd u Op hpres hsek hμ hν
  have hOp0 : Op 0 = 0 := by have := hC 0 0; simpa using this
  have hpC0 : pCoords n d 0 = 0 := by ext μ; simp [pCoords]
  have hpair0_l : ∀ b : ShapeCoefficients, powerPairing 0 b = 0 := fun b => by simp [powerPairing]
  have hpair0_r : ∀ a : ShapeCoefficients, powerPairing a 0 = 0 := fun a => by
    rw [powerPairing_comm, hpair0_l]
  have hlin_l : ∀ (S : Finset YoungDiagram) (c : YoungDiagram → Coefficient) (b : ShapeCoefficients),
      powerPairing (pCoords n d (Op (∑ μ ∈ S, MvPolynomial.C (c μ) * powerSymmetric n μ))) b =
        ∑ μ ∈ S, c μ * powerPairing (pCoords n d (Op (powerSymmetric n μ))) b := by
    intro S c b
    induction S using Finset.induction_on with
    | empty => simp [hOp0, hpC0, hpair0_l]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hC, pCoords_add, pCoords_C_mul,
          powerPairing_add_left, powerPairing_smul_left, ih]
  have hlin_r : ∀ (S : Finset YoungDiagram) (c : YoungDiagram → Coefficient) (a : ShapeCoefficients),
      powerPairing a (pCoords n d (∑ ν ∈ S, MvPolynomial.C (c ν) * powerSymmetric n ν)) =
        ∑ ν ∈ S, c ν * powerPairing a (pCoords n d (powerSymmetric n ν)) := by
    intro S c a
    induction S using Finset.induction_on with
    | empty => simp [hpC0, hpair0_r]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, pCoords_add, pCoords_C_mul,
          powerPairing_add_right, powerPairing_smul_right, ih]
  have hlin_l' : ∀ (S : Finset YoungDiagram) (c : YoungDiagram → Coefficient) (b : ShapeCoefficients),
      powerPairing (pCoords n d (∑ μ ∈ S, MvPolynomial.C (c μ) * powerSymmetric n μ)) b =
        ∑ μ ∈ S, c μ * powerPairing (pCoords n d (powerSymmetric n μ)) b := by
    intro S c b
    induction S using Finset.induction_on with
    | empty => simp [hpC0, hpair0_l]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, pCoords_add, pCoords_C_mul,
          powerPairing_add_left, powerPairing_smul_left, ih]
  have hlin_r' : ∀ (S : Finset YoungDiagram) (c : YoungDiagram → Coefficient) (a : ShapeCoefficients),
      powerPairing a (pCoords n d (Op (∑ ν ∈ S, MvPolynomial.C (c ν) * powerSymmetric n ν))) =
        ∑ ν ∈ S, c ν * powerPairing a (pCoords n d (Op (powerSymmetric n ν))) := by
    intro S c a
    induction S using Finset.induction_on with
    | empty => simp [hOp0, hpC0, hpair0_r]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, hC, pCoords_add, pCoords_C_mul,
          powerPairing_add_right, powerPairing_smul_right, ih]
  have hf_eq := eq_sum_powerSymmetric_pCoords hd hf_sym hf_hom
  have hg_eq := eq_sum_powerSymmetric_pCoords hd hg_sym hg_hom
  rw [Finsupp.sum_of_support_subset _ (fun μ h => mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d f μ h)) _ (by simp)] at hf_eq
  rw [Finsupp.sum_of_support_subset _ (fun ν h => mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d g ν h)) _ (by simp)] at hg_eq
  calc powerPairing (pCoords n d (Op f)) (pCoords n d g)
      = powerPairing (pCoords n d (Op (∑ μ ∈ shapesOfCard d, MvPolynomial.C (pCoords n d f μ) * powerSymmetric n μ)))
          (pCoords n d (∑ ν ∈ shapesOfCard d, MvPolynomial.C (pCoords n d g ν) * powerSymmetric n ν)) := by
        rw [← hf_eq, ← hg_eq]
    _ = ∑ μ ∈ shapesOfCard d, pCoords n d f μ *
          ∑ ν ∈ shapesOfCard d, pCoords n d g ν *
            powerPairing (pCoords n d (Op (powerSymmetric n μ))) (pCoords n d (powerSymmetric n ν)) := by
        rw [hlin_l]
        refine Finset.sum_congr rfl fun μ _ => by rw [hlin_r]
    _ = ∑ μ ∈ shapesOfCard d, pCoords n d f μ *
          ∑ ν ∈ shapesOfCard d, pCoords n d g ν *
            powerPairing (pCoords n d (powerSymmetric n μ)) (pCoords n d (Op (powerSymmetric n ν))) := by
        refine Finset.sum_congr rfl fun μ hμ =>
          congr_arg (pCoords n d f μ * ·)
            (Finset.sum_congr rfl fun ν hν => congr_arg (pCoords n d g ν * ·) (hbasis μ hμ ν hν))
    _ = powerPairing (pCoords n d (∑ μ ∈ shapesOfCard d, MvPolynomial.C (pCoords n d f μ) * powerSymmetric n μ))
          (pCoords n d (Op (∑ ν ∈ shapesOfCard d, MvPolynomial.C (pCoords n d g ν) * powerSymmetric n ν))) := by
        rw [hlin_l']
        refine Finset.sum_congr rfl fun μ _ => by rw [hlin_r']
    _ = powerPairing (pCoords n d f) (pCoords n d (Op g)) := by
        rw [← hf_eq, ← hg_eq]

end Section2

/-!
## Section 3: Divided Differences, Cherednik Operators, Sekiguchi–Debiard Identity (`T2`), and Knop–Sahi (1997)
-/

section Section3

lemma eulerPoly_C_mul {σ K : Type*} [CommRing K] (s : σ) (c : K) (p : MvPolynomial σ K) :
    eulerPoly s (MvPolynomial.C c * p) = MvPolynomial.C c * eulerPoly s p := by
  rw [eulerPoly_mul, eulerPoly_C, zero_mul, zero_add]

lemma eulerPoly_zero {σ K : Type*} [CommRing K] (s : σ) :
    eulerPoly s (0 : MvPolynomial σ K) = 0 := by simp [eulerPoly]

lemma eulerPoly_rename_perm {N : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin N))
    (i : Fin N) (p : MvPolynomial (Fin N) K) :
    MvPolynomial.rename σ (eulerPoly i p) = eulerPoly (σ i) (MvPolynomial.rename σ p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [eulerPoly_add, map_add, map_add, eulerPoly_add, hp, hq]
  | monomial e c =>
    rw [eulerPoly_monomial, MvPolynomial.smul_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.rename_monomial, eulerPoly_monomial, MvPolynomial.smul_monomial,
        Finsupp.mapDomain_apply σ.injective]


/-! ### 3.1 Divided differences `Nij` & Cherednik operators `ξ_i` -/

def swapPoly {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.rename (Equiv.swap i j)

def NijMonom {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (e : Fin N →₀ ℕ) (c : R) :
    MvPolynomial (Fin N) R :=
  if i = j then 0
  else if e j < e i then
    ∑ k ∈ Finset.range (e i - e j),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm
          (Function.update (Function.update (fun l => e l) i (e i - 1 - k)) j (e j + k))) c
  else if e i < e j then
    - ∑ k ∈ Finset.range (e j - e i),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm
          (Function.update (Function.update (fun l => e l) i (e i + k)) j (e j - 1 - k))) c
  else 0

lemma NijMonom_zero {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (e : Fin N →₀ ℕ) :
    NijMonom i j e (0 : R) = 0 := by
  unfold NijMonom; split_ifs <;> simp

lemma NijMonom_add {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (e : Fin N →₀ ℕ) (c₁ c₂ : R) :
    NijMonom i j e (c₁ + c₂) = NijMonom i j e c₁ + NijMonom i j e c₂ := by
  unfold NijMonom; split_ifs <;> simp [map_add, Finset.sum_add_distrib, add_comm]

def Nij {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    MvPolynomial (Fin N) R :=
  ∑ e ∈ f.support, NijMonom i j e (f.coeff e)

lemma equivFunOnFinite_symm_apply {N : ℕ} (g : Fin N → ℕ) (l : Fin N) :
    Finsupp.equivFunOnFinite.symm g l = g l := rfl

lemma Nij_zero {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    Nij i j (0 : MvPolynomial (Fin N) R) = 0 := by
  simp [Nij]

lemma Nij_add {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (f g : MvPolynomial (Fin N) R) :
    Nij i j (f + g) = Nij i j f + Nij i j g := by
  classical
  unfold Nij
  let S := f.support ∪ g.support
  have hS : (f + g).support ⊆ S := MvPolynomial.support_add
  have hrew : ∀ (r : MvPolynomial (Fin N) R), r.support ⊆ S →
      ∑ e ∈ r.support, NijMonom i j e (r.coeff e) = ∑ e ∈ S, NijMonom i j e (r.coeff e) := fun r hr =>
    Finset.sum_subset hr fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, NijMonom_zero]
  rw [hrew _ hS, hrew _ Finset.subset_union_left, hrew _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_add, NijMonom_add]

lemma Nij_monomial {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (e : Fin N →₀ ℕ) (c : R) :
    Nij i j (MvPolynomial.monomial e c) = NijMonom i j e c := by
  unfold Nij
  by_cases hc : c = 0
  · subst hc; simp [NijMonom_zero]
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma Nij_C_mul {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (a : R) (f : MvPolynomial (Fin N) R) :
    Nij i j (MvPolynomial.C a * f) = MvPolynomial.C a * Nij i j f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, Nij_add, Nij_add, mul_add, hp, hq]
  | monomial e c =>
    rw [MvPolynomial.C_mul_monomial, Nij_monomial, Nij_monomial]
    unfold NijMonom
    split_ifs
    · simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [MvPolynomial.C_mul_monomial]
    · rw [mul_neg, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [MvPolynomial.C_mul_monomial]
    · simp

lemma mul_X_sub_X_Nij {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    (MvPolynomial.X i - MvPolynomial.X j) * Nij i j f = f - swapPoly i j f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [Nij_add, mul_add, map_add, hp, hq]; ring
  | monomial e c =>
    rw [Nij_monomial]; unfold NijMonom
    by_cases hij : i = j
    · subst hij; simp [swapPoly]
    · rw [if_neg hij]
      have hswap_e : swapPoly i j (MvPolynomial.monomial e c) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i (e j)) j (e i))) c := by
        unfold swapPoly
        rw [MvPolynomial.rename_monomial]
        apply congr_arg (fun d => MvPolynomial.monomial d c)
        ext l
        rw [equivFunOnFinite_symm_apply]
        have hmd : (Finsupp.mapDomain (Equiv.swap i j) e) l = e (Equiv.swap i j l) := by
          conv_lhs => rw [show l = Equiv.swap i j (Equiv.swap i j l) from (Equiv.swap_apply_self i j l).symm]
          exact Finsupp.mapDomain_apply (Equiv.swap i j).injective e _
        rw [hmd]
        by_cases hlj : l = j
        · subst hlj; simp [Equiv.swap_apply_right]
        · by_cases hli : l = i
          · subst hli; simp [Function.update_of_ne hij, Equiv.swap_apply_left]
          · simp [Function.update_of_ne hlj, Function.update_of_ne hli, Equiv.swap_apply_of_ne_of_ne hli hlj]
      have hX_mul : ∀ (g : Fin N → ℕ) (t : Fin N),
          (MvPolynomial.X t : MvPolynomial (Fin N) R) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g) c =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (Function.update g t (g t + 1))) c := by
        intro g t
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        apply congr_arg (fun d => MvPolynomial.monomial d c)
        ext l
        simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply]
        by_cases hlt : l = t
        · subst hlt; simp [Nat.add_comm]
        · simp [Function.update_of_ne hlt, Ne.symm hlt]
      have hupd_eq : ∀ (a₁ b₁ a₂ b₂ : ℕ), a₁ = a₂ → b₁ = b₂ →
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i a₁) j b₁)) c =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i a₂) j b₂)) c := fun _ _ _ _ ha hb => by
        rw [ha, hb]
      have hX_i : ∀ (a b : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin N) R) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i a) j b)) c =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i (a + 1)) j b)) c := fun a b => by
        rw [hX_mul]; apply congr_arg (fun d => MvPolynomial.monomial d c); ext l
        simp only [equivFunOnFinite_symm_apply]
        by_cases hlj : l = j
        · subst hlj; simp [Function.update_of_ne (Ne.symm hij)]
        · by_cases hli : l = i
          · subst hli; simp [Function.update_of_ne hij]
          · simp [Function.update_of_ne hlj, Function.update_of_ne hli]
      have hX_j : ∀ (a b : ℕ),
          (MvPolynomial.X j : MvPolynomial (Fin N) R) * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i a) j b)) c =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i a) j (b + 1))) c := fun a b => by
        rw [hX_mul]; apply congr_arg (fun d => MvPolynomial.monomial d c); ext l
        simp only [equivFunOnFinite_symm_apply]
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [Function.update_of_ne hlj]
      have hself : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (Function.update (Function.update (fun l => e l) i (e i)) j (e j))) c = MvPolynomial.monomial e c := by
        apply congr_arg (fun d => MvPolynomial.monomial d c); ext l; simp only [equivFunOnFinite_symm_apply]
        by_cases hlj : l = j
        · subst hlj; simp
        · by_cases hli : l = i
          · subst hli; simp [Function.update_of_ne hij]
          · simp [Function.update_of_ne hlj]
      by_cases hlt : e j < e i
      · rw [if_pos hlt]
        let F : ℕ → MvPolynomial (Fin N) R := fun k =>
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
            (Function.update (Function.update (fun l => e l) i (e i - k)) j (e j + k))) c
        have hstep : ∀ k ∈ Finset.range (e i - e j),
            (MvPolynomial.X i - MvPolynomial.X j) *
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
                (Function.update (Function.update (fun l => e l) i (e i - 1 - k)) j (e j + k))) c =
            F k - F (k + 1) := by
          intro k hk
          have hklt : k < e i - e j := Finset.mem_range.mp hk
          rw [sub_mul, hX_i, hX_j]
          dsimp only [F]
          rw [hupd_eq (e i - 1 - k + 1) (e j + k) (e i - k) (e j + k) (by omega) rfl,
              hupd_eq (e i - 1 - k) (e j + k + 1) (e i - (k + 1)) (e j + (k + 1)) (by omega) (by omega)]
        rw [Finset.mul_sum, Finset.sum_congr rfl hstep, Finset.sum_range_sub', hswap_e]
        dsimp only [F]
        rw [hupd_eq (e i - 0) (e j + 0) (e i) (e j) (by omega) (by omega), hself,
            hupd_eq (e i - (e i - e j)) (e j + (e i - e j)) (e j) (e i) (by omega) (by omega)]
      · rw [if_neg hlt]
        by_cases hgt : e i < e j
        · rw [if_pos hgt, mul_neg, Finset.mul_sum]
          let F : ℕ → MvPolynomial (Fin N) R := fun k =>
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
              (Function.update (Function.update (fun l => e l) i (e i + k)) j (e j - k))) c
          have hstep : ∀ k ∈ Finset.range (e j - e i),
              (MvPolynomial.X i - MvPolynomial.X j) *
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
                  (Function.update (Function.update (fun l => e l) i (e i + k)) j (e j - 1 - k))) c =
              F (k + 1) - F k := by
            intro k hk
            have hklt : k < e j - e i := Finset.mem_range.mp hk
            rw [sub_mul, hX_i, hX_j]
            dsimp only [F]
            rw [hupd_eq (e i + k + 1) (e j - 1 - k) (e i + (k + 1)) (e j - (k + 1)) (by omega) (by omega),
                hupd_eq (e i + k) (e j - 1 - k + 1) (e i + k) (e j - k) rfl (by omega)]
          rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub, neg_sub, hswap_e]
          dsimp only [F]
          rw [hupd_eq (e i + 0) (e j - 0) (e i) (e j) (by omega) (by omega), hself,
              hupd_eq (e i + (e j - e i)) (e j - (e j - e i)) (e j) (e i) (by omega) (by omega)]
        · rw [if_neg hgt, mul_zero, hswap_e]
          have heq : e i = e j := by omega
          rw [hupd_eq (e j) (e i) (e i) (e j) heq.symm heq, hself, sub_self]

lemma X_sub_X_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin N) R) ≠ 0 := by
  intro h
  have hc := congr_arg (MvPolynomial.coeff (Finsupp.single i 1)) h
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl,
      MvPolynomial.coeff_zero] at hc
  have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
    intro h'
    have := congr_arg (fun f : Fin N →₀ ℕ => f j) h'
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hij)] at this
    exact one_ne_zero this
  rw [if_neg hne, sub_zero] at hc
  exact one_ne_zero hc

lemma Nij_eq_zero_of_swap {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {f : MvPolynomial (Fin N) R} (hf : swapPoly i j f = f) : Nij i j f = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero (R := R) hij)
  rw [mul_X_sub_X_Nij, hf, sub_self, mul_zero]

lemma Nij_mul_X_right_of_swap {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {f : MvPolynomial (Fin N) R} (hf : swapPoly i j f = f) : Nij i j (MvPolynomial.X j * f) = -f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero (R := R) hij)
  rw [mul_X_sub_X_Nij, map_mul, swapPoly, MvPolynomial.rename_X, Equiv.swap_apply_right]
  change MvPolynomial.X j * f - MvPolynomial.X i * swapPoly i j f = _
  rw [hf]; ring

/-- Cherednik operator `ξ_i` on `SymmetricPolynomial N`. -/
def cherednik (N : ℕ) (i : Fin N) (f : SymmetricPolynomial N) : SymmetricPolynomial N :=
  MvPolynomial.C RatFunc.X * eulerPoly i f +
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), Nij i j (MvPolynomial.X j * f)) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), MvPolynomial.X j * Nij i j f)

/-- Apply `∏_{i ∈ l} (u + n - 1 + ξ_i)` sequentially from right to left. -/
def cherednikProdAux (n : ℕ) (u : Coefficient) :
    List (Fin n) → SymmetricPolynomial n → SymmetricPolynomial n
  | [], f => f
  | i :: l, f =>
      let g := cherednikProdAux n u l f
      MvPolynomial.C (u + ((n - 1 : ℕ) : Coefficient)) * g + cherednik n i g

def cherednikProd (n : ℕ) (u : Coefficient) (f : SymmetricPolynomial n) : SymmetricPolynomial n :=
  cherednikProdAux n u (List.finRange n) f

/-! ### 3.3 Pure Field Linear Algebra: `detSD`, `T2a`, `T2b` -/

/-- Upper triangular bidiagonal matrix with `1` on diagonal and `-z` on superdiagonal. -/
def upperBidiag {F : Type*} [CommRing F] (m : ℕ) (z : F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j => if i = j then 1 else if i.val + 1 = j.val then -z else 0

lemma det_upperBidiag {F : Type*} [CommRing F] (m : ℕ) (z : F) :
    (upperBidiag m z).det = 1 := by
  have htri : (upperBidiag m z).BlockTriangular id := by
    intro i j hij
    simp only [upperBidiag, Matrix.of_apply]
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : i.val + 1 ≠ j.val := by have : j.val < i.val := hij; omega
    simp [h1, h2]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [upperBidiag]

lemma mul_upperBidiag_apply {F : Type*} [CommRing F] {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (z : F) (i r : Fin (m + 1)) :
    (M * upperBidiag (m + 1) z) i r =
      if _hr : r.val = 0 then M i 0 else M i r - z * M i ⟨r.val - 1, by omega⟩ := by
  rw [Matrix.mul_apply]
  by_cases hr : r.val = 0
  · rw [dif_pos hr]
    have hr0 : r = 0 := Fin.ext hr
    subst hr0
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [upperBidiag]
    · intro k _ hk
      simp only [upperBidiag, Matrix.of_apply, if_neg hk]
      have h2 : k.val + 1 ≠ (0 : Fin (m + 1)).val := by simp
      rw [if_neg h2, mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · rw [dif_neg hr]
    let p : Fin (m + 1) := ⟨r.val - 1, by omega⟩
    have hpr : p ≠ r := by intro h; have := congr_arg Fin.val h; dsimp [p] at this; omega
    have hsum : ∑ k : Fin (m + 1), M i k * upperBidiag (m + 1) z k r =
        M i r * upperBidiag (m + 1) z r r + M i p * upperBidiag (m + 1) z p r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpr, Finset.mem_univ p⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase r).erase p, M i k * upperBidiag (m + 1) z k r = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
        have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [upperBidiag, Matrix.of_apply, if_neg hkr]
        have h2 : k.val + 1 ≠ r.val := by
          intro heq; apply hkp; apply Fin.ext; dsimp [p]; omega
        rw [if_neg h2, mul_zero]
      rw [h0, add_zero]
    rw [hsum]
    have hrr : upperBidiag (m + 1) z r r = 1 := by simp [upperBidiag]
    have hpr_v : upperBidiag (m + 1) z p r = -z := by
      simp only [upperBidiag, Matrix.of_apply, if_neg hpr]
      have : p.val + 1 = r.val := by dsimp [p]; omega
      rw [if_pos this]
    rw [hrr, hpr_v]; ring

/-- Determinant of an `(m+1) × (m+1)` matrix whose last row is `c * z^r`. -/
lemma det_lastRow_geom {F : Type*} [CommRing F] {m : ℕ}
    (B : Fin m → Fin (m + 1) → F) (c z : F) :
    (Matrix.of fun i r : Fin (m + 1) =>
        if hi : i.val < m then B ⟨i.val, hi⟩ r else c * z ^ r.val).det =
      (-1 : F) ^ m * c *
        (Matrix.of fun i s : Fin m => B i s.succ - z * B i s.castSucc).det := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i r => if hi : i.val < m then B ⟨i.val, hi⟩ r else c * z ^ r.val
  have hmul : M.det = (M * upperBidiag (m + 1) z).det := by
    rw [Matrix.det_mul, det_upperBidiag, mul_one]
  rw [hmul, Matrix.det_succ_row _ (Fin.last m)]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · have hlast0 : (M * upperBidiag (m + 1) z) (Fin.last m) 0 = c := by
      rw [mul_upperBidiag_apply]; simp [M]
    rw [hlast0]
    have hsub : (M * upperBidiag (m + 1) z).submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
        Matrix.of fun i s : Fin m => B i s.succ - z * B i s.castSucc := by
      apply Matrix.ext; intro i s
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, Matrix.of_apply]
      rw [mul_upperBidiag_apply]
      simp [M, i.isLt]
      rfl
    rw [hsub]
    simp only [Fin.val_last, Fin.val_zero, add_zero]
  · intro r _ hr0
    have hval : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hlast_r : (M * upperBidiag (m + 1) z) (Fin.last m) r = 0 := by
      rw [mul_upperBidiag_apply, dif_neg hval]
      simp only [M, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
      have hp : r.val - 1 + 1 = r.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hval)
      have hpow : z ^ r.val = z ^ (r.val - 1) * z := by conv_lhs => rw [← hp]; rw [pow_succ]
      rw [hpow]; ring
    rw [hlast_r, mul_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Normalized Sekiguchi–Debiard determinant over any field `F`. -/
def detSD {F ι : Type*} [Field F] [DecidableEq ι] (S : Finset ι) (x a : ι → F) : F :=
  let e := S.equivFin.symm
  (Matrix.of fun i r : Fin S.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det /
  (Matrix.vandermonde fun i : Fin S.card => x (e i)).det

lemma det_vandermonde_ne_zero_of_injOn {F ι : Type*} [Field F] [DecidableEq ι]
    {S : Finset ι} {x : ι → F} (hx : Set.InjOn x S) (e : Fin S.card ≃ S) :
    (Matrix.vandermonde fun i : Fin S.card => x (e i)).det ≠ 0 := by
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  exact e.injective (Subtype.ext (hx (e i).2 (e j).2 hij))

lemma detSD_eq_of_equiv {F ι : Type*} [Field F] [DecidableEq ι]
    {S : Finset ι} {x : ι → F} (_hx : Set.InjOn x S) (a : ι → F) (e : Fin S.card ≃ S) :
    detSD S x a =
      (Matrix.of fun i r : Fin S.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det /
      (Matrix.vandermonde fun i : Fin S.card => x (e i)).det := by
  unfold detSD; dsimp only
  let σ : Equiv.Perm (Fin S.card) := S.equivFin.symm.trans e.symm
  have he : ∀ i, S.equivFin.symm i = e (σ i) := fun i => by simp [σ]
  have hnum : (Matrix.of fun i r : Fin S.card => (x (S.equivFin.symm i)) ^ r.val * (a (S.equivFin.symm i) + (r.val : F))).det =
      (Equiv.Perm.sign σ : F) *
        (Matrix.of fun i r : Fin S.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det := by
    have hsub : (Matrix.of fun i r : Fin S.card => (x (S.equivFin.symm i)) ^ r.val * (a (S.equivFin.symm i) + (r.val : F))) =
        (Matrix.of fun i r : Fin S.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).submatrix σ id := by
      apply Matrix.ext; intro i r; simp [he]
    rw [hsub, Matrix.det_permute]
  have hden : (Matrix.vandermonde fun i : Fin S.card => x (S.equivFin.symm i)).det =
      (Equiv.Perm.sign σ : F) * (Matrix.vandermonde fun i : Fin S.card => x (e i)).det := by
    have hsub : (Matrix.vandermonde fun i : Fin S.card => x (S.equivFin.symm i)) =
        (Matrix.vandermonde fun i : Fin S.card => x (e i)).submatrix σ id := by
      apply Matrix.ext; intro i r; simp [Matrix.vandermonde_apply, he]
    rw [hsub, Matrix.det_permute]
  have hsgn : ((Equiv.Perm.sign σ : ℤ) : F) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hnum, hden, mul_div_mul_left _ _ hsgn]

lemma detSD_empty {F ι : Type*} [Field F] [DecidableEq ι] (x a : ι → F) :
    detSD (∅ : Finset ι) x a = 1 := by
  unfold detSD; dsimp only
  have : IsEmpty (Fin (∅ : Finset ι).card) := by rw [Finset.card_empty]; infer_instance
  rw [Matrix.det_isEmpty, Matrix.det_isEmpty, div_one]

lemma detSD_congr {F ι : Type*} [Field F] [DecidableEq ι]
    {S : Finset ι} {x₁ x₂ a₁ a₂ : ι → F}
    (hx : ∀ i ∈ S, x₁ i = x₂ i) (ha : ∀ i ∈ S, a₁ i = a₂ i) :
    detSD S x₁ a₁ = detSD S x₂ a₂ := by
  unfold detSD; dsimp only
  congr 1
  · congr 1; apply Matrix.ext; intro i r
    simp [hx _ (S.equivFin.symm i).2, ha _ (S.equivFin.symm i).2]
  · congr 1; apply Matrix.ext; intro i r
    simp [Matrix.vandermonde_apply, hx _ (S.equivFin.symm i).2]

lemma det_submatrix_finCongr {F : Type*} [CommRing F] {m n : ℕ} (h : m = n) (M : Matrix (Fin n) (Fin n) F) :
    (M.submatrix (finCongr h) (finCongr h)).det = M.det := by
  subst h; rfl

lemma detSD_image_perm {F ι : Type*} [Field F] [DecidableEq ι]
    (σ : Equiv.Perm ι) {S : Finset ι} {x : ι → F} (hx : Set.InjOn x (S.image σ)) (a : ι → F) :
    detSD (S.image σ) x a = detSD S (x ∘ σ) (a ∘ σ) := by
  have hcard : (S.image σ).card = S.card := Finset.card_image_of_injective S σ.injective
  have hx' : Set.InjOn (x ∘ σ) S := fun i hi j hj h =>
    σ.injective (hx (Finset.mem_image_of_mem σ hi) (Finset.mem_image_of_mem σ hj) h)
  let e : Fin (S.image σ).card ≃ S.image σ :=
    (finCongr hcard).trans (S.equivFin.symm.trans
      { toFun := fun s => ⟨σ s.1, Finset.mem_image_of_mem σ s.2⟩
        invFun := fun s => ⟨σ.symm s.1, by
          obtain ⟨t, ht, hst⟩ := Finset.mem_image.mp s.2
          rw [← hst, Equiv.symm_apply_apply]; exact ht⟩
        left_inv := fun s => Subtype.ext (Equiv.symm_apply_apply σ s.1)
        right_inv := fun s => Subtype.ext (Equiv.apply_symm_apply σ s.1) })
  rw [detSD_eq_of_equiv hx a e, detSD]
  have heq : ∀ i : Fin (S.image σ).card, (e i).1 = σ (S.equivFin.symm (finCongr hcard i)).1 := fun _ => rfl
  have hdet1 : (Matrix.of fun i r : Fin (S.image σ).card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det =
      (Matrix.of fun i r : Fin S.card => (x (σ (S.equivFin.symm i))) ^ r.val * (a (σ (S.equivFin.symm i)) + (r.val : F))).det := by
    let M : Matrix (Fin S.card) (Fin S.card) F :=
      Matrix.of fun i r => (x (σ (S.equivFin.symm i))) ^ r.val * (a (σ (S.equivFin.symm i)) + (r.val : F))
    have hsub : (Matrix.of fun i r : Fin (S.image σ).card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))) =
        M.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [M, heq]
    rw [hsub, det_submatrix_finCongr]
  have hdet2 : (Matrix.vandermonde fun i : Fin (S.image σ).card => x (e i)).det =
      (Matrix.vandermonde fun i : Fin S.card => x (σ (S.equivFin.symm i))).det := by
    let V : Matrix (Fin S.card) (Fin S.card) F := Matrix.vandermonde fun i => x (σ (S.equivFin.symm i))
    have hsub : (Matrix.vandermonde fun i : Fin (S.image σ).card => x (e i)) =
        V.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [V, Matrix.vandermonde_apply, heq]
    rw [hsub, det_submatrix_finCongr]
  rw [hdet1, hdet2]; rfl

/-- Helper bijection putting `k ∉ T` at the last index `Fin.last T.card` of `insert k T`. -/
def insertEquiv {ι : Type*} [DecidableEq ι] {T : Finset ι} {k : ι} (hk : k ∉ T) :
    Fin (T.card + 1) ≃ (insert k T : Finset ι) :=
  { toFun := fun i =>
      if hi : i.val < T.card then
        ⟨(T.equivFin.symm ⟨i.val, hi⟩).1, Finset.mem_insert_of_mem (T.equivFin.symm ⟨i.val, hi⟩).2⟩
      else ⟨k, Finset.mem_insert_self k T⟩
    invFun := fun s =>
      if hs : s.1 = k then Fin.last T.card
      else (T.equivFin ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left hs⟩).castSucc
    left_inv := fun i => by
      by_cases hi : i.val < T.card
      · have hne : (T.equivFin.symm ⟨i.val, hi⟩).1 ≠ k := fun h => hk (h ▸ (T.equivFin.symm ⟨i.val, hi⟩).2)
        simp only [dif_pos hi, dif_neg hne]
        apply Fin.ext; simp
      · have hil : i = Fin.last T.card := Fin.ext (by simp only [Fin.val_last]; omega)
        simp [hil]
    right_inv := fun s => by
      by_cases hs : s.1 = k
      · apply Subtype.ext; simp [hs]
      · simp only [dif_neg hs, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
        apply Subtype.ext; simp }

/-- Vandermonde determinant ratio for inserting `k ∉ T`. -/
lemma det_vandermonde_insert {F ι : Type*} [CommRing F] [DecidableEq ι]
    {T : Finset ι} {k : ι} (hk : k ∉ T) (x : ι → F) :
    (Matrix.vandermonde fun i : Fin (T.card + 1) => x (insertEquiv hk i)).det =
      (∏ i ∈ T, (x k - x i)) * (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det := by
  have hmat : (Matrix.vandermonde fun i : Fin (T.card + 1) => x (insertEquiv hk i)) =
      Matrix.of fun i r : Fin (T.card + 1) =>
        if hi : i.val < T.card then (x (T.equivFin.symm ⟨i.val, hi⟩)) ^ r.val
        else 1 * (x k) ^ r.val := by
    apply Matrix.ext; intro i r
    simp only [Matrix.vandermonde_apply, Matrix.of_apply, insertEquiv, Equiv.coe_fn_mk, one_mul]
    split_ifs <;> rfl
  rw [hmat, det_lastRow_geom (B := fun i r => (x (T.equivFin.symm i)) ^ r.val)]
  have hsub : (Matrix.of fun i s : Fin T.card =>
        (x (T.equivFin.symm i)) ^ s.succ.val - x k * (x (T.equivFin.symm i)) ^ s.castSucc.val) =
      Matrix.of fun i s : Fin T.card =>
        (-(x k - x (T.equivFin.symm i))) * ((Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)) i s) := by
    apply Matrix.ext; intro i s
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  rw [hsub, Matrix.det_mul_column]
  have hprod : (∏ i : Fin T.card, -(x k - x (T.equivFin.symm i))) =
      (-1 : F) ^ T.card * ∏ t ∈ T, (x k - x t) := by
    have h1 : (∏ i : Fin T.card, -(x k - x (T.equivFin.symm i))) =
        (∏ _ : Fin T.card, (-1 : F)) * ∏ i : Fin T.card, (x k - x (T.equivFin.symm i)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.prod_attach T]
    exact Fintype.prod_equiv T.equivFin.symm _ _ fun i => rfl
  rw [hprod]
  have hneg : (-1 : F) ^ T.card * (-1 : F) ^ T.card = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : F) ^ T.card * 1 * ((-1 : F) ^ T.card * (∏ t ∈ T, (x k - x t)) *
          (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det)
      = ((-1 : F) ^ T.card * (-1 : F) ^ T.card) * (∏ t ∈ T, (x k - x t)) *
          (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det := by ring
    _ = (∏ t ∈ T, (x k - x t)) * (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det := by
      rw [hneg, one_mul]

/-- Row difference identity: replacing `a k` by `c` in `detSD T x a`. -/
lemma detSD_row_diff {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {k : ι} (hk : k ∈ T) {x : ι → F} (hx : Set.InjOn x T) (a : ι → F) (c : F) :
    detSD T x a - detSD T x (Function.update a k c) =
      (a k - c) * detSD (T.erase k) x (fun i => a i - x i / (x k - x i)) := by
  let T' := T.erase k
  have hk' : k ∉ T' := Finset.notMem_erase k T
  have hT : T = insert k T' := (Finset.insert_erase hk).symm
  have hcard : T.card = T'.card + 1 := by rw [hT, Finset.card_insert_of_notMem hk']
  let e : Fin T.card ≃ T := (finCongr hcard).trans ((insertEquiv hk').trans (Equiv.subtypeEquivRight (fun s => by rw [← hT])))
  rw [detSD_eq_of_equiv hx a e, detSD_eq_of_equiv hx (Function.update a k c) e, ← sub_div]
  have hreindex : ∀ (f : Fin (T'.card + 1) → Fin (T'.card + 1) → F),
      (Matrix.of fun i r : Fin T.card => f (finCongr hcard i) (finCongr hcard r)).det =
        (Matrix.of f).det := fun f => by
    have hsub : (Matrix.of fun i r : Fin T.card => f (finCongr hcard i) (finCongr hcard r)) =
        (Matrix.of f).submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; rfl
    rw [hsub, det_submatrix_finCongr]
  have hnum_sub :
      (Matrix.of fun i r : Fin T.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det -
      (Matrix.of fun i r : Fin T.card => (x (e i)) ^ r.val * (Function.update a k c (e i) + (r.val : F))).det =
      (Matrix.of fun i r : Fin (T'.card + 1) =>
        if hi : i.val < T'.card then (x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ r.val * (a (T'.equivFin.symm ⟨i.val, hi⟩) + (r.val : F))
        else (a k - c) * (x k) ^ r.val).det := by
    have h1 : (Matrix.of fun i r : Fin T.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det =
        (Matrix.of fun i r : Fin (T'.card + 1) =>
          (x (insertEquiv hk' i)) ^ r.val * (a (insertEquiv hk' i) + (r.val : F))).det := by
      let M₀ : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
        Matrix.of fun i r => (x (insertEquiv hk' i)) ^ r.val * (a (insertEquiv hk' i) + (r.val : F))
      have hsub : (Matrix.of fun i r : Fin T.card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))) =
          M₀.submatrix (finCongr hcard) (finCongr hcard) := by
        apply Matrix.ext; intro i r; simp [M₀, e]
      rw [hsub, det_submatrix_finCongr]
    have h2 : (Matrix.of fun i r : Fin T.card => (x (e i)) ^ r.val * (Function.update a k c (e i) + (r.val : F))).det =
        (Matrix.of fun i r : Fin (T'.card + 1) =>
          (x (insertEquiv hk' i)) ^ r.val * (Function.update a k c (insertEquiv hk' i) + (r.val : F))).det := by
      let M₀ : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
        Matrix.of fun i r => (x (insertEquiv hk' i)) ^ r.val * (Function.update a k c (insertEquiv hk' i) + (r.val : F))
      have hsub : (Matrix.of fun i r : Fin T.card => (x (e i)) ^ r.val * (Function.update a k c (e i) + (r.val : F))) =
          M₀.submatrix (finCongr hcard) (finCongr hcard) := by
        apply Matrix.ext; intro i r; simp [M₀, e]
      rw [hsub, det_submatrix_finCongr]
    rw [h1, h2]
    let M : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
      Matrix.of fun i r => (x (insertEquiv hk' i)) ^ r.val * (a (insertEquiv hk' i) + (r.val : F))
    let r₁ : Fin (T'.card + 1) → F := fun r => (x k) ^ r.val * (a k + (r.val : F))
    let r₂ : Fin (T'.card + 1) → F := fun r => (x k) ^ r.val * (c + (r.val : F))
    have hM1 : M = M.updateRow (Fin.last T'.card) r₁ := by
      apply Matrix.ext; intro i r
      by_cases hi : i = Fin.last T'.card
      · subst hi; simp [M, r₁, insertEquiv]
      · simp [Matrix.updateRow_ne hi]
    have hM2 : (Matrix.of fun i r : Fin (T'.card + 1) =>
          (x (insertEquiv hk' i)) ^ r.val * (Function.update a k c (insertEquiv hk' i) + (r.val : F))) =
        M.updateRow (Fin.last T'.card) r₂ := by
      apply Matrix.ext; intro i r
      by_cases hi : i = Fin.last T'.card
      · subst hi; simp [r₂, insertEquiv]
      · have hilt : i.val < T'.card := by have := i.isLt; have : i.val ≠ T'.card := fun h => hi (Fin.ext h); omega
        have hne : (insertEquiv hk' i).1 ≠ k := by
          simp only [insertEquiv, Equiv.coe_fn_mk, dif_pos hilt]
          exact fun h => hk' (h ▸ (T'.equivFin.symm ⟨i.val, hilt⟩).2)
        simp [Matrix.updateRow_ne hi, M, Function.update_of_ne hne]
    have hM3 : (Matrix.of fun i r : Fin (T'.card + 1) =>
          if hi : i.val < T'.card then (x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ r.val * (a (T'.equivFin.symm ⟨i.val, hi⟩) + (r.val : F))
          else (a k - c) * (x k) ^ r.val) =
        M.updateRow (Fin.last T'.card) (r₁ - r₂) := by
      apply Matrix.ext; intro i r
      by_cases hi : i = Fin.last T'.card
      · subst hi; simp only [Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte,
          Matrix.updateRow_self, Pi.sub_apply, r₁, r₂]; ring
      · have hilt : i.val < T'.card := by have := i.isLt; have : i.val ≠ T'.card := fun h => hi (Fin.ext h); omega
        simp [Matrix.updateRow_ne hi, M, insertEquiv, hilt]
    rw [hM3, hM2]
    change M.det - (M.updateRow (Fin.last T'.card) r₂).det = _
    conv_lhs => arg 1; rw [hM1]
    have hneg_r : -(M.updateRow (Fin.last T'.card) r₂).det = (M.updateRow (Fin.last T'.card) ((-1 : F) • r₂)).det := by
      rw [Matrix.det_updateRow_smul]; ring
    rw [sub_eq_add_neg, hneg_r, ← Matrix.det_updateRow_add]
    congr 2; ext r; simp; ring
  have hden : (Matrix.vandermonde fun i : Fin T.card => x (e i)).det =
      (∏ t ∈ T', (x k - x t)) * (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det := by
    let V₀ : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
      Matrix.vandermonde fun i => x (insertEquiv hk' i)
    have hsub : (Matrix.vandermonde fun i : Fin T.card => x (e i)) =
        V₀.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [V₀, Matrix.vandermonde_apply, e]
    rw [hsub, det_submatrix_finCongr, det_vandermonde_insert hk' x]
  rw [hnum_sub, det_lastRow_geom (B := fun i r => (x (T'.equivFin.symm i)) ^ r.val * (a (T'.equivFin.symm i) + (r.val : F))), hden]
  have hsub : (Matrix.of fun i s : Fin T'.card =>
        (x (T'.equivFin.symm i)) ^ s.succ.val * (a (T'.equivFin.symm i) + (s.succ.val : F)) -
          x k * ((x (T'.equivFin.symm i)) ^ s.castSucc.val * (a (T'.equivFin.symm i) + (s.castSucc.val : F)))) =
      Matrix.of fun i s : Fin T'.card =>
        (-(x k - x (T'.equivFin.symm i))) *
          ((Matrix.of fun i s : Fin T'.card =>
            (x (T'.equivFin.symm i)) ^ s.val *
              ((a (T'.equivFin.symm i) - x (T'.equivFin.symm i) / (x k - x (T'.equivFin.symm i))) + (s.val : F))) i s) := by
    apply Matrix.ext; intro i s
    have hne : x k - x (T'.equivFin.symm i) ≠ 0 := by
      have hiT : (T'.equivFin.symm i).1 ∈ T := Finset.mem_of_mem_erase (T'.equivFin.symm i).2
      have hne_i : k ≠ (T'.equivFin.symm i).1 := fun h => hk' (h ▸ (T'.equivFin.symm i).2)
      exact sub_ne_zero.mpr (fun h => hne_i (hx hk hiT h))
    simp only [Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hne]
    ring
  rw [hsub, Matrix.det_mul_column]
  have hprod : (∏ i : Fin T'.card, -(x k - x (T'.equivFin.symm i))) =
      (-1 : F) ^ T'.card * ∏ t ∈ T', (x k - x t) := by
    have h1 : (∏ i : Fin T'.card, -(x k - x (T'.equivFin.symm i))) =
        (∏ _ : Fin T'.card, (-1 : F)) * ∏ i : Fin T'.card, (x k - x (T'.equivFin.symm i)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.prod_attach T']
    exact Fintype.prod_equiv T'.equivFin.symm _ _ fun i => rfl
  rw [hprod]
  have hprod_ne : (∏ t ∈ T', (x k - x t)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    exact sub_ne_zero.mpr (fun h => hk' (hx hk (Finset.mem_of_mem_erase ht) h ▸ ht))
  have hneg : (-1 : F) ^ T'.card * (-1 : F) ^ T'.card = 1 := by rw [← mul_pow]; norm_num
  unfold detSD; dsimp only
  let D := (Matrix.of fun i s : Fin T'.card =>
    (x (T'.equivFin.symm i)) ^ s.val *
      (a (T'.equivFin.symm i) - x (T'.equivFin.symm i) / (x k - x (T'.equivFin.symm i)) + (s.val : F))).det
  have hnum_simp :
      (-1 : F) ^ T'.card * (a k - c) * ((-1 : F) ^ T'.card * (∏ t ∈ T', (x k - x t)) * D) =
      (∏ t ∈ T', (x k - x t)) * ((a k - c) * D) := by
    calc (-1 : F) ^ T'.card * (a k - c) * ((-1 : F) ^ T'.card * (∏ t ∈ T', (x k - x t)) * D)
        = ((-1 : F) ^ T'.card * (-1 : F) ^ T'.card) * (∏ t ∈ T', (x k - x t)) * ((a k - c) * D) := by ring
      _ = (∏ t ∈ T', (x k - x t)) * ((a k - c) * D) := by rw [hneg, one_mul]
  change ((-1 : F) ^ T'.card * (a k - c) * ((-1 : F) ^ T'.card * (∏ t ∈ T', (x k - x t)) * D)) /
      ((∏ t ∈ T', (x k - x t)) * (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det) =
      (a k - c) * (D / (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det)
  rw [hnum_simp, mul_div_mul_left _ _ hprod_ne, mul_div_assoc]

/-- The cleared-denominator polynomial `Q(T, x, a)(z) = (∏_{i ∈ T} (z - x_i)) * detSD T x (a_i - x_i/(z - x_i))`. -/
def Qpoly {F ι : Type*} [Field F] [DecidableEq ι] (T : Finset ι) (x a : ι → F) : Polynomial F :=
  let e := T.equivFin.symm
  Polynomial.C ((Matrix.vandermonde fun i : Fin T.card => x (e i)).det)⁻¹ *
    (Matrix.of fun i r : Fin T.card =>
      Polynomial.C ((x (e i)) ^ r.val) *
        (Polynomial.C (a (e i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (e i))) - Polynomial.C (x (e i)))).det

lemma Qpoly_eq_of_equiv {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {x : ι → F} (_hx : Set.InjOn x T) (a : ι → F) (e : Fin T.card ≃ T) :
    Qpoly T x a =
      Polynomial.C ((Matrix.vandermonde fun i : Fin T.card => x (e i)).det)⁻¹ *
        (Matrix.of fun i r : Fin T.card =>
          Polynomial.C ((x (e i)) ^ r.val) *
            (Polynomial.C (a (e i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (e i))) - Polynomial.C (x (e i)))).det := by
  unfold Qpoly; dsimp only
  let σ : Equiv.Perm (Fin T.card) := T.equivFin.symm.trans e.symm
  have he : ∀ i, T.equivFin.symm i = e (σ i) := fun i => by simp [σ]
  have hnum : (Matrix.of fun i r : Fin T.card =>
        Polynomial.C ((x (T.equivFin.symm i)) ^ r.val) *
          (Polynomial.C (a (T.equivFin.symm i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (T.equivFin.symm i))) - Polynomial.C (x (T.equivFin.symm i)))).det =
      Polynomial.C (Equiv.Perm.sign σ : F) *
        (Matrix.of fun i r : Fin T.card =>
          Polynomial.C ((x (e i)) ^ r.val) *
            (Polynomial.C (a (e i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (e i))) - Polynomial.C (x (e i)))).det := by
    have hsub : (Matrix.of fun i r : Fin T.card =>
          Polynomial.C ((x (T.equivFin.symm i)) ^ r.val) *
            (Polynomial.C (a (T.equivFin.symm i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (T.equivFin.symm i))) - Polynomial.C (x (T.equivFin.symm i)))) =
        (Matrix.of fun i r : Fin T.card =>
          Polynomial.C ((x (e i)) ^ r.val) *
            (Polynomial.C (a (e i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (e i))) - Polynomial.C (x (e i)))).submatrix σ id := by
      apply Matrix.ext; intro i r; simp [he]
    rw [hsub, Matrix.det_permute]; simp
  have hden : (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det =
      (Equiv.Perm.sign σ : F) * (Matrix.vandermonde fun i : Fin T.card => x (e i)).det := by
    have hsub : (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)) =
        (Matrix.vandermonde fun i : Fin T.card => x (e i)).submatrix σ id := by
      apply Matrix.ext; intro i r; simp [Matrix.vandermonde_apply, he]
    rw [hsub, Matrix.det_permute]
  have hsgn : ((Equiv.Perm.sign σ : ℤ) : F) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hnum, hden, mul_inv, map_mul, ← mul_assoc]
  have hcan : Polynomial.C ((Equiv.Perm.sign σ : F))⁻¹ *
      Polynomial.C ((Matrix.vandermonde fun i : Fin T.card => x (e i)).det)⁻¹ *
      Polynomial.C (Equiv.Perm.sign σ : F) =
      Polynomial.C ((Matrix.vandermonde fun i : Fin T.card => x (e i)).det)⁻¹ := by
    rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ hsgn, map_one, one_mul]
  rw [hcan]

lemma Qpoly_natDegree_le {F ι : Type*} [Field F] [DecidableEq ι] (T : Finset ι) (x a : ι → F) :
    (Qpoly T x a).natDegree ≤ T.card := by
  unfold Qpoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  simp only [Function.comp_apply, Matrix.of_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  have hdeg_z : ((Equiv.Perm.sign σ : ℤ) : Polynomial F).natDegree = 0 := by
    rw [← Polynomial.C_eq_intCast]; exact Polynomial.natDegree_C _
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [hdeg_z, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin T.card, (Polynomial.C ((x (T.equivFin.symm (σ i))) ^ i.val) *
          (Polynomial.C (a (T.equivFin.symm (σ i)) + (i.val : F)) *
            (Polynomial.X - Polynomial.C (x (T.equivFin.symm (σ i)))) -
            Polynomial.C (x (T.equivFin.symm (σ i))))).natDegree
      ≤ ∑ _ : Fin T.card, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [Polynomial.natDegree_C, max_le_iff]
        refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans ?_, Nat.zero_le 1⟩
        exact (Polynomial.natDegree_X_sub_C _).le
    _ = T.card := by simp

lemma Qpoly_coeff_card {F ι : Type*} [Field F] [DecidableEq ι] (T : Finset ι) (x a : ι → F) :
    (Qpoly T x a).coeff T.card = detSD T x a := by
  unfold Qpoly detSD; dsimp only
  rw [Polynomial.coeff_C_mul, div_eq_inv_mul]
  congr 1
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.coeff_smul]
  congr 1
  -- Coefficient of `X^m` in a product of `m` degree-≤-1 polynomials is product of their `coeff 1`!
  have hprod_coeff : ∀ (S : Finset (Fin T.card)) (g : Fin T.card → Polynomial F),
      (∀ i ∈ S, (g i).natDegree ≤ 1) →
      (∏ i ∈ S, g i).coeff S.card = ∏ i ∈ S, (g i).coeff 1 := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hdegS : (∏ j ∈ S, g j).natDegree ≤ S.card :=
        (Polynomial.natDegree_prod_le _ _).trans (by
          calc ∑ j ∈ S, (g j).natDegree ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun j hj => hg j (Finset.mem_insert_of_mem hj)
            _ = S.card := by simp)
      have hdegi : (g i).natDegree ≤ 1 := hg i (Finset.mem_insert_self i S)
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, S.card)]
      · rw [ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
      · intro p hp hne
        have hsum : p.1 + p.2 = S.card + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases h1 : 1 < p.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegi h1), zero_mul]
        · have h2 : S.card < p.2 := by
            by_contra hle; apply hne; exact Prod.ext (by omega) (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegS h2), mul_zero]
      · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hn
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin T.card)),
      (Polynomial.C ((x (T.equivFin.symm (σ i))) ^ i.val) *
        (Polynomial.C (a (T.equivFin.symm (σ i)) + (i.val : F)) *
          (Polynomial.X - Polynomial.C (x (T.equivFin.symm (σ i)))) -
          Polynomial.C (x (T.equivFin.symm (σ i))))).natDegree ≤ 1 := fun i _ => by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_C, max_le_iff]
    exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C _).le, Nat.zero_le 1⟩
  have hc := hprod_coeff Finset.univ _ h1
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  simp only [Matrix.of_apply]
  rw [hc]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma eval_det {F ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
    (z : F) (M : Matrix ι ι (Polynomial F)) :
    Polynomial.eval z M.det = ((Polynomial.evalRingHom z).mapMatrix M).det := by
  change (Polynomial.evalRingHom z) M.det = _
  rw [RingHom.map_det]

lemma Qpoly_eval_not_mem {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {x : ι → F} (a : ι → F) {z : F} (hz : ∀ i ∈ T, z ≠ x i) :
    (Qpoly T x a).eval z =
      (∏ i ∈ T, (z - x i)) * detSD T x (fun i => a i - x i / (z - x i)) := by
  unfold Qpoly detSD; dsimp only
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_det]
  have hmat : (Polynomial.evalRingHom z).mapMatrix
        (Matrix.of fun i r : Fin T.card =>
          Polynomial.C ((x (T.equivFin.symm i)) ^ r.val) *
            (Polynomial.C (a (T.equivFin.symm i) + (r.val : F)) *
              (Polynomial.X - Polynomial.C (x (T.equivFin.symm i))) -
              Polynomial.C (x (T.equivFin.symm i)))) =
      Matrix.of fun i r : Fin T.card =>
        (z - x (T.equivFin.symm i)) *
          ((Matrix.of fun i r : Fin T.card =>
            (x (T.equivFin.symm i)) ^ r.val *
              ((a (T.equivFin.symm i) - x (T.equivFin.symm i) / (z - x (T.equivFin.symm i))) + (r.val : F))) i r) := by
    apply Matrix.ext; intro i r
    have hne : z - x (T.equivFin.symm i) ≠ 0 := sub_ne_zero.mpr (hz _ (T.equivFin.symm i).2)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hne]; ring
  rw [hmat, Matrix.det_mul_column]
  have hprod : (∏ i : Fin T.card, (z - x (T.equivFin.symm i))) = ∏ t ∈ T, (z - x t) := by
    rw [← Finset.prod_attach T]
    exact Fintype.prod_equiv T.equivFin.symm _ _ fun i => rfl
  rw [hprod, div_eq_inv_mul]; ring

lemma Qpoly_eval_mem {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {k : ι} (hk : k ∈ T) {x : ι → F} (hx : Set.InjOn x T) (a : ι → F) :
    (Qpoly T x a).eval (x k) =
      -x k * (Qpoly (T.erase k) x (fun i => a i - x i / (x k - x i))).eval (x k) := by
  let T' := T.erase k
  have hk' : k ∉ T' := Finset.notMem_erase k T
  have hT : T = insert k T' := (Finset.insert_erase hk).symm
  have hcard : T.card = T'.card + 1 := by rw [hT, Finset.card_insert_of_notMem hk']
  let e : Fin T.card ≃ T := (finCongr hcard).trans ((insertEquiv hk').trans (Equiv.subtypeEquivRight (fun s => by rw [← hT])))
  rw [Qpoly_eq_of_equiv hx a e, Polynomial.eval_mul, Polynomial.eval_C, eval_det]
  have hreindex_num :
      ((Polynomial.evalRingHom (x k)).mapMatrix (Matrix.of fun i r : Fin T.card =>
        Polynomial.C ((x (e i)) ^ r.val) *
          (Polynomial.C (a (e i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (e i))) - Polynomial.C (x (e i))))).det =
      (Matrix.of fun i r : Fin (T'.card + 1) =>
        if hi : i.val < T'.card then
          (x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ r.val *
            ((a (T'.equivFin.symm ⟨i.val, hi⟩) + (r.val : F)) * (x k - x (T'.equivFin.symm ⟨i.val, hi⟩)) - x (T'.equivFin.symm ⟨i.val, hi⟩))
        else (-x k) * (x k) ^ r.val).det := by
    let M : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
      Matrix.of fun i r =>
        if hi : i.val < T'.card then
          (x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ r.val *
            ((a (T'.equivFin.symm ⟨i.val, hi⟩) + (r.val : F)) * (x k - x (T'.equivFin.symm ⟨i.val, hi⟩)) - x (T'.equivFin.symm ⟨i.val, hi⟩))
        else (-x k) * (x k) ^ r.val
    have hsub : (Polynomial.evalRingHom (x k)).mapMatrix (Matrix.of fun i r : Fin T.card =>
          Polynomial.C ((x (e i)) ^ r.val) *
            (Polynomial.C (a (e i) + (r.val : F)) * (Polynomial.X - Polynomial.C (x (e i))) - Polynomial.C (x (e i)))) =
        M.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, M]
      have he_val : (e i).1 = (insertEquiv hk' (finCongr hcard i)).1 := rfl
      rw [he_val]
      by_cases hi : i.val < T'.card
      · simp only [insertEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, dif_pos hi]
      · simp only [insertEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, dif_neg hi]; ring
    rw [hsub, det_submatrix_finCongr]
  have hden : (Matrix.vandermonde fun i : Fin T.card => x (e i)).det =
      (∏ t ∈ T', (x k - x t)) * (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det := by
    let V : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
      Matrix.vandermonde fun i => x (insertEquiv hk' i)
    have hsub : (Matrix.vandermonde fun i : Fin T.card => x (e i)) =
        V.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [V, Matrix.vandermonde_apply, e]
    rw [hsub, det_submatrix_finCongr, det_vandermonde_insert hk' x]
  rw [hreindex_num, det_lastRow_geom (B := fun i r => (x (T'.equivFin.symm i)) ^ r.val *
    ((a (T'.equivFin.symm i) + (r.val : F)) * (x k - x (T'.equivFin.symm i)) - x (T'.equivFin.symm i))), hden]
  have hsub : (Matrix.of fun i s : Fin T'.card =>
        (x (T'.equivFin.symm i)) ^ s.succ.val *
          ((a (T'.equivFin.symm i) + (s.succ.val : F)) * (x k - x (T'.equivFin.symm i)) - x (T'.equivFin.symm i)) -
        x k * ((x (T'.equivFin.symm i)) ^ s.castSucc.val *
          ((a (T'.equivFin.symm i) + (s.castSucc.val : F)) * (x k - x (T'.equivFin.symm i)) - x (T'.equivFin.symm i)))) =
      Matrix.of fun i s : Fin T'.card =>
        (-(x k - x (T'.equivFin.symm i))) *
          ((Polynomial.evalRingHom (x k)).mapMatrix (Matrix.of fun i s : Fin T'.card =>
            Polynomial.C ((x (T'.equivFin.symm i)) ^ s.val) *
              (Polynomial.C ((a (T'.equivFin.symm i) - x (T'.equivFin.symm i) / (x k - x (T'.equivFin.symm i))) + (s.val : F)) *
                (Polynomial.X - Polynomial.C (x (T'.equivFin.symm i))) - Polynomial.C (x (T'.equivFin.symm i)))) i s) := by
    apply Matrix.ext; intro i s
    have hne : x k - x (T'.equivFin.symm i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hk' (hx hk (Finset.mem_of_mem_erase (T'.equivFin.symm i).2) h ▸ (T'.equivFin.symm i).2))
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Fin.val_succ, Fin.val_castSucc, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hne]; ring
  rw [hsub, Matrix.det_mul_column]
  have hprod : (∏ i : Fin T'.card, -(x k - x (T'.equivFin.symm i))) =
      (-1 : F) ^ T'.card * ∏ t ∈ T', (x k - x t) := by
    have h1 : (∏ i : Fin T'.card, -(x k - x (T'.equivFin.symm i))) =
        (∏ _ : Fin T'.card, (-1 : F)) * ∏ i : Fin T'.card, (x k - x (T'.equivFin.symm i)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [← Finset.prod_attach T']; exact Fintype.prod_equiv T'.equivFin.symm _ _ fun i => rfl
  rw [hprod]
  have hprod_ne : (∏ t ∈ T', (x k - x t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht =>
      sub_ne_zero.mpr (fun h => hk' (hx hk (Finset.mem_of_mem_erase ht) h ▸ ht))
  have hneg : (-1 : F) ^ T'.card * (-1 : F) ^ T'.card = 1 := by rw [← mul_pow]; norm_num
  unfold Qpoly; dsimp only
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_det, mul_inv]
  let D := ((Polynomial.evalRingHom (x k)).mapMatrix (Matrix.of fun i s : Fin T'.card =>
    Polynomial.C ((x (T'.equivFin.symm i)) ^ s.val) *
      (Polynomial.C ((a (T'.equivFin.symm i) - x (T'.equivFin.symm i) / (x k - x (T'.equivFin.symm i))) + (s.val : F)) *
        (Polynomial.X - Polynomial.C (x (T'.equivFin.symm i))) - Polynomial.C (x (T'.equivFin.symm i))))).det
  let V := (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det
  change ((∏ t ∈ T', (x k - x t))⁻¹ * V⁻¹) *
      ((-1 : F) ^ T'.card * -x k * ((-1 : F) ^ T'.card * (∏ t ∈ T', (x k - x t)) * D)) =
      -x k * (V⁻¹ * D)
  calc ((∏ t ∈ T', (x k - x t))⁻¹ * V⁻¹) *
        ((-1 : F) ^ T'.card * -x k * ((-1 : F) ^ T'.card * (∏ t ∈ T', (x k - x t)) * D))
      = ((-1 : F) ^ T'.card * (-1 : F) ^ T'.card) * ((∏ t ∈ T', (x k - x t))⁻¹ * (∏ t ∈ T', (x k - x t))) *
        (-x k * (V⁻¹ * D)) := by ring
    _ = -x k * (V⁻¹ * D) := by rw [hneg, inv_mul_cancel₀ hprod_ne, one_mul, one_mul]

/-- T2a (polynomial form): exact shift identity for `Qpoly T x a`! -/
lemma T2a_poly {F ι : Type*} [Field F] [DecidableEq ι] :
    ∀ (m : ℕ) (T : Finset ι), T.card = m → ∀ {x : ι → F}, Set.InjOn x T → ∀ (a : ι → F),
      Qpoly T x a =
        Polynomial.C (detSD T x a) * (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))) -
          ∑ j ∈ T, Polynomial.C (x j) * Qpoly (T.erase j) x a := by
  intro m
  induction m with
  | zero =>
    intro T hT x hx a
    have hTe : T = ∅ := Finset.card_eq_zero.mp hT
    subst hTe
    rw [detSD_empty]; unfold Qpoly; dsimp only
    have : IsEmpty (Fin (∅ : Finset ι).card) := by rw [Finset.card_empty]; infer_instance
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty]; simp
  | succ m ih =>
    intro T hT x hx a
    let L := Qpoly T x a
    let R := Polynomial.C (detSD T x a) * (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))) -
      ∑ j ∈ T, Polynomial.C (x j) * Qpoly (T.erase j) x a
    suffices h0 : L - R = 0 from sub_eq_zero.mp h0
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (L - R) (T.image x)
    · -- Show `(L - R).eval z = 0` for all `z ∈ T.image x`
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.eval_sub, sub_eq_zero]
      let a' : ι → F := fun i => a i - x i / (x k - x i)
      have hL : L.eval (x k) = -x k * (Qpoly (T.erase k) x a').eval (x k) :=
        Qpoly_eval_mem hk hx a
      have hprod0 : (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))).eval (x k) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hk (by simp)
      have hR : R.eval (x k) = - (x k * (Qpoly (T.erase k) x a).eval (x k) +
          ∑ j ∈ T.erase k, x j * (Qpoly (T.erase j) x a).eval (x k)) := by
        dsimp only [R]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, hprod0, mul_zero, zero_sub, Polynomial.eval_finsetSum]
        congr 1
        rw [← Finset.add_sum_erase _ _ hk]
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
      have hnotk : ∀ i ∈ T.erase k, x k ≠ x i := fun i hi h =>
        (Finset.mem_erase.mp hi).1 (hx (Finset.mem_of_mem_erase hi) hk h.symm)
      have hQk : (Qpoly (T.erase k) x a).eval (x k) =
          (∏ i ∈ T.erase k, (x k - x i)) * detSD (T.erase k) x a' :=
        Qpoly_eval_not_mem a hnotk
      have hQj : ∀ j ∈ T.erase k, (Qpoly (T.erase j) x a).eval (x k) =
          -x k * (Qpoly ((T.erase k).erase j) x a').eval (x k) := fun j hj => by
        have hkj : k ∈ T.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hk⟩
        have hxj : Set.InjOn x (T.erase j) := hx.mono (Finset.erase_subset j T)
        rw [Qpoly_eval_mem hkj hxj a, Finset.erase_right_comm]
      have hIH := congr_arg (Polynomial.eval (x k))
        (ih (T.erase k) (by rw [Finset.card_erase_of_mem hk, hT]; omega) (hx.mono (Finset.erase_subset k T)) a')
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_X, Polynomial.eval_finsetSum] at hIH
      rw [hL, hR, hQk, hIH]
      have hsum_eq : ∑ j ∈ T.erase k, x j * (Qpoly (T.erase j) x a).eval (x k) =
          -x k * ∑ j ∈ T.erase k, x j * (Qpoly ((T.erase k).erase j) x a').eval (x k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => by rw [hQj j hj]; ring
      rw [hsum_eq]; ring
    · -- Show `(L - R).natDegree < (T.image x).card = m + 1`
      rw [Finset.card_image_of_injOn hx, hT]
      have hdegL : L.natDegree ≤ m + 1 := hT ▸ Qpoly_natDegree_le T x a
      have hdegP : (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))).natDegree ≤ m + 1 :=
        (Polynomial.natDegree_prod_le _ _).trans (by
          calc (∑ i ∈ T, (Polynomial.X - Polynomial.C (x i)).natDegree)
              ≤ ∑ _ ∈ T, 1 := Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (x i)).natDegree)
                fun i _ => (Polynomial.natDegree_X_sub_C (x i)).le
            _ = m + 1 := by simp [hT])
      have hdegS : (∑ j ∈ T, Polynomial.C (x j) * Qpoly (T.erase j) x a).natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun j hj => (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
        have hcj : (T.erase j).card = m := by rw [Finset.card_erase_of_mem hj, hT]; omega
        exact hcj ▸ Qpoly_natDegree_le (T.erase j) x a
      have hdegR : R.natDegree ≤ m + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hdegP) (hdegS.trans (Nat.le_succ m)))
      have hdegLR : (L - R).natDegree ≤ m + 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le hdegL hdegR)
      have hcoeff_top : (L - R).coeff (m + 1) = 0 := by
        rw [Polynomial.coeff_sub]
        have hLc : L.coeff (m + 1) = detSD T x a := hT ▸ Qpoly_coeff_card T x a
        have hSc : (∑ j ∈ T, Polynomial.C (x j) * Qpoly (T.erase j) x a).coeff (m + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegS)
        have hPc : (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))).coeff (m + 1) = 1 := by
          have hmonic : (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)
          have hdeg_eq : (∏ i ∈ T, (Polynomial.X - Polynomial.C (x i))).natDegree = m + 1 := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))]
            simp [hT]
          rw [← hdeg_eq]; exact hmonic.leadingCoeff
        dsimp only [R]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hPc, mul_one, hSc, sub_zero, hLc, sub_self]
      by_contra hge
      push Not at hge
      have heq : (L - R).natDegree = m + 1 := le_antisymm hdegLR hge
      have hne0 : L - R ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at heq; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hne0 (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff_top)

/-- The polynomial `P_S(z) = (∏_{j ∈ T} (z - x_j)) * detSD(insert k T, x[k↦z], a[k↦c])`. -/
def Ppoly {F ι : Type*} [Field F] [DecidableEq ι] (T : Finset ι) (x a : ι → F) (c : F) : Polynomial F :=
  Polynomial.C ((Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det)⁻¹ *
    (Matrix.of fun i r : Fin (T.card + 1) =>
      if hi : i.val < T.card then
        Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ r.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (r.val : F)))
      else Polynomial.X ^ r.val * Polynomial.C (c + (r.val : F))).det

lemma Ppoly_natDegree_le {F ι : Type*} [Field F] [DecidableEq ι] (T : Finset ι) (x a : ι → F) (c : F) :
    (Ppoly T x a c).natDegree ≤ T.card := by
  unfold Ppoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Matrix.det_succ_row _ (Fin.last T.card)]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r _ => ?_⟩
  have h1 : ((-1 : Polynomial F) ^ ((Fin.last T.card : Fin (T.card + 1)).val + r.val)).natDegree = 0 := by
    rw [show (-1 : Polynomial F) ^ ((Fin.last T.card : Fin (T.card + 1)).val + r.val) =
      Polynomial.C ((-1 : F) ^ ((Fin.last T.card : Fin (T.card + 1)).val + r.val)) by simp]
    exact Polynomial.natDegree_C _
  have h2 : ((Matrix.of fun i j : Fin (T.card + 1) =>
        if hi : i.val < T.card then
          Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ j.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (j.val : F)))
        else Polynomial.X ^ j.val * Polynomial.C (c + (j.val : F))) (Fin.last T.card) r).natDegree ≤ r.val := by
    simp only [Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_pow_le r.val)
  have h3 : ((Matrix.of fun i j : Fin (T.card + 1) =>
        if hi : i.val < T.card then
          Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ j.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (j.val : F)))
        else Polynomial.X ^ j.val * Polynomial.C (c + (j.val : F))).submatrix (Fin.last T.card).succAbove r.succAbove).det.natDegree = 0 := by
    have hconst : ((Matrix.of fun i j : Fin (T.card + 1) =>
          if hi : i.val < T.card then
            Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ j.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (j.val : F)))
          else Polynomial.X ^ j.val * Polynomial.C (c + (j.val : F))).submatrix (Fin.last T.card).succAbove r.succAbove) =
        Polynomial.C.mapMatrix (Matrix.of fun i j : Fin T.card =>
          (x (T.equivFin.symm i)) ^ (r.succAbove j).val * (a (T.equivFin.symm i) + ((r.succAbove j).val : F))) := by
      apply Matrix.ext; intro i j
      simp [Matrix.submatrix_apply, Fin.succAbove_last, i.isLt]
    rw [hconst, ← RingHom.map_det, Polynomial.natDegree_C]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [h3, add_zero]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [h1, zero_add]
  exact h2.trans (Nat.le_of_lt_succ r.isLt)

lemma Ppoly_coeff_card {F ι : Type*} [Field F] [DecidableEq ι] (T : Finset ι) (x a : ι → F) (c : F) :
    (Ppoly T x a c).coeff T.card = (c + (T.card : F)) * detSD T x a := by
  unfold Ppoly detSD
  rw [Polynomial.coeff_C_mul, Matrix.det_succ_row _ (Fin.last T.card), Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Fin.last T.card)]
  · have hconst : ((Matrix.of fun i j : Fin (T.card + 1) =>
          if hi : i.val < T.card then
            Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ j.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (j.val : F)))
          else Polynomial.X ^ j.val * Polynomial.C (c + (j.val : F))).submatrix (Fin.last T.card).succAbove (Fin.last T.card).succAbove) =
        Polynomial.C.mapMatrix (Matrix.of fun i j : Fin T.card =>
          (x (T.equivFin.symm i)) ^ j.val * (a (T.equivFin.symm i) + (j.val : F))) := by
      apply Matrix.ext; intro i j
      simp [Matrix.submatrix_apply, Fin.succAbove_last, i.isLt]
    rw [hconst, ← RingHom.map_det]
    simp only [Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
    have heven : (-1 : Polynomial F) ^ (T.card + T.card) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [heven, one_mul, mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ T.card),
        Polynomial.coeff_C_mul_X_pow, if_pos rfl, div_eq_inv_mul]
    ring
  · intro r _ hr
    have hrlt : r.val < T.card := by have := r.isLt; have : r.val ≠ T.card := fun h => hr (Fin.ext h); omega
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hconst : ((Matrix.of fun i j : Fin (T.card + 1) =>
          if hi : i.val < T.card then
            Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ j.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (j.val : F)))
          else Polynomial.X ^ j.val * Polynomial.C (c + (j.val : F))).submatrix (Fin.last T.card).succAbove r.succAbove) =
        Polynomial.C.mapMatrix (Matrix.of fun i j : Fin T.card =>
          (x (T.equivFin.symm i)) ^ (r.succAbove j).val * (a (T.equivFin.symm i) + ((r.succAbove j).val : F))) := by
      apply Matrix.ext; intro i j; simp [Matrix.submatrix_apply, Fin.succAbove_last, i.isLt]
    rw [hconst, ← RingHom.map_det]
    simp only [Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
    refine (Polynomial.natDegree_mul_C_le _ _).trans_lt ?_
    refine (Polynomial.natDegree_mul_le).trans_lt ?_
    have h1 : ((-1 : Polynomial F) ^ (T.card + r.val)).natDegree = 0 := by
      rw [show (-1 : Polynomial F) ^ (T.card + r.val) = Polynomial.C ((-1 : F) ^ (T.card + r.val)) by simp]
      exact Polynomial.natDegree_C _
    rw [h1, zero_add]
    exact ((Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_pow_le r.val)).trans_lt hrlt
  · intro hn; exact absurd (Finset.mem_univ _) hn

lemma Ppoly_eval_not_mem {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {k : ι} (hk : k ∉ T) {x : ι → F} (hx : Set.InjOn x ((insert k T : Finset ι) : Set ι)) (a : ι → F) :
    (Ppoly T x a (a k)).eval (x k) = (∏ j ∈ T, (x k - x j)) * detSD (insert k T) x a := by
  have hcard : (insert k T).card = T.card + 1 := Finset.card_insert_of_notMem hk
  let e : Fin (insert k T).card ≃ (insert k T : Finset ι) := (finCongr hcard).trans (insertEquiv hk)
  rw [detSD_eq_of_equiv hx a e]
  unfold Ppoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_det]
  have hnum : ((Polynomial.evalRingHom (x k)).mapMatrix (Matrix.of fun i r : Fin (T.card + 1) =>
        if hi : i.val < T.card then
          Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ r.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (r.val : F)))
        else Polynomial.X ^ r.val * Polynomial.C (a k + (r.val : F)))).det =
      (Matrix.of fun i r : Fin (insert k T).card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det := by
    let M : Matrix (Fin (T.card + 1)) (Fin (T.card + 1)) F :=
      Matrix.of fun i r => (x (insertEquiv hk i)) ^ r.val * (a (insertEquiv hk i) + (r.val : F))
    have hL : (Polynomial.evalRingHom (x k)).mapMatrix (Matrix.of fun i r : Fin (T.card + 1) =>
          if hi : i.val < T.card then
            Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ r.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (r.val : F)))
          else Polynomial.X ^ r.val * Polynomial.C (a k + (r.val : F))) = M := by
      apply Matrix.ext; intro i r
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
        M, insertEquiv, Equiv.coe_fn_mk]
      split_ifs <;> simp
    have hR : (Matrix.of fun i r : Fin (insert k T).card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))) =
        M.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [M, e]
    rw [hL, hR, det_submatrix_finCongr]
  have hden : (Matrix.vandermonde fun i : Fin (insert k T).card => x (e i)).det =
      (∏ j ∈ T, (x k - x j)) * (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det := by
    let V : Matrix (Fin (T.card + 1)) (Fin (T.card + 1)) F :=
      Matrix.vandermonde fun i => x (insertEquiv hk i)
    have hsub : (Matrix.vandermonde fun i : Fin (insert k T).card => x (e i)) =
        V.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [V, Matrix.vandermonde_apply, e]
    rw [hsub, det_submatrix_finCongr, det_vandermonde_insert hk x]
  have hprod_ne : (∏ j ∈ T, (x k - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => hk (hx (Finset.mem_coe.mpr (Finset.mem_insert_self k T))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) h ▸ hj))
  rw [hnum, hden, div_eq_inv_mul, mul_inv]
  let Vdet := (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det
  let Ndet := (Matrix.of fun i r : Fin (insert k T).card => (x (e i)) ^ r.val * (a (e i) + (r.val : F))).det
  change Vdet⁻¹ * Ndet = (∏ j ∈ T, (x k - x j)) * (((∏ j ∈ T, (x k - x j))⁻¹ * Vdet⁻¹) * Ndet)
  calc Vdet⁻¹ * Ndet
      = ((∏ j ∈ T, (x k - x j)) * (∏ j ∈ T, (x k - x j))⁻¹) * (Vdet⁻¹ * Ndet) := by
        rw [mul_inv_cancel₀ hprod_ne, one_mul]
    _ = (∏ j ∈ T, (x k - x j)) * (((∏ j ∈ T, (x k - x j))⁻¹ * Vdet⁻¹) * Ndet) := by ring

lemma Ppoly_eval_mem {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {l : ι} (hl : l ∈ T) {x : ι → F} (hx : Set.InjOn x T) (a : ι → F) (c : F) :
    (Ppoly T x a c).eval (x l) =
      (a l - c) * x l * (Qpoly (T.erase l) x (fun i => a i - x i / (x l - x i))).eval (x l) := by
  let T' := T.erase l
  have hl' : l ∉ T' := Finset.notMem_erase l T
  have hT : T = insert l T' := (Finset.insert_erase hl).symm
  have hcard : T.card = T'.card + 1 := by rw [hT, Finset.card_insert_of_notMem hl']
  -- Reorder rows of `T` so `l` is at row `T'.card` (right before the extra row `Fin.last T.card`)!
  let σT : Equiv.Perm (Fin T.card) :=
    T.equivFin.symm.trans ((Equiv.subtypeEquivRight (fun s => by rw [hT])).trans ((insertEquiv hl').symm.trans (finCongr hcard.symm)))
  unfold Ppoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_det]
  -- Reindex the `T` rows in both numerator and denominator by `σT`!
  let σBig : Equiv.Perm (Fin (T.card + 1)) :=
    { toFun := fun i => if hi : i.val < T.card then (σT ⟨i.val, hi⟩).castSucc else Fin.last T.card
      invFun := fun i => if hi : i.val < T.card then (σT.symm ⟨i.val, hi⟩).castSucc else Fin.last T.card
      left_inv := fun i => by
        by_cases hi : i.val < T.card
        · simp [dif_pos hi]
        · have hil : i = Fin.last T.card := Fin.ext (by simp only [Fin.val_last]; omega)
          simp [hil]
      right_inv := fun i => by
        by_cases hi : i.val < T.card
        · simp [dif_pos hi]
        · have hil : i = Fin.last T.card := Fin.ext (by simp only [Fin.val_last]; omega)
          simp [hil] }
  have hsgn_eq : Equiv.Perm.sign σBig = Equiv.Perm.sign σT := by
    let p : Fin (T.card + 1) → Prop := fun j => j.val < T.card
    let emb : Fin T.card ≃ Subtype p :=
      { toFun := fun i => ⟨i.castSucc, i.isLt⟩
        invFun := fun i => ⟨i.1.val, i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomm : σBig = Equiv.Perm.extendDomain σT emb := by
      apply Equiv.ext; intro i
      by_cases hi : i.val < T.card
      · have heq : σBig i = (σT ⟨i.val, hi⟩).castSucc := by simp [σBig, hi]
        have hmem : i = emb ⟨i.val, hi⟩ := rfl
        rw [heq]; conv_rhs => rw [hmem]
        rw [Equiv.Perm.extendDomain_apply_image]; rfl
      · have heq : σBig i = Fin.last T.card := by simp [σBig, hi]
        have hil : i = Fin.last T.card := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [heq, ← hil]
        exact (Equiv.Perm.extendDomain_apply_not_subtype σT emb (b := i) hi).symm
    rw [hcomm, Equiv.Perm.sign_extendDomain]
  let M : Matrix (Fin (T.card + 1)) (Fin (T.card + 1)) F :=
    (Polynomial.evalRingHom (x l)).mapMatrix (Matrix.of fun i r : Fin (T.card + 1) =>
      if hi : i.val < T.card then
        Polynomial.C ((x (T.equivFin.symm ⟨i.val, hi⟩)) ^ r.val * (a (T.equivFin.symm ⟨i.val, hi⟩) + (r.val : F)))
      else Polynomial.X ^ r.val * Polynomial.C (c + (r.val : F)))
  have hM_perm : (M.submatrix σBig.symm id).det = (Equiv.Perm.sign σBig.symm : F) * M.det := by
    rw [Matrix.det_permute]
  have hV_perm : ((Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).submatrix σT.symm id).det =
      (Equiv.Perm.sign σT.symm : F) * (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det := by
    rw [Matrix.det_permute]
  have hsgn_symm_T : Equiv.Perm.sign σT.symm = Equiv.Perm.sign σT := Equiv.Perm.sign_inv σT
  have hsgn_symm_B : Equiv.Perm.sign σBig.symm = Equiv.Perm.sign σBig := Equiv.Perm.sign_inv σBig
  have hratio : (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det⁻¹ * M.det =
      ((Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).submatrix σT.symm id).det⁻¹ *
        (M.submatrix σBig.symm id).det := by
    rw [hM_perm, hV_perm, hsgn_symm_T, hsgn_symm_B, hsgn_eq, mul_inv]
    have hsgn_ne' : ((Equiv.Perm.sign σT : ℤ) : F) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σT) with h | h <;> simp [h]
    calc _ = ((Equiv.Perm.sign σT : F)⁻¹ * (Equiv.Perm.sign σT : F)) *
            ((Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det⁻¹ * M.det) := by
          rw [inv_mul_cancel₀ hsgn_ne', one_mul]
      _ = _ := by ring
  change (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det⁻¹ * M.det = _
  rw [hratio]
  -- Now row `i < T'.card` has `T'.equivFin.symm i`, row `T'.card` has `l`, row `T.card` has `(x l)^r * (c + r)`!
  have hσ_val : ∀ i : Fin T.card, (T.equivFin.symm (σT.symm i)).1 = (insertEquiv hl' (finCongr hcard i)).1 := by
    intro i; simp [σT]
  -- Compute Vandermonde denominator!
  have hV_val : ((Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).submatrix σT.symm id).det =
      (∏ t ∈ T', (x l - x t)) * (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det := by
    let V' : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
      Matrix.vandermonde fun i => x (insertEquiv hl' i)
    have hsub : (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).submatrix σT.symm id =
        V'.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i r; simp [V', Matrix.vandermonde_apply, hσ_val]
    rw [hsub, det_submatrix_finCongr, det_vandermonde_insert hl' x]
  -- Subtract row `⟨T'.card, _⟩` (which is `(x l)^r (a l + r)`) from the last row `Fin.last T.card` (`(x l)^r (c + r)`),
  -- turning the last row into `(c - a l) * (x l)^r`!
  let M' := M.submatrix σBig.symm id
  let rowL : Fin (T.card + 1) := ⟨T'.card, by omega⟩
  have hrowL_ne : Fin.last T.card ≠ rowL := by intro h; have := congr_arg Fin.val h; simp [rowL] at this; omega
  have hM'_sub : M'.det = (M'.updateRow (Fin.last T.card) (M' (Fin.last T.card) + (-1 : F) • M' rowL)).det :=
    (Matrix.det_updateRow_add_smul_self M' hrowL_ne (-1 : F)).symm
  have hM'_last : M'.updateRow (Fin.last T.card) (M' (Fin.last T.card) + (-1 : F) • M' rowL) =
      Matrix.of fun i r : Fin (T.card + 1) =>
        if hi : i.val < T.card then
          (x (insertEquiv hl' (finCongr hcard ⟨i.val, hi⟩))) ^ r.val *
            (a (insertEquiv hl' (finCongr hcard ⟨i.val, hi⟩)) + (r.val : F))
        else (c - a l) * (x l) ^ r.val := by
    apply Matrix.ext; intro i r
    by_cases hi : i.val < T.card
    · have hne : i ≠ Fin.last T.card := fun h => by rw [h] at hi; simp at hi
      simp only [Matrix.updateRow_ne hne, Matrix.of_apply, dif_pos hi, M', Matrix.submatrix_apply, id_eq]
      have hσi : (σBig.symm i).val < T.card := by simp [σBig, hi]
      have hσ_eq : (⟨(σBig.symm i).val, hσi⟩ : Fin T.card) = σT.symm ⟨i.val, hi⟩ := by
        apply Fin.ext; simp [σBig, hi]
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, dif_pos hσi, hσ_eq,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, hσ_val]
    · have hil : i = Fin.last T.card := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hil
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Fin.val_last, lt_irrefl, ↓reduceDIte]
      have h1 : M' (Fin.last T.card) r = (x l) ^ r.val * (c + (r.val : F)) := by
        simp [M', σBig, M]
      have h2 : M' rowL r = (x l) ^ r.val * (a l + (r.val : F)) := by
        have hlt : rowL.val < T.card := by dsimp [rowL]; omega
        have hσi : (σBig.symm rowL).val < T.card := by simp [σBig, hlt]
        have hσ_eq : (⟨(σBig.symm rowL).val, hσi⟩ : Fin T.card) = σT.symm ⟨rowL.val, hlt⟩ := by
          apply Fin.ext; simp [σBig, hlt]
        simp only [M', Matrix.submatrix_apply, id_eq, M, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.of_apply, dif_pos hσi, hσ_eq, Polynomial.coe_evalRingHom, Polynomial.eval_C, hσ_val]
        have hins : (insertEquiv hl' (finCongr hcard ⟨rowL.val, hlt⟩)).1 = l := by
          simp [insertEquiv, rowL]
        rw [hins]
      rw [h1, h2]; ring
  -- Apply `det_lastRow_geom` ONCE (eliminates last row `(c - a l) * (x l)^r`)!
  have hstep1 : M'.det = (-1 : F) ^ T.card * (c - a l) *
      (Matrix.of fun i s : Fin (T'.card + 1) =>
        if hi : i.val < T'.card then
          (x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ s.succ.val * (a (T'.equivFin.symm ⟨i.val, hi⟩) + (s.succ.val : F)) -
            x l * ((x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ s.castSucc.val * (a (T'.equivFin.symm ⟨i.val, hi⟩) + (s.castSucc.val : F)))
        else x l * (x l) ^ s.val).det := by
    rw [hM'_sub, hM'_last, det_lastRow_geom (B := fun i r =>
      (x (insertEquiv hl' (finCongr hcard i))) ^ r.val * (a (insertEquiv hl' (finCongr hcard i)) + (r.val : F)))]
    congr 1
    let N : Matrix (Fin (T'.card + 1)) (Fin (T'.card + 1)) F :=
      Matrix.of fun i s =>
        if hi : i.val < T'.card then
          (x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ s.succ.val * (a (T'.equivFin.symm ⟨i.val, hi⟩) + (s.succ.val : F)) -
            x l * ((x (T'.equivFin.symm ⟨i.val, hi⟩)) ^ s.castSucc.val * (a (T'.equivFin.symm ⟨i.val, hi⟩) + (s.castSucc.val : F)))
        else x l * (x l) ^ s.val
    have hsub : (Matrix.of fun i s : Fin T.card =>
          (x (insertEquiv hl' (finCongr hcard i))) ^ s.succ.val * (a (insertEquiv hl' (finCongr hcard i)) + (s.succ.val : F)) -
            x l * ((x (insertEquiv hl' (finCongr hcard i))) ^ s.castSucc.val * (a (insertEquiv hl' (finCongr hcard i)) + (s.castSucc.val : F)))) =
        N.submatrix (finCongr hcard) (finCongr hcard) := by
      apply Matrix.ext; intro i s
      simp only [Matrix.of_apply, Matrix.submatrix_apply, N, finCongr_apply]
      by_cases hi : i.val < T'.card
      · simp [insertEquiv, hi]
      · simp only [insertEquiv, Equiv.coe_fn_mk, Fin.val_cast, dif_neg hi, Fin.val_succ, Fin.val_castSucc,
          pow_succ, Nat.cast_add, Nat.cast_one]
        ring
    rw [hsub, det_submatrix_finCongr]
  -- Apply `det_lastRow_geom` a SECOND time (eliminates row `l`, which is now `x l * (x l)^s`)!!
  rw [hstep1, det_lastRow_geom (B := fun i s =>
      (x (T'.equivFin.symm i)) ^ s.succ.val * (a (T'.equivFin.symm i) + (s.succ.val : F)) -
        x l * ((x (T'.equivFin.symm i)) ^ s.castSucc.val * (a (T'.equivFin.symm i) + (s.castSucc.val : F)))), hV_val]
  have hsub2 : (Matrix.of fun i s : Fin T'.card =>
        ((x (T'.equivFin.symm i)) ^ s.succ.succ.val * (a (T'.equivFin.symm i) + (s.succ.succ.val : F)) -
          x l * ((x (T'.equivFin.symm i)) ^ s.succ.castSucc.val * (a (T'.equivFin.symm i) + (s.succ.castSucc.val : F)))) -
        x l * ((x (T'.equivFin.symm i)) ^ s.castSucc.succ.val * (a (T'.equivFin.symm i) + (s.castSucc.succ.val : F)) -
          x l * ((x (T'.equivFin.symm i)) ^ s.castSucc.castSucc.val * (a (T'.equivFin.symm i) + (s.castSucc.castSucc.val : F))))) =
      Matrix.of fun i s : Fin T'.card =>
        (x l - x (T'.equivFin.symm i)) *
          ((Polynomial.evalRingHom (x l)).mapMatrix (Matrix.of fun i s : Fin T'.card =>
            Polynomial.C ((x (T'.equivFin.symm i)) ^ s.val) *
              (Polynomial.C ((a (T'.equivFin.symm i) - x (T'.equivFin.symm i) / (x l - x (T'.equivFin.symm i))) + (s.val : F)) *
                (Polynomial.X - Polynomial.C (x (T'.equivFin.symm i))) - Polynomial.C (x (T'.equivFin.symm i)))) i s) := by
    apply Matrix.ext; intro i s
    have hne : x l - x (T'.equivFin.symm i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hl' (hx hl (Finset.mem_of_mem_erase (T'.equivFin.symm i).2) h ▸ (T'.equivFin.symm i).2))
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Fin.val_succ, Fin.val_castSucc, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hne]; ring
  rw [hsub2, Matrix.det_mul_column]
  have hprod : (∏ i : Fin T'.card, (x l - x (T'.equivFin.symm i))) = ∏ t ∈ T', (x l - x t) := by
    rw [← Finset.prod_attach T']
    exact Fintype.prod_equiv T'.equivFin.symm _ _ fun i => rfl
  rw [hprod]
  have hprod_ne : (∏ t ∈ T', (x l - x t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht =>
      sub_ne_zero.mpr (fun h => hl' (hx hl (Finset.mem_of_mem_erase ht) h ▸ ht))
  have hsign : (-1 : F) ^ T.card * (-1 : F) ^ T'.card = -1 := by
    rw [hcard, pow_succ, mul_right_comm, ← mul_pow]; norm_num
  unfold Qpoly; dsimp only
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_det, mul_inv]
  let D := ((Polynomial.evalRingHom (x l)).mapMatrix (Matrix.of fun i s : Fin T'.card =>
    Polynomial.C ((x (T'.equivFin.symm i)) ^ s.val) *
      (Polynomial.C ((a (T'.equivFin.symm i) - x (T'.equivFin.symm i) / (x l - x (T'.equivFin.symm i))) + (s.val : F)) *
        (Polynomial.X - Polynomial.C (x (T'.equivFin.symm i))) - Polynomial.C (x (T'.equivFin.symm i))))).det
  let V := (Matrix.vandermonde fun i : Fin T'.card => x (T'.equivFin.symm i)).det
  change ((∏ t ∈ T', (x l - x t))⁻¹ * V⁻¹) *
      ((-1 : F) ^ T.card * (c - a l) * ((-1 : F) ^ T'.card * x l * ((∏ t ∈ T', (x l - x t)) * D))) =
      (a l - c) * x l * (V⁻¹ * D)
  calc ((∏ t ∈ T', (x l - x t))⁻¹ * V⁻¹) *
        ((-1 : F) ^ T.card * (c - a l) * ((-1 : F) ^ T'.card * x l * ((∏ t ∈ T', (x l - x t)) * D)))
      = ((-1 : F) ^ T.card * (-1 : F) ^ T'.card) * (c - a l) * x l *
          ((∏ t ∈ T', (x l - x t))⁻¹ * (∏ t ∈ T', (x l - x t))) * (V⁻¹ * D) := by ring
    _ = (a l - c) * x l * (V⁻¹ * D) := by rw [hsign, inv_mul_cancel₀ hprod_ne]; ring

/-- T2b: The step identity connecting `detSD (insert k T)` to `detSD T` and `detSD (insert k (T.erase j))`! -/
theorem T2b_identity {F ι : Type*} [Field F] [DecidableEq ι]
    {T : Finset ι} {k : ι} (hk : k ∉ T) {x : ι → F} (hx : Set.InjOn x ((insert k T : Finset ι) : Set ι)) (a : ι → F) :
    detSD (insert k T) x a =
      (a k + (T.card : F)) * detSD T x a +
        ∑ j ∈ T, (x j / (x k - x j)) * (detSD T x a - detSD (insert k (T.erase j)) x a) := by
  have hxT : Set.InjOn x (T : Set ι) := hx.mono (Finset.coe_subset.mpr (Finset.subset_insert k T))
  let c : F := a k
  let L : Polynomial F := Ppoly T x a c
  let R : Polynomial F :=
    Polynomial.C ((c + (T.card : F)) * detSD T x a) * (∏ j ∈ T, (Polynomial.X - Polynomial.C (x j))) +
      ∑ j ∈ T, Polynomial.C (x j) *
        (Polynomial.C (detSD T x a) * (∏ i ∈ T.erase j, (Polynomial.X - Polynomial.C (x i))) - Ppoly (T.erase j) x a c)
  have hLR : L = R := by
    by_cases hT0 : T.card = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      subst hTe
      dsimp only [L, R]
      rw [detSD_empty]; unfold Ppoly
      have : IsEmpty (Fin (∅ : Finset ι).card) := by rw [Finset.card_empty]; infer_instance
      rw [Matrix.det_isEmpty]
      simp; rfl
    · suffices h0 : L - R = 0 from sub_eq_zero.mp h0
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (L - R) (T.image x)
      · intro z hz
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
        rw [Polynomial.eval_sub, sub_eq_zero]
        let a' : ι → F := fun i => a i - x i / (x l - x i)
        have hL : L.eval (x l) = (a l - c) * x l * (Qpoly (T.erase l) x a').eval (x l) :=
          Ppoly_eval_mem hl hxT a c
        have hprod0 : (∏ j ∈ T, (Polynomial.X - Polynomial.C (x j))).eval (x l) = 0 := by
          rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hl (by simp)
        have hR : R.eval (x l) =
            x l * (detSD T x a * (∏ i ∈ T.erase l, (x l - x i)) - (Ppoly (T.erase l) x a c).eval (x l)) +
            ∑ j ∈ T.erase l, x j * (- (Ppoly (T.erase j) x a c).eval (x l)) := by
          dsimp only [R]
          rw [Polynomial.eval_add, Polynomial.eval_mul, hprod0, mul_zero, zero_add, Polynomial.eval_finsetSum,
              ← Finset.add_sum_erase _ _ hl]
          congr 1
          · simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_prod]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hlj : l ∈ T.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hl⟩
            have hp0 : (∏ i ∈ T.erase j, (Polynomial.X - Polynomial.C (x i))).eval (x l) = 0 := by
              rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hlj (by simp)
            simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, hp0]
        have hPl : (Ppoly (T.erase l) x a c).eval (x l) =
            (∏ i ∈ T.erase l, (x l - x i)) * detSD T x (Function.update a l c) := by
          have hx_ins : Set.InjOn x ((insert l (T.erase l) : Finset ι) : Set ι) := by
            rw [Finset.insert_erase hl]; exact hxT
          have h1 := Ppoly_eval_not_mem (Finset.notMem_erase l T) hx_ins (Function.update a l c)
          rw [Finset.insert_erase hl, Function.update_self] at h1
          have hPeq : Ppoly (T.erase l) x a c = Ppoly (T.erase l) x (Function.update a l c) c := by
            unfold Ppoly; congr 1; congr 1; apply Matrix.ext; intro i r
            simp only [Matrix.of_apply]
            split_ifs with hi
            · have hne : ((T.erase l).equivFin.symm ⟨i.val, hi⟩).1 ≠ l :=
                (Finset.mem_erase.mp ((T.erase l).equivFin.symm ⟨i.val, hi⟩).2).1
              simp [Function.update_of_ne hne]
            · rfl
          rw [hPeq, h1]
        have hPj : ∀ j ∈ T.erase l, (Ppoly (T.erase j) x a c).eval (x l) =
            (a l - c) * x l * (Qpoly ((T.erase l).erase j) x a').eval (x l) := fun j hj => by
          have hlj : l ∈ T.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hl⟩
          rw [Ppoly_eval_mem hlj (hxT.mono (Finset.coe_subset.mpr (Finset.erase_subset j T))) a c, Finset.erase_right_comm]
        have hdiff := detSD_row_diff hl hxT a c
        have hT2a := congr_arg (Polynomial.eval (x l))
          (T2a_poly (T.erase l).card (T.erase l) rfl (hxT.mono (Finset.coe_subset.mpr (Finset.erase_subset l T))) a')
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_X, Polynomial.eval_finsetSum] at hT2a
        rw [hL, hR, hPl, hT2a]
        have hsum_eq : ∑ j ∈ T.erase l, x j * -(Ppoly (T.erase j) x a c).eval (x l) =
            -((a l - c) * x l * ∑ j ∈ T.erase l, x j * (Qpoly ((T.erase l).erase j) x a').eval (x l)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => by rw [hPj j hj]; ring
        rw [hsum_eq]
        have hfirst : detSD T x a * (∏ i ∈ T.erase l, (x l - x i)) -
              (∏ i ∈ T.erase l, (x l - x i)) * detSD T x (Function.update a l c) =
            (a l - c) * (∏ i ∈ T.erase l, (x l - x i)) * detSD (T.erase l) x a' := by
          calc _ = (∏ i ∈ T.erase l, (x l - x i)) * (detSD T x a - detSD T x (Function.update a l c)) := by ring
            _ = (∏ i ∈ T.erase l, (x l - x i)) * ((a l - c) * detSD (T.erase l) x a') := by rw [hdiff]
            _ = _ := by ring
        rw [hfirst]; ring
      · rw [Finset.card_image_of_injOn hxT]
        have hdegL : L.natDegree ≤ T.card := Ppoly_natDegree_le T x a c
        have hdegP : (∏ j ∈ T, (Polynomial.X - Polynomial.C (x j))).natDegree ≤ T.card :=
          (Polynomial.natDegree_prod_le _ _).trans (by
            calc ∑ j ∈ T, (Polynomial.X - Polynomial.C (x j)).natDegree
                ≤ ∑ _ ∈ T, 1 := Finset.sum_le_sum (f := fun j => (Polynomial.X - Polynomial.C (x j)).natDegree)
                  fun j _ => (Polynomial.natDegree_X_sub_C _).le
              _ = T.card := by simp)
        have hdegS : (∑ j ∈ T, Polynomial.C (x j) *
            (Polynomial.C (detSD T x a) * (∏ i ∈ T.erase j, (Polynomial.X - Polynomial.C (x i))) -
              Ppoly (T.erase j) x a c)).natDegree ≤ T.card - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun j hj => (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
          have hcj : (T.erase j).card = T.card - 1 := Finset.card_erase_of_mem hj
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hcj ▸ Ppoly_natDegree_le (T.erase j) x a c))
          refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
          calc ∑ i ∈ T.erase j, (Polynomial.X - Polynomial.C (x i)).natDegree
              ≤ ∑ _ ∈ T.erase j, 1 := Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (x i)).natDegree)
                fun i _ => (Polynomial.natDegree_X_sub_C _).le
            _ = T.card - 1 := by simp [hcj]
        have hdegR : R.natDegree ≤ T.card :=
          (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hdegP) (hdegS.trans (Nat.sub_le _ _)))
        have hdegLR : (L - R).natDegree ≤ T.card := (Polynomial.natDegree_sub_le _ _).trans (max_le hdegL hdegR)
        have hcoeff_top : (L - R).coeff T.card = 0 := by
          rw [Polynomial.coeff_sub]
          have hLc : L.coeff T.card = (c + (T.card : F)) * detSD T x a := Ppoly_coeff_card T x a c
          have hSc : (∑ j ∈ T, Polynomial.C (x j) *
              (Polynomial.C (detSD T x a) * (∏ i ∈ T.erase j, (Polynomial.X - Polynomial.C (x i))) -
                Ppoly (T.erase j) x a c)).coeff T.card = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegS (Nat.sub_lt (Nat.pos_of_ne_zero hT0) Nat.one_pos))
          have hPc : (∏ j ∈ T, (Polynomial.X - Polynomial.C (x j))).coeff T.card = 1 := by
            have hmonic : (∏ j ∈ T, (Polynomial.X - Polynomial.C (x j))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)
            have hdeg_eq : (∏ j ∈ T, (Polynomial.X - Polynomial.C (x j))).natDegree = T.card := by
              rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (x j))]
              simp
            rw [← hdeg_eq]; exact hmonic.leadingCoeff
          dsimp only [R]
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hPc, mul_one, hSc, add_zero, hLc, sub_self]
        by_contra hge
        push Not at hge
        have heq : (L - R).natDegree = T.card := le_antisymm hdegLR hge
        have hne0 : L - R ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at heq; exact hT0 heq.symm
        exact Polynomial.leadingCoeff_ne_zero.mpr hne0 (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff_top)
  -- Evaluate `L = R` at `x k` and divide by `∏ j ∈ T, (x k - x j) ≠ 0`!
  have heval := congr_arg (Polynomial.eval (x k)) hLR
  have hprod_ne : (∏ j ∈ T, (x k - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => hk (hx (Finset.mem_coe.mpr (Finset.mem_insert_self k T))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) h ▸ hj))
  apply mul_left_cancel₀ hprod_ne
  rw [← Ppoly_eval_not_mem hk hx a]
  change L.eval (x k) = _
  rw [heval]
  dsimp only [R]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_finsetSum, mul_add, Finset.mul_sum]
  congr 1
  · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hkj : k ∉ T.erase j := fun h => hk (Finset.mem_of_mem_erase h)
    have hxj : Set.InjOn x ((insert k (T.erase j) : Finset ι) : Set ι) :=
      hx.mono (Finset.coe_subset.mpr (Finset.insert_subset_insert k (Finset.erase_subset j T)))
    have hPj := Ppoly_eval_not_mem hkj hxj a
    have hne : x k - x j ≠ 0 :=
      sub_ne_zero.mpr (fun h => hk (hx (Finset.mem_coe.mpr (Finset.mem_insert_self k T))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) h ▸ hj))
    dsimp only [c]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_X, hPj]
    rw [← Finset.mul_prod_erase T (fun i => x k - x i) hj]
    field_simp [hne]

/-! ### Main Theorem T2: `vandermondePoly n * cherednikProd n u f = sekiguchiNum n u f` -/

theorem vandermonde_mul_cherednikProd (n : ℕ) (u : Coefficient) (f : SymmetricPolynomial n)
    (hf : f.IsSymmetric) :
    vandermondePoly n * cherednikProd n u f = sekiguchiNum n u f := by
  let Rn := SymmetricPolynomial n
  let Kn := FractionRing Rn
  let ι : Rn →+* Kn := algebraMap Rn Kn
  let x : Fin n → Kn := fun i => ι (MvPolynomial.X i)
  have hx_inj : Set.InjOn x ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro i _ j _ hij
    have hp : (MvPolynomial.X i : Rn) = MvPolynomial.X j := IsFractionRing.injective Rn Kn hij
    have hc := congr_arg (MvPolynomial.coeff (Finsupp.single i 1)) hp
    rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl] at hc
    by_contra hne
    have hne' : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
      intro h; have := congr_arg (fun g : Fin n →₀ ℕ => g j) h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this; exact one_ne_zero this
    rw [if_neg hne'] at hc; exact one_ne_zero hc
  let aOf : (Fin n →₀ ℕ) → Fin n → Kn := fun e i => ι (MvPolynomial.C (u + RatFunc.X * (e i : Coefficient)))
  -- Backward induction on `m = n - k`: for `k ≤ n`, `g_k := cherednikProdAux n u ((List.finRange n).drop k) f`
  -- satisfies `ι g_k = ∑ e ∈ f.support, ι (monomial e (f.coeff e)) * detSD {i | k ≤ i.val} x (aOf e)` AND
  -- `g_k` is symmetric under swapping any two indices `< k`!
  have hback : ∀ m : ℕ, m ≤ n →
      let k := n - m
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k ≤ i.val)
      let g := cherednikProdAux n u ((List.finRange n).drop k) f
      ι g = ∑ e ∈ f.support, ι (MvPolynomial.monomial e (f.coeff e)) * detSD S x (aOf e) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only
      rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]
      have hSe : Finset.univ.filter (fun i : Fin n => n ≤ i.val) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
      rw [hSe]
      simp only [cherednikProdAux, detSD_empty, mul_one, ← map_sum]
      exact congr_arg ι f.as_sum
    | succ m ih =>
      intro hmn
      have hih := ih (Nat.le_of_succ_le hmn)
      dsimp only at hih ⊢
      let k : Fin n := ⟨n - (m + 1), by omega⟩
      have hk_succ : n - m = k.val + 1 := by dsimp [k]; omega
      have hdrop : (List.finRange n).drop (n - (m + 1)) = k :: (List.finRange n).drop (n - m) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        congr 1
        · apply Fin.ext; simp [k]
        · rw [hk_succ]
      rw [hdrop, cherednikProdAux]
      let g := cherednikProdAux n u ((List.finRange n).drop (n - m)) f
      let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => n - m ≤ i.val)
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => n - (m + 1) ≤ i.val)
      have hkT : k ∉ T := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hS_eq : S = insert k T := by
        ext i; simp only [S, T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, k]
        omega
      have hT_card : T.card = m := by
        have hbij : T = (Finset.univ : Finset (Fin m)).image (fun r : Fin m => ⟨n - m + r.val, by omega⟩) := by
          ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.val - (n - m), by omega⟩, by simp; omega⟩
          · rintro ⟨r, hr⟩; omega
        rw [hbij, Finset.card_image_of_injective _ (fun r₁ r₂ h => Fin.ext (by have := congr_arg Fin.val h; simp at this; omega))]
        simp
      -- Symmetry of `g` under `swapPoly k j` for `j < k` (since `j, k ∉ T` and `f` is symmetric!)
      have hswap_g : ∀ j : Fin n, j < k → swapPoly k j g = g := by
        intro j hjk
        apply IsFractionRing.injective Rn Kn
        -- Lift `swapPoly k j` to an automorphism of `Kn`!
        let σ := Equiv.swap k j
        let φK : Kn →+* Kn := IsLocalization.map (M := nonZeroDivisors Rn) (T := nonZeroDivisors Rn) Kn (swapPoly k j).toRingHom
          (by intro y hy; rw [mem_nonZeroDivisors_iff_ne_zero] at hy
              rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
              intro h0; exact hy (MvPolynomial.rename_injective σ σ.injective (by simpa [swapPoly] using h0)))
        have hφK_ι : ∀ p : Rn, φK (ι p) = ι (swapPoly k j p) := fun p => by
          simp [φK, ι, IsLocalization.map_eq]
        have hφK_x : ∀ i : Fin n, φK (x i) = x (σ i) := fun i => by
          rw [hφK_ι]; simp [x, swapPoly, σ]
        have hφK_C : ∀ c : Coefficient, φK (ι (MvPolynomial.C c)) = ι (MvPolynomial.C c) := fun c => by
          rw [hφK_ι]; simp [swapPoly]
        have hφK_detSD : ∀ (U : Finset (Fin n)) (e : Fin n →₀ ℕ),
            φK (detSD U x (aOf e)) = detSD U (x ∘ σ) (aOf e) := by
          intro U e
          unfold detSD
          rw [map_div₀, RingHom.map_det, RingHom.map_det]
          congr 1
          · congr 1; apply Matrix.ext; intro i r
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
              map_add, hφK_x, aOf, hφK_C, map_natCast φK]
            rfl
          · congr 1; apply Matrix.ext; intro i r
            simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply, hφK_x]
        rw [← hφK_ι, hih, map_sum]
        -- Reindex `e ↦ Finsupp.mapDomain σ e` (which preserves `f.coeff` since `f` is symmetric!)
        have hT_fix : ∀ i ∈ T, σ i = i := fun i hi => by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hi; dsimp [k] at hi; omega)
            (fun h => by rw [h] at hi; have : j.val < k.val := hjk; dsimp [k] at this; omega)
        have hsym_coeff : ∀ e : Fin n →₀ ℕ, f.coeff (Finsupp.mapDomain σ e) = f.coeff e := fun e => by
          have h1 := hf σ
          have h2 := congr_arg (MvPolynomial.coeff (Finsupp.mapDomain σ e)) h1
          rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h2
          exact h2.symm
        have hinv_md : ∀ e : Fin n →₀ ℕ, Finsupp.mapDomain σ (Finsupp.mapDomain σ e) = e := fun e => by
          rw [← Finsupp.mapDomain_comp, show (σ : Fin n → Fin n) ∘ σ = id from funext (Equiv.swap_apply_self k j),
              Finsupp.mapDomain_id]
        have hsupp_eq : f.support.image (Finsupp.mapDomain σ) = f.support := by
          ext e; simp only [Finset.mem_image, MvPolynomial.mem_support_iff]
          constructor
          · rintro ⟨e', he', rfl⟩; rwa [hsym_coeff]
          · intro he
            exact ⟨Finsupp.mapDomain σ e, by rwa [hsym_coeff], hinv_md e⟩
        conv_rhs => rw [← hsupp_eq, Finset.sum_image (fun a _ b _ h => by
          have := congr_arg (Finsupp.mapDomain σ) h; rwa [hinv_md, hinv_md] at this)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, hφK_ι, hφK_detSD, hsym_coeff]
        congr 1
        · simp [swapPoly, MvPolynomial.rename_monomial, σ]
        · apply detSD_congr
          · intro i hi; simp [hT_fix i hi]
          · intro i hi
            simp only [aOf]
            have hmd : (Finsupp.mapDomain σ e) i = e i := by
              conv_lhs => rw [← hT_fix i hi]
              exact Finsupp.mapDomain_apply σ.injective e i
            rw [hmd]
      -- Also compute `ι (swapPoly k j g)` for `j ∈ T` (i.e. `k < j`): it shifts `T ↦ insert k (T.erase j)`!
      have hswap_g_gt : ∀ j : Fin n, k < j →
          ι (swapPoly k j g) =
            ∑ e ∈ f.support, ι (MvPolynomial.monomial e (f.coeff e)) * detSD (insert k (T.erase j)) x (aOf e) := by
        intro j hkj
        let σ := Equiv.swap k j
        let φK : Kn →+* Kn := IsLocalization.map (M := nonZeroDivisors Rn) (T := nonZeroDivisors Rn) Kn (swapPoly k j).toRingHom
          (by intro y hy; rw [mem_nonZeroDivisors_iff_ne_zero] at hy
              rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
              intro h0; exact hy (MvPolynomial.rename_injective σ σ.injective (by simpa [swapPoly] using h0)))
        have hφK_ι : ∀ p : Rn, φK (ι p) = ι (swapPoly k j p) := fun p => by
          simp [φK, ι, IsLocalization.map_eq]
        have hφK_x : ∀ i : Fin n, φK (x i) = x (σ i) := fun i => by
          rw [hφK_ι]; simp [x, swapPoly, σ]
        have hφK_C : ∀ c : Coefficient, φK (ι (MvPolynomial.C c)) = ι (MvPolynomial.C c) := fun c => by
          rw [hφK_ι]; simp [swapPoly]
        have hφK_detSD : ∀ (U : Finset (Fin n)) (e : Fin n →₀ ℕ),
            φK (detSD U x (aOf e)) = detSD U (x ∘ σ) (aOf e) := by
          intro U e; unfold detSD; rw [map_div₀, RingHom.map_det, RingHom.map_det]
          congr 1
          · congr 1; apply Matrix.ext; intro i r
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
              map_add, hφK_x, aOf, hφK_C, map_natCast φK]
            rfl
          · congr 1; apply Matrix.ext; intro i r; simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply, hφK_x]
        have hjT : j ∈ T := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; have : k.val < j.val := hkj; dsimp [k] at this; omega
        have hT_img : T.image σ = insert k (T.erase j) := by
          ext i; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases htj : t = j
            · subst htj; left; simp [σ]
            · right
              have htk : t ≠ k := fun h => hkT (h ▸ ht)
              rw [Equiv.swap_apply_of_ne_of_ne htk htj]
              exact ⟨htj, ht⟩
          · rintro (rfl | ⟨hij, hiT⟩)
            · exact ⟨j, hjT, by simp [σ]⟩
            · have hik : i ≠ k := fun h => hkT (h ▸ hiT)
              exact ⟨i, hiT, Equiv.swap_apply_of_ne_of_ne hik hij⟩
        have hsym_coeff : ∀ e : Fin n →₀ ℕ, f.coeff (Finsupp.mapDomain σ e) = f.coeff e := fun e => by
          have h1 := hf σ
          have h2 := congr_arg (MvPolynomial.coeff (Finsupp.mapDomain σ e)) h1
          rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h2
          exact h2.symm
        have hinv_md : ∀ e : Fin n →₀ ℕ, Finsupp.mapDomain σ (Finsupp.mapDomain σ e) = e := fun e => by
          rw [← Finsupp.mapDomain_comp, show (σ : Fin n → Fin n) ∘ σ = id from funext (Equiv.swap_apply_self k j),
              Finsupp.mapDomain_id]
        have hsupp_eq : f.support.image (Finsupp.mapDomain σ) = f.support := by
          ext e; simp only [Finset.mem_image, MvPolynomial.mem_support_iff]
          constructor
          · rintro ⟨e', he', rfl⟩; rwa [hsym_coeff]
          · intro he
            exact ⟨Finsupp.mapDomain σ e, by rwa [hsym_coeff], hinv_md e⟩
        rw [← hφK_ι, hih, map_sum]
        conv_rhs => rw [← hsupp_eq, Finset.sum_image (fun a _ b _ h => by
          have := congr_arg (Finsupp.mapDomain σ) h; rwa [hinv_md, hinv_md] at this)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, hφK_ι, hφK_detSD, hsym_coeff, ← hT_img,
            detSD_image_perm σ (hx_inj.mono (Finset.subset_univ _))]
        congr 1
        · simp [swapPoly, MvPolynomial.rename_monomial, σ]
        · apply detSD_congr
          · intro i _; rfl
          · intro i _
            simp only [Function.comp_apply, aOf]
            have hinv : (Finsupp.mapDomain σ e) (σ i) = e i := Finsupp.mapDomain_apply σ.injective e i
            rw [hinv]
      -- Compute `ι (eulerPoly k g)`: since `k ∉ T`, `detSD T x (aOf e)` is independent of `X k`!
      have heuler_g : ι (MvPolynomial.C RatFunc.X * eulerPoly k g) =
          ∑ e ∈ f.support, ι (MvPolynomial.monomial e (f.coeff e)) *
            (ι (MvPolynomial.C (RatFunc.X * (e k : Coefficient))) * detSD T x (aOf e)) := by
        -- Multiply `hih` by `ι (V_T)` where `V_T = det(vandermonde x|_T)` to clear denominators back to `Rn`!
        let VT : Rn := (Matrix.vandermonde fun i : Fin T.card => MvPolynomial.X (T.equivFin.symm i).1).det
        let NT : (Fin n →₀ ℕ) → Rn := fun e =>
          (Matrix.of fun i r : Fin T.card =>
            MvPolynomial.X (T.equivFin.symm i).1 ^ r.val *
              MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e (T.equivFin.symm i).1 : Coefficient))).det
        have hVT_ι : ι VT = (Matrix.vandermonde fun i : Fin T.card => x (T.equivFin.symm i)).det := by
          dsimp only [VT]; rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro i r; simp [Matrix.vandermonde_apply, x]
        have hNT_ι : ∀ e, ι (NT e) = (Matrix.of fun i r : Fin T.card =>
              (x (T.equivFin.symm i)) ^ r.val * (aOf e (T.equivFin.symm i) + (r.val : Kn))).det := fun e => by
          dsimp only [NT]; rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro i r
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
            map_add, map_natCast, aOf, x]; ring
        have hVT_ne : ι VT ≠ 0 := by
          rw [hVT_ι]; exact det_vandermonde_ne_zero_of_injOn (hx_inj.mono (Finset.subset_univ _)) T.equivFin.symm
        have hpoly_eq : VT * g = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) * NT e := by
          apply IsFractionRing.injective Rn Kn
          rw [map_mul, hih, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [map_mul, hNT_ι, detSD, ← mul_assoc, mul_comm (ι VT), mul_assoc, ← hVT_ι, mul_div_cancel₀ _ hVT_ne]
        -- Apply `eulerPoly k` to `VT * g`! Note `eulerPoly k VT = 0` and `eulerPoly k (NT e) = 0` since `k ∉ T`!
        have heuler_indep : ∀ p : Rn, (∀ e ∈ p.support, e k = 0) → eulerPoly k p = 0 := by
          intro p hp
          rw [p.as_sum]
          have hsum : ∀ (S : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → Coefficient),
              (∀ e ∈ S, e k = 0) → eulerPoly k (∑ e ∈ S, MvPolynomial.monomial e (c e)) = 0 := by
            intro S c hS
            induction S using Finset.induction_on with
            | empty => simp [eulerPoly_zero]
            | insert a U ha ih =>
              rw [Finset.sum_insert ha, eulerPoly_add, eulerPoly_monomial, hS a (Finset.mem_insert_self _ _),
                  Nat.cast_zero, zero_smul, zero_add]
              exact ih fun e he => hS e (Finset.mem_insert_of_mem he)
          exact hsum p.support (fun e => p.coeff e) hp
        have hsupp_indep : ∀ (M : Matrix (Fin T.card) (Fin T.card) Rn),
            (∀ i r e, e ∈ (M i r).support → e k = 0) → ∀ e ∈ M.det.support, e k = 0 := by
          intro M hM
          have hmul0 : ∀ p q : Rn, (∀ e ∈ p.support, e k = 0) → (∀ e ∈ q.support, e k = 0) →
              ∀ e ∈ (p * q).support, e k = 0 := by
            intro p q hp hq e he
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
            by_contra hne
            apply he
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hsum : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            by_cases h1 : ab.1 ∈ p.support
            · by_cases h2 : ab.2 ∈ q.support
              · exfalso; apply hne
                have := congr_arg (fun d : Fin n →₀ ℕ => d k) hsum
                rw [Finsupp.add_apply, hp _ h1, hq _ h2] at this; exact this.symm
              · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
            · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
          have hprod0 : ∀ (S : Finset (Fin T.card)) (h : Fin T.card → Rn),
              (∀ i ∈ S, ∀ e ∈ (h i).support, e k = 0) → ∀ e ∈ (∏ i ∈ S, h i).support, e k = 0 := by
            intro S h hh
            induction S using Finset.induction_on with
            | empty =>
              intro e he
              rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
              split_ifs at he with h0
              · rw [← h0]; simp
              · exact absurd rfl he
            | insert a S ha ih =>
              rw [Finset.prod_insert ha]
              exact hmul0 _ _ (hh a (Finset.mem_insert_self a S)) (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))
          rw [Matrix.det_apply]
          intro e he
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
          by_contra hne
          apply he
          refine Finset.sum_eq_zero fun σ _ => ?_
          rw [Units.smul_def, MvPolynomial.coeff_smul]
          have h0 : (∏ i : Fin T.card, M (σ i) i).coeff e = 0 := by
            by_contra hc
            exact hne (hprod0 Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i) e (MvPolynomial.mem_support_iff.mpr hc))
          rw [h0, smul_zero]
        have hX_indep : ∀ (i : Fin T.card) (r : ℕ) (e : Fin n →₀ ℕ),
            e ∈ ((MvPolynomial.X (T.equivFin.symm i).1 : Rn) ^ r).support → e k = 0 := by
          intro i r e he
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
          split_ifs at he with h
          · rw [← h, Finsupp.single_eq_of_ne]
            exact fun heq => hkT (heq ▸ (T.equivFin.symm i).2)
          · exact absurd rfl he
        have heuler_VT : eulerPoly k VT = 0 :=
          heuler_indep VT (hsupp_indep _ fun i r e he => hX_indep i r.val e (by simpa [Matrix.vandermonde_apply] using he))
        have heuler_NT : ∀ e, eulerPoly k (NT e) = 0 := fun e => by
          apply heuler_indep (NT e)
          apply hsupp_indep
          intro i r d hd
          rw [Matrix.of_apply, mul_comm, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
          have hne : ((MvPolynomial.X (T.equivFin.symm i).1 : Rn) ^ r.val).coeff d ≠ 0 :=
            fun h0 => hd (by rw [h0, mul_zero])
          exact hX_indep i r.val d (MvPolynomial.mem_support_iff.mpr hne)
        have heuler_mul : ∀ p q : Rn, eulerPoly k (p * q) = eulerPoly k p * q + p * eulerPoly k q := by
          intro p q
          induction p using MvPolynomial.induction_on' with
          | add p₁ p₂ h1 h2 => rw [add_mul, eulerPoly_add, eulerPoly_add, add_mul, add_mul, h1, h2]; ring
          | monomial a ca =>
            induction q using MvPolynomial.induction_on' with
            | add q₁ q₂ h1 h2 => rw [mul_add, eulerPoly_add, eulerPoly_add, mul_add, mul_add, h1, h2]; ring
            | monomial b cb =>
              rw [MvPolynomial.monomial_mul, eulerPoly_monomial, eulerPoly_monomial, eulerPoly_monomial,
                  MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
                  MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, ← map_add (MvPolynomial.monomial (a + b))]
              congr 1; simp only [Finsupp.add_apply, smul_eq_mul, Nat.cast_add]; ring
        have heuler_sum : ∀ (U : Finset (Fin n →₀ ℕ)) (h : (Fin n →₀ ℕ) → Rn),
            eulerPoly k (∑ e ∈ U, h e) = ∑ e ∈ U, eulerPoly k (h e) := by
          intro U h
          induction U using Finset.induction_on with
          | empty => simp [eulerPoly_zero]
          | insert a U ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eulerPoly_add, ih]
        have hderiv := congr_arg (eulerPoly k) hpoly_eq
        rw [heuler_mul, heuler_VT, zero_mul, zero_add, heuler_sum] at hderiv
        have hderiv_ι := congr_arg (fun p => ι (MvPolynomial.C RatFunc.X * p)) hderiv
        apply mul_left_cancel₀ hVT_ne
        have hL : ι VT * ι (MvPolynomial.C RatFunc.X * eulerPoly k g) =
            ι (MvPolynomial.C RatFunc.X * (VT * eulerPoly k g)) := by simp only [map_mul]; ring
        rw [hL, hderiv_ι, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [heuler_mul, heuler_NT e, mul_zero, add_zero, eulerPoly_monomial, MvPolynomial.smul_monomial,
            smul_eq_mul, ← MvPolynomial.C_mul_monomial, map_mul, map_mul, hNT_ι, detSD, ← hVT_ι]
        have hcan : ι VT * (ι (MvPolynomial.monomial e (f.coeff e)) *
            (ι (MvPolynomial.C (RatFunc.X * (e k : Coefficient))) *
              ((Matrix.of fun i r : Fin T.card => (x (T.equivFin.symm i)) ^ r.val * (aOf e (T.equivFin.symm i) + (r.val : Kn))).det / ι VT))) =
            ι (MvPolynomial.monomial e (f.coeff e)) * ι (MvPolynomial.C (RatFunc.X * (e k : Coefficient))) *
              (Matrix.of fun i r : Fin T.card => (x (T.equivFin.symm i)) ^ r.val * (aOf e (T.equivFin.symm i) + (r.val : Kn))).det := by
          calc _ = ι (MvPolynomial.monomial e (f.coeff e)) * ι (MvPolynomial.C (RatFunc.X * (e k : Coefficient))) *
                (ι VT * ((Matrix.of fun i r : Fin T.card => (x (T.equivFin.symm i)) ^ r.val * (aOf e (T.equivFin.symm i) + (r.val : Kn))).det / ι VT)) := by ring
            _ = _ := by rw [mul_div_cancel₀ _ hVT_ne]
        rw [hcan, map_mul, map_mul]; ring
      -- Now expand `cherednik n k g` and match EVERY term with `T2b_identity`!
      unfold cherednik
      have hlt_filter : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), Nij k j (MvPolynomial.X j * g) =
          -(MvPolynomial.C ((k.val : ℕ) : Coefficient) * g) := by
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j < k), Nij k j (MvPolynomial.X j * g) = -g := fun j hj => by
          have hjk : j < k := (Finset.mem_filter.mp hj).2
          exact Nij_mul_X_right_of_swap (ne_of_gt hjk) (hswap_g j hjk)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_neg]
        have hcard_lt : (Finset.univ.filter (fun j : Fin n => j < k)).card = k.val := by
          have hbij : Finset.univ.filter (fun j : Fin n => j < k) =
              (Finset.univ : Finset (Fin k.val)).image (fun r : Fin k.val => ⟨r.val, lt_trans r.isLt k.isLt⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, Fin.lt_def]
            exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.isLt⟩
          rw [hbij, Finset.card_image_of_injective _ (fun r₁ r₂ h => Fin.ext (by simpa using congr_arg Fin.val h))]
          simp
        rw [hcard_lt, nsmul_eq_mul, ← map_natCast MvPolynomial.C]
      have hgt_eq : Finset.univ.filter (fun j : Fin n => k < j) = T := by
        ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, k]; omega
      have hgt_ι : ι (∑ j ∈ T, MvPolynomial.X j * Nij k j g) =
          ∑ e ∈ f.support, ι (MvPolynomial.monomial e (f.coeff e)) *
            ∑ j ∈ T, (x j / (x k - x j)) * (detSD T x (aOf e) - detSD (insert k (T.erase j)) x (aOf e)) := by
        rw [map_sum]
        have hterm : ∀ j ∈ T, ι (MvPolynomial.X j * Nij k j g) =
            (x j / (x k - x j)) * (ι g - ι (swapPoly k j g)) := fun j hj => by
          have hkj : k < j := by rw [← hgt_eq] at hj; exact (Finset.mem_filter.mp hj).2
          have hne : x k - x j ≠ 0 := sub_ne_zero.mpr (fun h => ne_of_lt hkj (hx_inj (Finset.mem_univ _) (Finset.mem_univ _) h))
          have hmul := congr_arg ι (mul_X_sub_X_Nij k j g)
          simp only [map_mul, map_sub] at hmul
          apply mul_left_cancel₀ hne
          calc (x k - x j) * ι (MvPolynomial.X j * Nij k j g)
              = x j * ((x k - x j) * ι (Nij k j g)) := by simp [x]; ring
            _ = x j * (ι g - ι (swapPoly k j g)) := by rw [hmul]
            _ = (x k - x j) * ((x j / (x k - x j)) * (ι g - ι (swapPoly k j g))) := by
              rw [← mul_assoc, mul_div_cancel₀ _ hne]
        rw [Finset.sum_congr rfl hterm]
        trans ∑ j ∈ T, ∑ e ∈ f.support, ι (MvPolynomial.monomial e (f.coeff e)) *
            ((x j / (x k - x j)) * (detSD T x (aOf e) - detSD (insert k (T.erase j)) x (aOf e)))
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hkj : k < j := by rw [← hgt_eq] at hj; exact (Finset.mem_filter.mp hj).2
          rw [hih, hswap_g_gt j hkj, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum]
      change ι (MvPolynomial.C (u + ((n - 1 : ℕ) : Coefficient)) * g +
        (MvPolynomial.C RatFunc.X * eulerPoly k g +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), Nij k j (MvPolynomial.X j * g)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j), MvPolynomial.X j * Nij k j g))) = _
      rw [hlt_filter, hgt_eq, map_add ι, map_add ι, map_add ι, map_neg ι, heuler_g, hgt_ι,
          map_mul ι, map_mul ι, hih, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      change _ = ι (MvPolynomial.monomial e (f.coeff e)) * detSD S x (aOf e)
      rw [hS_eq, T2b_identity hkT (hx_inj.mono (Finset.subset_univ _)) (aOf e), hT_card]
      change ι (MvPolynomial.C (u + ((n - 1 : ℕ) : Coefficient))) *
          (ι (MvPolynomial.monomial e (f.coeff e)) * detSD T x (aOf e)) +
        (ι (MvPolynomial.monomial e (f.coeff e)) *
          (ι (MvPolynomial.C (RatFunc.X * (e k : Coefficient))) * detSD T x (aOf e)) +
          -(ι (MvPolynomial.C (k.val : Coefficient)) *
            (ι (MvPolynomial.monomial e (f.coeff e)) * detSD T x (aOf e))) +
          ι (MvPolynomial.monomial e (f.coeff e)) *
            ∑ j ∈ T, x j / (x k - x j) * (detSD T x (aOf e) - detSD (insert k (T.erase j)) x (aOf e))) = _
      have hcast : ((n - 1 : ℕ) : Coefficient) - (k.val : Coefficient) = (m : Coefficient) := by
        have hnat : n - 1 = k.val + m := by dsimp [k]; omega
        have : ((n - 1 : ℕ) : Coefficient) = (k.val : Coefficient) + (m : Coefficient) := by exact_mod_cast hnat
        linear_combination this
      have hcoeff_comb : ι (MvPolynomial.C (u + ((n - 1 : ℕ) : Coefficient))) +
            ι (MvPolynomial.C (RatFunc.X * (e k : Coefficient))) - ι (MvPolynomial.C (k.val : Coefficient)) =
          aOf e k + (m : Kn) := by
        dsimp only [aOf]
        rw [← map_add, ← map_sub, ← map_add, ← map_sub]
        have h1 : u + ((n - 1 : ℕ) : Coefficient) + RatFunc.X * (e k : Coefficient) - (k.val : Coefficient) =
            (u + RatFunc.X * (e k : Coefficient)) + (m : Coefficient) := by linear_combination hcast
        rw [h1, map_add, map_add]; simp
      linear_combination (ι (MvPolynomial.monomial e (f.coeff e)) * detSD T x (aOf e)) * hcoeff_comb
  -- Instantiate `hback n le_rfl` (`k = 0`, `S = Finset.univ`) and clear `vandermondePoly n`!
  have h0 := hback n le_rfl
  dsimp only at h0
  rw [Nat.sub_self, List.drop_zero] at h0
  have hSuniv : Finset.univ.filter (fun i : Fin n => 0 ≤ i.val) = Finset.univ := by ext i; simp
  rw [hSuniv] at h0
  apply IsFractionRing.injective Rn Kn
  rw [map_mul]
  change ι (vandermondePoly n) * ι (cherednikProdAux n u (List.finRange n) f) = _
  rw [h0, Finset.mul_sum]
  unfold sekiguchiNum
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hV_ι : ι (vandermondePoly n) = (Matrix.vandermonde x).det := by
    unfold vandermondePoly; rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro i r; simp [Matrix.vandermonde_apply, x]
  have hV_ne : (Matrix.vandermonde x).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact fun i j hij => hx_inj (Finset.mem_univ _) (Finset.mem_univ _) hij
  have hdet_id : detSD Finset.univ x (aOf e) =
      (Matrix.of fun i r : Fin n => x i ^ r.val * (aOf e i + (r.val : Kn))).det / (Matrix.vandermonde x).det := by
    let e_u : Fin (Finset.univ : Finset (Fin n)).card ≃ (Finset.univ : Finset (Fin n)) :=
      (finCongr (by simp)).trans { toFun := fun i => ⟨i, Finset.mem_univ i⟩, invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [detSD_eq_of_equiv hx_inj (aOf e) e_u]
    have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
    congr 1
    · let M : Matrix (Fin n) (Fin n) Kn := Matrix.of fun i r => x i ^ r.val * (aOf e i + (r.val : Kn))
      have hsub : (Matrix.of fun i r : Fin (Finset.univ : Finset (Fin n)).card =>
            (x (e_u i)) ^ r.val * (aOf e (e_u i) + (r.val : Kn))) = M.submatrix (finCongr hc) (finCongr hc) := by
        apply Matrix.ext; intro i r; rfl
      rw [hsub, det_submatrix_finCongr]
    · let V : Matrix (Fin n) (Fin n) Kn := Matrix.vandermonde x
      have hsub : (Matrix.vandermonde fun i : Fin (Finset.univ : Finset (Fin n)).card => x (e_u i)) =
          V.submatrix (finCongr hc) (finCongr hc) := by
        apply Matrix.ext; intro i r; rfl
      rw [hsub, det_submatrix_finCongr]
  rw [hV_ι, hdet_id, ← mul_assoc, mul_comm (Matrix.vandermonde x).det, mul_assoc, mul_div_cancel₀ _ hV_ne]
  rw [map_mul, MvPolynomial.C_mul_monomial, mul_one, RingHom.map_det]
  congr 1; congr 1; apply Matrix.ext; intro i r
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
    map_add, map_natCast, aOf, x]; ring


lemma Nij_neg {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    Nij i j (-f) = -Nij i j f := by
  have h := Nij_C_mul i j (-1 : R) f; simpa using h

lemma Nij_sub {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (f g : MvPolynomial (Fin N) R) :
    Nij i j (f - g) = Nij i j f - Nij i j g := by
  rw [sub_eq_add_neg, Nij_add, Nij_neg, sub_eq_add_neg]


lemma rename_Nij {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    MvPolynomial.rename σ (Nij i j f) = Nij (σ i) (σ j) (MvPolynomial.rename σ f) := by
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ (k : Fin N) (p : MvPolynomial (Fin N) R), Nij k k p = 0 := fun k p => by
      simp [Nij, NijMonom]
    rw [h0, h0, map_zero]
  · have hne : (MvPolynomial.X (σ i) - MvPolynomial.X (σ j) : MvPolynomial (Fin N) R) ≠ 0 :=
      X_sub_X_ne_zero (fun h => hij (σ.injective h))
    apply mul_left_cancel₀ hne
    have h1 := congr_arg (MvPolynomial.rename σ) (mul_X_sub_X_Nij i j f)
    simp only [map_mul, map_sub, MvPolynomial.rename_X] at h1
    rw [h1, mul_X_sub_X_Nij]
    congr 1
    simp only [swapPoly, MvPolynomial.rename_rename]
    apply congr_arg (fun φ => MvPolynomial.rename φ f)
    funext k
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

lemma Nij_mul_of_swap_eq {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    {i j : Fin N} {g : MvPolynomial (Fin N) R} (hg : swapPoly i j g = g)
    (f : MvPolynomial (Fin N) R) :
    Nij i j (g * f) = g * Nij i j f := by
  by_cases hij : i = j
  · subst hij; simp [Nij, NijMonom]
  · apply mul_left_cancel₀ (X_sub_X_ne_zero (R := R) hij)
    rw [mul_X_sub_X_Nij, mul_left_comm, mul_X_sub_X_Nij, map_mul, hg]; ring

lemma swapPoly_invol {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    swapPoly i j (swapPoly i j f) = f := by
  simp only [swapPoly, MvPolynomial.rename_rename]
  have hid : (Equiv.swap i j : Fin N → Fin N) ∘ Equiv.swap i j = id := funext (Equiv.swap_apply_self i j)
  rw [hid]; simp

lemma cherednik_zero (N : ℕ) (i : Fin N) : cherednik N i 0 = 0 := by
  simp [cherednik, eulerPoly_zero, Nij_zero]

lemma cherednik_add (N : ℕ) (i : Fin N) (f g : SymmetricPolynomial N) :
    cherednik N i (f + g) = cherednik N i f + cherednik N i g := by
  simp only [cherednik, eulerPoly_add, mul_add, Nij_add, Finset.sum_add_distrib]; ring

lemma cherednik_sub (N : ℕ) (i : Fin N) (f g : SymmetricPolynomial N) :
    cherednik N i (f - g) = cherednik N i f - cherednik N i g := by
  simp only [cherednik, eulerPoly_sub, mul_sub, Nij_sub, Finset.sum_sub_distrib]; ring

lemma cherednik_C_mul (N : ℕ) (i : Fin N) (c : Coefficient) (f : SymmetricPolynomial N) :
    cherednik N i (MvPolynomial.C c * f) = MvPolynomial.C c * cherednik N i f := by
  have h1 : ∀ j : Fin N, Nij i j (MvPolynomial.X j * (MvPolynomial.C c * f)) =
      MvPolynomial.C c * Nij i j (MvPolynomial.X j * f) := fun j => by
    rw [mul_left_comm, Nij_C_mul]
  have h2 : ∀ j : Fin N, MvPolynomial.X j * Nij i j (MvPolynomial.C c * f) =
      MvPolynomial.C c * (MvPolynomial.X j * Nij i j f) := fun j => by
    rw [Nij_C_mul]; ring
  simp only [cherednik, eulerPoly_C_mul, h1, h2, ← Finset.mul_sum]; ring

/-- Graded Hecke relation 1: `ξ_i s_i - s_i ξ_{i+1} = 1`. -/
lemma cherednik_swap_left {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) (f : SymmetricPolynomial N) :
    cherednik N i (swapPoly i ⟨i.val + 1, hi⟩ f) -
      swapPoly i ⟨i.val + 1, hi⟩ (cherednik N ⟨i.val + 1, hi⟩ f) = f := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hlt_ii' : i < i' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hne_ii' : i ≠ i' := ne_of_lt hlt_ii'
  let σ : Equiv.Perm (Fin N) := Equiv.swap i i'
  have hσ_i : σ i = i' := Equiv.swap_apply_left i i'
  have hσ_i' : σ i' = i := Equiv.swap_apply_right i i'
  unfold cherednik
  rw [map_add, map_add, map_mul, show swapPoly i i' (MvPolynomial.C RatFunc.X) = MvPolynomial.C RatFunc.X from
      MvPolynomial.rename_C _ _,
      show swapPoly i i' (eulerPoly i' f) = eulerPoly i (swapPoly i i' f) by
        change MvPolynomial.rename σ (eulerPoly i' f) = _; rw [eulerPoly_rename_perm σ i' f, hσ_i']; rfl,
      map_sum, map_sum]
  -- Split `{j | j < i'}` into `insert i {j | j < i}` and `{j | i < j}` into `insert i' {j | i' < j}`
  have hfilt_lt : Finset.univ.filter (fun j : Fin N => j < i') =
      insert i (Finset.univ.filter (fun j : Fin N => j < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, i', Fin.ext_iff]
    omega
  have hi_not_lt : i ∉ Finset.univ.filter (fun j : Fin N => j < i) := by simp
  have hfilt_gt : Finset.univ.filter (fun j : Fin N => i < j) =
      insert i' (Finset.univ.filter (fun j : Fin N => i' < j)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, i', Fin.ext_iff]
    omega
  have hi'_not_gt : i' ∉ Finset.univ.filter (fun j : Fin N => i' < j) := by simp
  rw [hfilt_lt, Finset.sum_insert hi_not_lt, hfilt_gt, Finset.sum_insert hi'_not_gt]
  have hsum_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), swapPoly i i' (Nij i' j (MvPolynomial.X j * f)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), Nij i j (MvPolynomial.X j * swapPoly i i' f) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hji : j ≠ i := ne_of_lt hj
    have hji' : j ≠ i' := ne_of_lt (lt_trans hj hlt_ii')
    have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne hji hji'
    change MvPolynomial.rename σ (Nij i' j (MvPolynomial.X j * f)) = _
    rw [rename_Nij, hσ_i', hσj, map_mul, MvPolynomial.rename_X, hσj]; rfl
  have hsum_gt : ∑ j ∈ Finset.univ.filter (fun j : Fin N => i' < j), swapPoly i i' (MvPolynomial.X j * Nij i' j f) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i' < j), MvPolynomial.X j * Nij i j (swapPoly i i' f) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hji : j ≠ i := ne_of_gt (lt_trans hlt_ii' hj)
    have hji' : j ≠ i' := ne_of_gt hj
    have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne hji hji'
    change MvPolynomial.rename σ (MvPolynomial.X j * Nij i' j f) = _
    rw [map_mul, MvPolynomial.rename_X, hσj, rename_Nij, hσ_i', hσj]; rfl
  rw [hsum_lt, hsum_gt]
  suffices hpair : MvPolynomial.X i' * Nij i i' (swapPoly i i' f) -
      swapPoly i i' (Nij i' i (MvPolynomial.X i * f)) = f by
    linear_combination hpair
  apply mul_left_cancel₀ (X_sub_X_ne_zero (R := Coefficient) hne_ii')
  rw [mul_sub]
  have h1 : (MvPolynomial.X i - MvPolynomial.X i') * (MvPolynomial.X i' * Nij i i' (swapPoly i i' f)) =
      MvPolynomial.X i' * (swapPoly i i' f - f) := by
    rw [mul_left_comm, mul_X_sub_X_Nij, swapPoly_invol]
  have h2 : (MvPolynomial.X i - MvPolynomial.X i') * swapPoly i i' (Nij i' i (MvPolynomial.X i * f)) =
      MvPolynomial.X i' * swapPoly i i' f - MvPolynomial.X i * f := by
    have hm := congr_arg (swapPoly i i') (mul_X_sub_X_Nij i' i (MvPolynomial.X i * f))
    simp only [map_mul, map_sub, swapPoly, MvPolynomial.rename_X, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_comm i' i] at hm
    have hinv : MvPolynomial.rename (Equiv.swap i i') (MvPolynomial.rename (Equiv.swap i i') f) = f :=
      swapPoly_invol i i' f
    rw [hinv] at hm
    exact hm
  rw [h1, h2]; ring

/-- Graded Hecke relation 2: `ξ_{i+1} s_i - s_i ξ_i = -1`. -/
lemma cherednik_swap_right {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) (f : SymmetricPolynomial N) :
    cherednik N ⟨i.val + 1, hi⟩ (swapPoly i ⟨i.val + 1, hi⟩ f) -
      swapPoly i ⟨i.val + 1, hi⟩ (cherednik N i f) = -f := by
  have h := congr_arg (swapPoly i ⟨i.val + 1, hi⟩) (cherednik_swap_left i hi (swapPoly i ⟨i.val + 1, hi⟩ f))
  rw [map_sub, swapPoly_invol, swapPoly_invol] at h
  linear_combination -h

/-- Graded Hecke relation 3: `ξ_k s_i = s_i ξ_k` for `k ≠ i, i+1`. -/
lemma cherednik_swap_other {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) {k : Fin N}
    (hki : k ≠ i) (hki' : k ≠ ⟨i.val + 1, hi⟩) (f : SymmetricPolynomial N) :
    cherednik N k (swapPoly i ⟨i.val + 1, hi⟩ f) = swapPoly i ⟨i.val + 1, hi⟩ (cherednik N k f) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let σ : Equiv.Perm (Fin N) := Equiv.swap i i'
  have hσk : σ k = k := Equiv.swap_apply_of_ne_of_ne hki hki'
  unfold cherednik
  rw [map_add, map_add, map_mul, show swapPoly i i' (MvPolynomial.C RatFunc.X) = MvPolynomial.C RatFunc.X from
      MvPolynomial.rename_C _ _,
      show swapPoly i i' (eulerPoly k f) = eulerPoly k (swapPoly i i' f) by
        change MvPolynomial.rename σ (eulerPoly k f) = _; rw [eulerPoly_rename_perm σ k f, hσk]; rfl,
      map_sum, map_sum]
  have hlt_img : ∀ j : Fin N, σ j < k ↔ j < k := fun j => by
    by_cases hji : j = i
    · rw [hji]; simp only [σ, Equiv.swap_apply_left, Fin.lt_def, i']
      have : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
      omega
    · by_cases hji' : j = i'
      · rw [hji']; simp only [σ, Equiv.swap_apply_right, Fin.lt_def, i']
        have : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hji hji']
  have hgt_img : ∀ j : Fin N, k < σ j ↔ k < j := fun j => by
    by_cases hji : j = i
    · rw [hji]; simp only [σ, Equiv.swap_apply_left, Fin.lt_def, i']
      have : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
      omega
    · by_cases hji' : j = i'
      · rw [hji']; simp only [σ, Equiv.swap_apply_right, Fin.lt_def, i']
        have : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hji hji']
  congr 1
  · congr 1
    refine (Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_).symm
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact (hlt_img j).mpr hj
    · intro a _ b _ h; exact σ.injective h
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨σ j, by simp [(hlt_img j).mpr hj], Equiv.swap_apply_self i i' j⟩
    · intro j _
      change MvPolynomial.rename σ (Nij k j (MvPolynomial.X j * f)) = _
      rw [rename_Nij, hσk, map_mul, MvPolynomial.rename_X]; rfl
  · refine (Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_).symm
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact (hgt_img j).mpr hj
    · intro a _ b _ h; exact σ.injective h
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨σ j, by simp [(hgt_img j).mpr hj], Equiv.swap_apply_self i i' j⟩
    · intro j _
      change MvPolynomial.rename σ (MvPolynomial.X j * Nij k j f) = _
      rw [map_mul, MvPolynomial.rename_X, rename_Nij, hσk]; rfl

/-- Cyclic permutation `0 ↦ k`, `1..k ↦ j - 1`, `> k ↦ j`. -/
def cycPerm {N : ℕ} (k : Fin N) : Equiv.Perm (Fin N) where
  toFun j :=
    if j.val = 0 then k
    else if j.val ≤ k.val then ⟨j.val - 1, by have := j.isLt; omega⟩
    else j
  invFun j :=
    if j.val = k.val then ⟨0, by have := k.isLt; omega⟩
    else if h : j.val < k.val then ⟨j.val + 1, by have := k.isLt; omega⟩
    else j
  left_inv j := by
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact Fin.ext (by simp [h0])
    · by_cases hle : j.val ≤ k.val
      · simp only [h0, ↓reduceIte, hle]
        have hlt : j.val - 1 < k.val := by omega
        have hne : j.val - 1 ≠ k.val := ne_of_lt hlt
        simp only [hne, ↓reduceIte, hlt, dif_pos hlt]; exact Fin.ext (by simp; omega)
      · simp only [h0, ↓reduceIte, hle]
        have hne : j.val ≠ k.val := by omega
        have hnl : ¬ j.val < k.val := by omega
        simp [hne, hnl]
  right_inv j := by
    by_cases hk : j.val = k.val
    · simp only [hk, ↓reduceIte]; exact Fin.ext hk.symm
    · by_cases hlt : j.val < k.val
      · simp only [hk, ↓reduceIte, dif_pos hlt]
        have h0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hle : j.val + 1 ≤ k.val := by omega
        simp only [h0, ↓reduceIte, hle]; exact Fin.ext (by simp)
      · simp only [hk, ↓reduceIte, dif_neg hlt]
        have h0 : j.val ≠ 0 := by omega
        have hle : ¬ j.val ≤ k.val := by omega
        simp [h0, hle]

/-- Knop–Sahi creation operator `Φ_k = x_k s_{k-1} ... s_1` (0-indexed). -/
def PhiPoly {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (f : MvPolynomial (Fin N) R) :
    MvPolynomial (Fin N) R :=
  MvPolynomial.X k * MvPolynomial.rename (cycPerm k) f

lemma PhiPoly_add {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (f g : MvPolynomial (Fin N) R) :
    PhiPoly k (f + g) = PhiPoly k f + PhiPoly k g := by
  simp [PhiPoly, map_add, mul_add]

lemma PhiPoly_C_mul {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (c : R) (f : MvPolynomial (Fin N) R) :
    PhiPoly k (MvPolynomial.C c * f) = MvPolynomial.C c * PhiPoly k f := by
  simp only [PhiPoly, map_mul, MvPolynomial.rename_C]; ring

lemma swap_PhiPoly_succ {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (hk : k.val + 1 < N)
    (f : MvPolynomial (Fin N) R) :
    swapPoly k ⟨k.val + 1, hk⟩ (PhiPoly ⟨k.val + 1, hk⟩ f) = PhiPoly k f := by
  simp only [PhiPoly, swapPoly, map_mul, MvPolynomial.rename_X, Equiv.swap_apply_right,
    MvPolynomial.rename_rename]
  congr 1
  apply congr_arg (fun φ => MvPolynomial.rename φ f)
  funext j
  simp only [Function.comp_apply, cycPerm, Equiv.coe_fn_mk]
  by_cases h0 : j.val = 0
  · simp [h0, Equiv.swap_apply_right]
  · by_cases hle : j.val ≤ k.val
    · have hle' : j.val ≤ k.val + 1 := by omega
      simp only [h0, ↓reduceIte, hle, hle']
      have hne1 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin N) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin N) ≠ ⟨k.val + 1, hk⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · by_cases heq : j.val = k.val + 1
      · have hle' : j.val ≤ k.val + 1 := by omega
        simp only [h0, ↓reduceIte, hle, hle']
        have hkm : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin N) = k := Fin.ext (by simp; omega)
        rw [hkm, Equiv.swap_apply_left]; exact Fin.ext (by dsimp; omega)
      · have hle' : ¬ j.val ≤ k.val + 1 := by omega
        simp only [h0, ↓reduceIte, hle, hle']
        have hne1 : j ≠ k := Fin.ne_of_val_ne (by omega)
        have hne2 : j ≠ ⟨k.val + 1, hk⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

lemma swap_PhiPoly_gt {R : Type*} [CommRing R] {N : ℕ} {k j : Fin N} (hkj : k < j)
    (hj : j.val + 1 < N) (f : MvPolynomial (Fin N) R) :
    swapPoly j ⟨j.val + 1, hj⟩ (PhiPoly k f) = PhiPoly k (swapPoly j ⟨j.val + 1, hj⟩ f) := by
  have hkj_ne : k ≠ j := ne_of_lt hkj
  have hkj'_ne : k ≠ ⟨j.val + 1, hj⟩ := Fin.ne_of_val_ne (by dsimp; have : k.val < j.val := hkj; omega)
  simp only [PhiPoly, swapPoly, map_mul, MvPolynomial.rename_X,
    Equiv.swap_apply_of_ne_of_ne hkj_ne hkj'_ne, MvPolynomial.rename_rename]
  congr 1
  apply congr_arg (fun φ => MvPolynomial.rename φ f)
  funext t
  simp only [Function.comp_apply, cycPerm, Equiv.coe_fn_mk]
  have hj0 : j.val ≠ 0 := by have : k.val < j.val := hkj; omega
  have hj'0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hjk : ¬ j.val ≤ k.val := by have : k.val < j.val := hkj; omega
  have hj'k : ¬ j.val + 1 ≤ k.val := by have : k.val < j.val := hkj; omega
  by_cases htj : t = j
  · subst htj; simp [hj0, hjk, Equiv.swap_apply_left, hj'0, hj'k]
  · by_cases htj' : t = ⟨j.val + 1, hj⟩
    · rw [htj']; simp [hj0, hjk, Equiv.swap_apply_right, hj'0, hj'k]
    · rw [Equiv.swap_apply_of_ne_of_ne htj htj']
      by_cases h0 : t.val = 0
      · simp [h0, Equiv.swap_apply_of_ne_of_ne hkj_ne hkj'_ne]
      · by_cases hle : t.val ≤ k.val
        · simp only [h0, ↓reduceIte, hle]
          have h1 : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N) ≠ j :=
            Fin.ne_of_val_ne (by simp only; have : k.val < j.val := hkj; omega)
          have h2 : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N) ≠ ⟨j.val + 1, hj⟩ :=
            Fin.ne_of_val_ne (by simp only; have : k.val < j.val := hkj; omega)
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        · simp [h0, hle, Equiv.swap_apply_of_ne_of_ne htj htj']

/-- Commutation `ξ_i Φ = Φ ξ_{i+1}` for `i < N - 1`. -/
lemma cherednik_Phi_lt {N : ℕ} (hN : 0 < N) (i : Fin N) (hi : i.val + 1 < N)
    (f : SymmetricPolynomial N) :
    cherednik N i (PhiPoly ⟨N - 1, by omega⟩ f) =
      PhiPoly ⟨N - 1, by omega⟩ (cherednik N ⟨i.val + 1, hi⟩ f) := by
  let lastN : Fin N := ⟨N - 1, by omega⟩
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let τ : Equiv.Perm (Fin N) := cycPerm lastN
  have hτ0 : τ ⟨0, hN⟩ = lastN := by simp [τ, cycPerm]
  have hτ_succ : ∀ (t : Fin N) (ht : t.val + 1 < N), τ ⟨t.val + 1, ht⟩ = t := fun t ht => by
    simp only [τ, cycPerm, Equiv.coe_fn_mk]
    have h1 : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have h2 : t.val + 1 ≤ lastN.val := by dsimp [lastN]; omega
    simp only [h1, ↓reduceIte, h2]; exact Fin.ext (by simp)
  have hτ_i' : τ i' = i := hτ_succ i hi
  have hi_ne_last : i ≠ lastN := Fin.ne_of_val_ne (by dsimp [lastN]; omega)
  have hi_lt_last : i < lastN := Fin.mk_lt_mk.mpr (by omega)
  have hPhi_eq : ∀ p : SymmetricPolynomial N, PhiPoly lastN p = MvPolynomial.X lastN * MvPolynomial.rename τ p :=
    fun _ => rfl
  rw [hPhi_eq, hPhi_eq]
  unfold cherednik
  rw [map_add, map_add, map_mul, MvPolynomial.rename_C, eulerPoly_rename_perm τ i' f, hτ_i',
      map_sum, map_sum, mul_add, mul_add]
  have heuler : eulerPoly i (MvPolynomial.X lastN * MvPolynomial.rename τ f) =
      MvPolynomial.X lastN * eulerPoly i (MvPolynomial.rename τ f) := by
    rw [eulerPoly_mul, eulerPoly_X, if_neg (Ne.symm hi_ne_last), zero_mul, zero_add]
  rw [heuler]
  -- Split `{j | j < i'}` into `insert 0 {j | 0 < j ∧ j < i'}` and `{j | i < j}` into `insert lastN {j | i < j ∧ j < lastN}`
  have hfilt_i' : Finset.univ.filter (fun j : Fin N => j < i') =
      insert ⟨0, hN⟩ (Finset.univ.filter (fun j : Fin N => 0 < j.val ∧ j < i')) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, i', Fin.ext_iff]
    omega
  have h0_not : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N => 0 < j.val ∧ j < i') := by simp
  have hfilt_i_gt : Finset.univ.filter (fun j : Fin N => i < j) =
      insert lastN (Finset.univ.filter (fun j : Fin N => i < j ∧ j < lastN)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, lastN, Fin.ext_iff]
    have := j.isLt; omega
  have hlast_not : lastN ∉ Finset.univ.filter (fun j : Fin N => i < j ∧ j < lastN) := by simp
  rw [hfilt_i', Finset.sum_insert h0_not, hfilt_i_gt, Finset.sum_insert hlast_not, mul_add,
      Finset.mul_sum, Finset.mul_sum]
  -- Compare 1) `{j | j < i}` with `{j' | 0 < j' ∧ j' < i'}` via `j ↦ j + 1`
  have hlt_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
        Nij i j (MvPolynomial.X j * (MvPolynomial.X lastN * MvPolynomial.rename τ f)) =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin N => 0 < j'.val ∧ j' < i'),
        MvPolynomial.X lastN * MvPolynomial.rename τ (Nij i' j' (MvPolynomial.X j' * f)) := by
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : j.val < i.val := hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i'] at hj ⊢; omega
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i'] at hj'
      refine ⟨⟨j'.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_ne_last : j ≠ lastN := ne_of_lt (lt_trans hj hi_lt_last)
      have hsw_last : swapPoly i j (MvPolynomial.X lastN : SymmetricPolynomial N) = MvPolynomial.X lastN := by
        simp [swapPoly, Equiv.swap_apply_of_ne_of_ne (Ne.symm hi_ne_last) (Ne.symm hj_ne_last)]
      have hτj : τ ⟨j.val + 1, by have : j.val < i.val := hj; omega⟩ = j := hτ_succ j _
      rw [mul_left_comm (MvPolynomial.X j), Nij_mul_of_swap_eq hsw_last, rename_Nij, hτ_i', hτj,
          map_mul, MvPolynomial.rename_X, hτj]
  -- Compare 2) `{j | i < j ∧ j < lastN}` with `{j' | i' < j'}` via `j ↦ j + 1`
  have hgt_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j ∧ j < lastN),
        MvPolynomial.X j * Nij i j (MvPolynomial.X lastN * MvPolynomial.rename τ f) =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin N => i' < j'),
        MvPolynomial.X lastN * MvPolynomial.rename τ (MvPolynomial.X j' * Nij i' j' f) := by
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, lastN] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i', lastN] at hj ⊢; omega
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i'] at hj'
      have := j'.isLt
      refine ⟨⟨j'.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, lastN]; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_ne_last : j ≠ lastN := ne_of_lt hj.2
      have hsw_last : swapPoly i j (MvPolynomial.X lastN : SymmetricPolynomial N) = MvPolynomial.X lastN := by
        simp [swapPoly, Equiv.swap_apply_of_ne_of_ne (Ne.symm hi_ne_last) (Ne.symm hj_ne_last)]
      have hτj : τ ⟨j.val + 1, by have : j.val < lastN.val := hj.2; dsimp [lastN] at this; omega⟩ = j := hτ_succ j _
      rw [Nij_mul_of_swap_eq hsw_last, map_mul, MvPolynomial.rename_X, rename_Nij, hτ_i', hτj]; ring
  -- Compare 3) the boundary term `j = lastN` vs `j' = 0`!
  have hbd : MvPolynomial.X lastN * Nij i lastN (MvPolynomial.X lastN * MvPolynomial.rename τ f) =
      MvPolynomial.X lastN * MvPolynomial.rename τ (Nij i' ⟨0, hN⟩ (MvPolynomial.X ⟨0, hN⟩ * f)) := by
    rw [rename_Nij, hτ_i', hτ0, map_mul, MvPolynomial.rename_X, hτ0]
  rw [hlt_eq, hgt_eq, hbd]; ring

/-- Commutation `ξ_{N-1} Φ = Φ (ξ_0 + α)`. -/
lemma cherednik_Phi_last {N : ℕ} (hN : 0 < N) (f : SymmetricPolynomial N) :
    cherednik N ⟨N - 1, by omega⟩ (PhiPoly ⟨N - 1, by omega⟩ f) =
      PhiPoly ⟨N - 1, by omega⟩ (cherednik N ⟨0, hN⟩ f + MvPolynomial.C RatFunc.X * f) := by
  let lastN : Fin N := ⟨N - 1, by omega⟩
  let z0 : Fin N := ⟨0, hN⟩
  let τ : Equiv.Perm (Fin N) := cycPerm lastN
  have hτ0 : τ z0 = lastN := by simp [τ, z0, cycPerm]
  have hτ_succ : ∀ (t : Fin N) (ht : t.val + 1 < N), τ ⟨t.val + 1, ht⟩ = t := fun t ht => by
    simp only [τ, cycPerm, Equiv.coe_fn_mk]
    have h1 : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have h2 : t.val + 1 ≤ lastN.val := by dsimp [lastN]; omega
    simp only [h1, ↓reduceIte, h2]; exact Fin.ext (by simp)
  have hPhi_eq : ∀ p : SymmetricPolynomial N, PhiPoly lastN p = MvPolynomial.X lastN * MvPolynomial.rename τ p :=
    fun _ => rfl
  rw [hPhi_eq, hPhi_eq]
  unfold cherednik
  have hfilt_last_gt : Finset.univ.filter (fun j : Fin N => lastN < j) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt, Fin.le_def, lastN]; have := j.isLt; omega
  have hfilt_z0_lt : Finset.univ.filter (fun j : Fin N => j < z0) = ∅ := by
    ext j; simp [z0, Fin.lt_def]
  rw [hfilt_last_gt, hfilt_z0_lt, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  rw [map_add, map_add, map_mul, map_mul, MvPolynomial.rename_C,
      eulerPoly_rename_perm τ z0 f, hτ0, map_sum, mul_add, mul_add]
  have heuler : eulerPoly lastN (MvPolynomial.X lastN * MvPolynomial.rename τ f) =
      MvPolynomial.X lastN * MvPolynomial.rename τ f + MvPolynomial.X lastN * eulerPoly lastN (MvPolynomial.rename τ f) := by
    rw [eulerPoly_mul, eulerPoly_X, if_pos rfl]
  rw [heuler]
  have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < lastN),
        Nij lastN j (MvPolynomial.X j * (MvPolynomial.X lastN * MvPolynomial.rename τ f)) =
      MvPolynomial.X lastN * ∑ j' ∈ Finset.univ.filter (fun j' : Fin N => z0 < j'),
        MvPolynomial.rename τ (MvPolynomial.X j' * Nij z0 j' f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, lastN] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j _; simp [z0, Fin.lt_def]
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, z0] at hj'
      have := j'.isLt
      refine ⟨⟨j'.val - 1, by omega⟩, by simp [Fin.lt_def, lastN]; omega, Fin.ext (by simp; omega)⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hsw : swapPoly lastN j (MvPolynomial.X j * MvPolynomial.X lastN : SymmetricPolynomial N) =
          MvPolynomial.X j * MvPolynomial.X lastN := by
        simp [swapPoly, mul_comm]
      have hτj : τ ⟨j.val + 1, by have : j.val < lastN.val := hj; dsimp [lastN] at this; omega⟩ = j := hτ_succ j _
      rw [← mul_assoc, Nij_mul_of_swap_eq hsw, map_mul, MvPolynomial.rename_X, rename_Nij, hτ0, hτj]; ring
  rw [hsum_eq]; ring

/-! ### 3.2B: Eigenvalues `barLam`, Order `ksLt`, `EigVal`, 1-Dim Eigenspaces & `Symmetry` -/

def compFinsupp {N : ℕ} (a : Fin N → ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

@[simp]
lemma compFinsupp_apply {N : ℕ} (a : Fin N → ℕ) (i : Fin N) : compFinsupp a i = a i := rfl

lemma compFinsupp_eta {N : ℕ} (e : Fin N →₀ ℕ) : compFinsupp (fun i => e i) = e := by
  ext i; rfl

def StrictDom (a b : YoungDiagram) : Prop :=
  a.card = b.card ∧ DominatedBy a b ∧ a ≠ b

lemma StrictDom.irrefl (a : YoungDiagram) : ¬ StrictDom a a := fun h => h.2.2 rfl

lemma DominatedBy.antisymm {a b : YoungDiagram} (h1 : DominatedBy a b) (h2 : DominatedBy b a) : a = b := by
  apply ext_rowLen; intro i
  have hs1 := le_antisymm (h1 i) (h2 i)
  have hs2 := le_antisymm (h1 (i + 1)) (h2 (i + 1))
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hs2
  omega

lemma StrictDom.trans {a b c : YoungDiagram} (h1 : StrictDom a b) (h2 : StrictDom b c) :
    StrictDom a c := by
  refine ⟨h1.1.trans h2.1, fun j => (h1.2.1 j).trans (h2.2.1 j), fun heq => ?_⟩
  subst heq
  exact h1.2.2 (DominatedBy.antisymm h1.2.1 h2.2.1)

def invCount {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ a p.1 < a p.2)).card

def ksLt {N : ℕ} (a b : Fin N → ℕ) : Prop :=
  StrictDom (sortToShape (compFinsupp a)) (sortToShape (compFinsupp b)) ∨
    (sortToShape (compFinsupp a) = sortToShape (compFinsupp b) ∧ invCount b < invCount a)

lemma ksLt_irrefl {N : ℕ} (a : Fin N → ℕ) : ¬ ksLt a a := by
  rintro (h | ⟨_, h⟩)
  · exact h.irrefl
  · exact lt_irrefl _ h

lemma ksLt_trans {N : ℕ} {a b c : Fin N → ℕ} (h1 : ksLt a b) (h2 : ksLt b c) : ksLt a c := by
  rcases h1 with h1 | ⟨he1, hi1⟩
  · rcases h2 with h2 | ⟨he2, _⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (he2 ▸ h1)
  · rcases h2 with h2 | ⟨he2, hi2⟩
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hi2.trans hi1⟩

lemma exists_ksLt_maximal {N : ℕ} {S : Finset (Fin N → ℕ)} (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ ksLt a b := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert x T hx ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm_max⟩ := ih hT
      by_cases hmx : ksLt m x
      · refine ⟨x, Finset.mem_insert_self _ _, fun b hb hxb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact ksLt_irrefl _ hxb
        · exact hm_max b hbT (ksLt_trans hmx hxb)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun b hb hmb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact hmx hmb
        · exact hm_max b hbT hmb
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by rw [Finset.mem_singleton.mp hb]; exact ksLt_irrefl x⟩

lemma sortToShape_comp_perm {N : ℕ} (a : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    sortToShape (compFinsupp (a ∘ σ)) = sortToShape (compFinsupp a) := by
  obtain ⟨τ1, hτ1⟩ := perm_of_sortToShape (compFinsupp (a ∘ σ))
  obtain ⟨τ2, hτ2⟩ := perm_of_sortToShape (compFinsupp a)
  apply ext_rowLen; intro i
  by_cases hi : i < N
  · have hfun := antitone_eq_of_perm
      (fun _ _ h => (sortToShape (compFinsupp (a ∘ σ))).rowLen_anti _ _ h)
      (fun _ _ h => (sortToShape (compFinsupp a)).rowLen_anti _ _ h)
      (τ1.trans (σ.trans τ2.symm))
      (fun k => by
        have h1 := hτ1 k
        have h2 := hτ2 (τ2.symm (σ (τ1 k)))
        simp only [Equiv.apply_symm_apply, Equiv.trans_apply, compFinsupp_apply, Function.comp_apply] at h1 h2 ⊢
        rw [← h1, ← h2])
    exact congr_fun hfun ⟨i, hi⟩
  · have h1 : (sortToShape (compFinsupp (a ∘ σ))).rowLens.length ≤ i :=
      (sortToShape_rowLens_length_le _).trans (Nat.le_of_not_lt hi)
    have h2 : (sortToShape (compFinsupp a)).rowLens.length ≤ i :=
      (sortToShape_rowLens_length_le _).trans (Nat.le_of_not_lt hi)
    rw [rowLen_eq_zero_of_ge h1, rowLen_eq_zero_of_ge h2]

lemma sum_rowLen_ge_sum_subset {N : ℕ} (c : Fin N → ℕ) (S : Finset (Fin N)) :
    ∑ i ∈ S, c i ≤ ∑ r ∈ Finset.range S.card, (sortToShape (compFinsupp c)).rowLen r := by
  obtain ⟨σ, hσ⟩ := perm_of_sortToShape (compFinsupp c)
  let f : Fin N → ℕ := fun j => (sortToShape (compFinsupp c)).rowLen j.val
  have hf : Antitone f := fun _ _ h => (sortToShape (compFinsupp c)).rowLen_anti _ _ h
  let T : Finset (Fin N) := S.image σ.symm
  have hTcard : T.card = S.card := Finset.card_image_of_injective S σ.symm.injective
  have hsumS : ∑ i ∈ S, c i = ∑ j ∈ T, f j := by
    rw [Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hσ (σ.symm i); simpa [f] using this
  rw [hsumS, ← hTcard]
  by_cases hfull : T.card = N
  · have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hfull)
    rw [hfull, hTuniv, Fin.sum_univ_eq_sum_range]
  · have hlt : T.card < N := lt_of_le_of_ne (by simpa using Finset.card_le_univ T) hfull
    let I : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.val < T.card)
    have hIcard : I.card = T.card := by
      have hbij : I = (Finset.range T.card).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) hlt⟩) := by
        ext j; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Finset.mem_range, Subtype.exists]
        exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
    have hsumI : ∑ j ∈ I, f j = ∑ r ∈ Finset.range T.card, (sortToShape (compFinsupp c)).rowLen r := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
      · intro a _ b _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, lt_trans hr hlt⟩, by simp [I, hr], rfl⟩
      · intro _ _; rfl
    rw [← hsumI]
    let m : ℕ := f ⟨T.card, hlt⟩
    have hT_split : ∑ j ∈ T, f j = ∑ j ∈ T ∩ I, f j + ∑ j ∈ T \ I, f j := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T I), Finset.sdiff_union_inter]
    have hI_split : ∑ j ∈ I, f j = ∑ j ∈ I ∩ T, f j + ∑ j ∈ I \ T, f j := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter I T), Finset.sdiff_union_inter]
    rw [hT_split, hI_split, Finset.inter_comm I T]
    refine Nat.add_le_add_left ?_ _
    have hcard_diff : (T \ I).card = (I \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T I
      have h2 := Finset.card_sdiff_add_card_inter I T
      rw [Finset.inter_comm I T, hIcard] at h2; omega
    have hle1 : ∑ j ∈ T \ I, f j ≤ (T \ I).card * m := by
      calc ∑ j ∈ T \ I, f j ≤ ∑ _ ∈ T \ I, m := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hnotI : ¬ j.val < T.card := by
              have := (Finset.mem_sdiff.mp hj).2; simpa [I] using this
            exact hf (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hnotI))
        _ = (T \ I).card * m := by simp
    have hle2 : (I \ T).card * m ≤ ∑ j ∈ I \ T, f j := by
      calc (I \ T).card * m = ∑ _ ∈ I \ T, m := by simp
        _ ≤ ∑ j ∈ I \ T, f j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hI : j.val < T.card := by
              have := (Finset.mem_sdiff.mp hj).1; simpa [I] using this
            exact hf (Fin.mk_le_mk.mpr hI.le)
    rw [hcard_diff] at hle1; exact hle1.trans hle2

lemma strictDom_pinch {N : ℕ} (a : Fin N → ℕ) {u v : Fin N} (huv : u ≠ v) (hlt : a u < a v)
    {t : ℕ} (ht0 : 0 < t) (ht1 : t < a v - a u) :
    StrictDom
      (sortToShape (compFinsupp (Function.update (Function.update a u (a u + t)) v (a v - t))))
      (sortToShape (compFinsupp a)) := by
  let b : Fin N → ℕ := Function.update (Function.update a u (a u + t)) v (a v - t)
  have hbu : b u = a u + t := by simp [b, Function.update_of_ne huv]
  have hbv : b v = a v - t := by simp [b]
  have hb_other : ∀ i : Fin N, i ≠ u → i ≠ v → b i = a i := fun i hu hv => by
    simp [b, Function.update_of_ne hu, Function.update_of_ne hv]
  have hsum_eq : ∑ i : Fin N, b i = ∑ i : Fin N, a i := by
    have hpair : ∀ f : Fin N → ℕ, ∑ i : Fin N, f i =
        f u + f v + ∑ i ∈ (Finset.univ.erase u).erase v, f i := fun f => by
      have hu : u ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ u
      have hv : v ∈ (Finset.univ : Finset (Fin N)).erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hv]; ring
    rw [hpair b, hpair a, hbu, hbv]
    have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, b i = ∑ i ∈ (Finset.univ.erase u).erase v, a i :=
      Finset.sum_congr rfl fun i hi => hb_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hrest]; omega
  have hcard_eq : (sortToShape (compFinsupp b)).card = (sortToShape (compFinsupp a)).card := by
    rw [sortToShape_card, sortToShape_card, Finsupp.sum_fintype _ _ (fun _ => rfl),
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hsum_eq
  refine ⟨hcard_eq, ?_, ?_⟩
  · -- DominatedBy
    intro k
    by_cases hkN : N ≤ k
    · rw [← card_eq_sum_rowLen_range ((sortToShape_rowLens_length_le _).trans hkN),
          ← card_eq_sum_rowLen_range ((sortToShape_rowLens_length_le _).trans hkN), hcard_eq]
    · have hklt : k < N := Nat.lt_of_not_le hkN
      obtain ⟨σb, hσb⟩ := perm_of_sortToShape (compFinsupp b)
      let I : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.val < k)
      let S : Finset (Fin N) := I.image σb
      have hIcard : I.card = k := by
        have hbij : I = (Finset.range k).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) hklt⟩) := by
          ext j; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Finset.mem_range, Subtype.exists]
          exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
        rw [hbij, Finset.card_image_of_injective]; · simp
        · intro x y h; exact Subtype.ext (congr_arg Fin.val h)
      have hScard : S.card = k := by rw [Finset.card_image_of_injective _ σb.injective, hIcard]
      have hLHS : ∑ r ∈ Finset.range k, (sortToShape (compFinsupp b)).rowLen r = ∑ i ∈ S, b i := by
        rw [Finset.sum_image (fun _ _ _ _ h => σb.injective h)]
        refine (Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_).symm
        · intro j hj; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
        · intro x _ y _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨⟨r, lt_trans hr hklt⟩, by simp [I, hr], rfl⟩
        · intro j _; exact hσb j
      rw [hLHS]
      by_cases huv_mem : u ∈ S ∧ v ∉ S
      · let S' : Finset (Fin N) := insert v (S.erase u)
        have hS'card : S'.card = k := by
          have hv_not : v ∉ S.erase u := fun h => huv_mem.2 (Finset.mem_of_mem_erase h)
          have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huv_mem.1⟩
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem huv_mem.1, hScard]; omega
        have hle : ∑ i ∈ S, b i ≤ ∑ i ∈ S', a i := by
          have hv_not : v ∉ S.erase u := fun h => huv_mem.2 (Finset.mem_of_mem_erase h)
          rw [← Finset.add_sum_erase _ _ huv_mem.1, Finset.sum_insert hv_not, hbu]
          have hrest : ∑ i ∈ S.erase u, b i = ∑ i ∈ S.erase u, a i :=
            Finset.sum_congr rfl fun i hi => hb_other i (Finset.mem_erase.mp hi).1 (fun h => huv_mem.2 (h ▸ Finset.mem_of_mem_erase hi))
          rw [hrest]; omega
        exact hle.trans (hS'card ▸ sum_rowLen_ge_sum_subset a S')
      · have hle : ∑ i ∈ S, b i ≤ ∑ i ∈ S, a i := by
          by_cases huS : u ∈ S
          · have hvS : v ∈ S := by tauto
            have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvS⟩
            rw [← Finset.add_sum_erase _ _ huS, ← Finset.add_sum_erase _ _ hv_er,
                ← Finset.add_sum_erase S a huS, ← Finset.add_sum_erase (S.erase u) a hv_er, hbu, hbv]
            have hrest : ∑ i ∈ (S.erase u).erase v, b i = ∑ i ∈ (S.erase u).erase v, a i :=
              Finset.sum_congr rfl fun i hi => hb_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
            rw [hrest]; omega
          · refine Finset.sum_le_sum fun i hi => ?_
            have hiu : i ≠ u := fun h => huS (h ▸ hi)
            by_cases hiv : i = v
            · subst hiv; rw [hbv]; omega
            · rw [hb_other i hiu hiv]
        exact hle.trans (hScard ▸ sum_rowLen_ge_sum_subset a S)
  · -- Strict inequality via strict decrease of `∑ i, (c i)^2`!
    intro heq
    have hsq_sort : ∀ c : Fin N → ℕ, ∑ i : Fin N, (c i) ^ 2 =
        ∑ i : Fin N, ((sortToShape (compFinsupp c)).rowLen i.val) ^ 2 := fun c => by
      obtain ⟨σ, hσ⟩ := perm_of_sortToShape (compFinsupp c)
      rw [← Equiv.sum_comp σ (fun i => (c i) ^ 2)]
      exact Finset.sum_congr rfl fun i _ => congr_arg (· ^ 2) (hσ i)
    have hsq_eq : ∑ i : Fin N, (b i) ^ 2 = ∑ i : Fin N, (a i) ^ 2 := by
      rw [hsq_sort b, hsq_sort a, heq]
    have hpair : ∀ f : Fin N → ℕ, ∑ i : Fin N, (f i) ^ 2 =
        (f u) ^ 2 + (f v) ^ 2 + ∑ i ∈ (Finset.univ.erase u).erase v, (f i) ^ 2 := fun f => by
      have hu : u ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ u
      have hv : v ∈ (Finset.univ : Finset (Fin N)).erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hv]; ring
    rw [hpair b, hpair a, hbu, hbv] at hsq_eq
    have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, (b i) ^ 2 =
        ∑ i ∈ (Finset.univ.erase u).erase v, (a i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => congr_arg (· ^ 2)
        (hb_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1)
    rw [hrest] at hsq_eq
    have h2 : (a u + t) ^ 2 + (a v - t) ^ 2 = (a u) ^ 2 + (a v) ^ 2 := by omega
    have hlt_sq : (a u + t) ^ 2 + (a v - t) ^ 2 < (a u) ^ 2 + (a v) ^ 2 := by
      have hz1 : (a u : ℤ) + (t : ℤ) < (a v : ℤ) := by omega
      have hz2 : (0 : ℤ) < (t : ℤ) := by omega
      zify [show t ≤ a v by omega]
      nlinarith
    omega

lemma invCount_swap_gt {N : ℕ} (a : Fin N → ℕ) {u v : Fin N} (huv : u < v) (hav : a v < a u) :
    invCount a < invCount (a ∘ Equiv.swap u v) := by
  let b : Fin N → ℕ := a ∘ Equiv.swap u v
  have hbu : b u = a v := by simp [b]
  have hbv : b v = a u := by simp [b]
  have hbo : ∀ i : Fin N, i ≠ u → i ≠ v → b i = a i := fun i hu hv => by
    simp [b, Equiv.swap_apply_of_ne_of_ne hu hv]
  let f (c : Fin N → ℕ) (p : Fin N × Fin N) : ℕ := if p.1 < p.2 ∧ c p.1 < c p.2 then 1 else 0
  have hinv_eq : ∀ c : Fin N → ℕ, invCount c = ∑ p : Fin N × Fin N, f c p := fun c => by
    simp [invCount, f, Finset.sum_boole]
  rw [hinv_eq a, hinv_eq b]
  -- Partition `Fin N × Fin N` into 5 pairwise-disjoint pieces for pairs with `p.1 < p.2`
  have hsplit : ∀ c : Fin N → ℕ,
      ∑ p : Fin N × Fin N, f c p =
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v), f c p) +
        f c (u, v) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => i < u), (f c (i, u) + f c (i, v))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => v < j), (f c (u, j) + f c (v, j))) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin N => u < m ∧ m < v), (f c (u, m) + f c (m, v))) := by
    intro c
    -- Expand each of the 4 indexed sums back as sums over filtered subsets of `Fin N × Fin N`
    let A0 := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v)
    let A1 : Finset (Fin N × Fin N) := {(u, v)}
    let A2 := (Finset.univ.filter (fun i : Fin N => i < u)).image (fun i => (i, u)) ∪
              (Finset.univ.filter (fun i : Fin N => i < u)).image (fun i => (i, v))
    let A3 := (Finset.univ.filter (fun j : Fin N => v < j)).image (fun j => (u, j)) ∪
              (Finset.univ.filter (fun j : Fin N => v < j)).image (fun j => (v, j))
    let A4 := (Finset.univ.filter (fun m : Fin N => u < m ∧ m < v)).image (fun m => (u, m)) ∪
              (Finset.univ.filter (fun m : Fin N => u < m ∧ m < v)).image (fun m => (m, v))
    have hA1 : ∑ p ∈ A1, f c p = f c (u, v) := by simp [A1]
    have hA2 : ∑ p ∈ A2, f c p = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < u), (f c (i, u) + f c (i, v)) := by
      have hdisj : Disjoint ((Finset.univ.filter (fun i : Fin N => i < u)).image (fun i => (i, u)))
          ((Finset.univ.filter (fun i : Fin N => i < u)).image (fun i => (i, v))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
        exact ne_of_lt huv (Prod.mk.inj h2').2.symm
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
          Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.sum_add_distrib]
    have hA3 : ∑ p ∈ A3, f c p = ∑ j ∈ Finset.univ.filter (fun j : Fin N => v < j), (f c (u, j) + f c (v, j)) := by
      have hdisj : Disjoint ((Finset.univ.filter (fun j : Fin N => v < j)).image (fun j => (u, j)))
          ((Finset.univ.filter (fun j : Fin N => v < j)).image (fun j => (v, j))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j2, _, h2'⟩ := Finset.mem_image.mp h2
        exact ne_of_lt huv (Prod.mk.inj h2').1.symm
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.sum_add_distrib]
    have hA4 : ∑ p ∈ A4, f c p = ∑ m ∈ Finset.univ.filter (fun m : Fin N => u < m ∧ m < v), (f c (u, m) + f c (m, v)) := by
      have hdisj : Disjoint ((Finset.univ.filter (fun m : Fin N => u < m ∧ m < v)).image (fun m => (u, m)))
          ((Finset.univ.filter (fun m : Fin N => u < m ∧ m < v)).image (fun m => (m, v))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨m2, hm2, h2'⟩ := Finset.mem_image.mp h2
        have hmu : m2 = u := (Prod.mk.inj h2').1
        have hlt : u < m2 := (Finset.mem_filter.mp hm2).2.1
        exact ne_of_gt hlt hmu
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.sum_add_distrib]
    rw [← hA1, ← hA2, ← hA3, ← hA4]
    let U := (((A0 ∪ A1) ∪ A2) ∪ A3) ∪ A4
    have hd01 : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro p h0 h1
      rw [Finset.mem_singleton] at h1; subst h1
      exact (Finset.mem_filter.mp h0).2.1 rfl
    have hd012 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_union.mp h2 with h2 | h2 <;>
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
        have hiu : i < u := (Finset.mem_filter.mp hi).2
        rcases Finset.mem_union.mp h1 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; simp_all
        · rw [Finset.mem_singleton] at h1; exact ne_of_lt hiu (Prod.mk.inj h1).1
    have hd0123 : Disjoint ((A0 ∪ A1) ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro p h1 h3
      rcases Finset.mem_union.mp h3 with h3 | h3 <;>
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h3
        have hvj : v < j := (Finset.mem_filter.mp hj).2
        rcases Finset.mem_union.mp h1 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h0 | h1
          · have := (Finset.mem_filter.mp h0).2; simp_all
          · rw [Finset.mem_singleton] at h1; exact ne_of_gt hvj (Prod.mk.inj h1).2
        · rcases Finset.mem_union.mp h2 with h2 | h2 <;>
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
            have h2' := (Prod.mk.inj hi).2; subst h2'; omega
    have hd01234 : Disjoint (((A0 ∪ A1) ∪ A2) ∪ A3) A4 := by
      rw [Finset.disjoint_left]; intro p h1 h4
      rcases Finset.mem_union.mp h4 with h4 | h4 <;>
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h4
        have hm' := (Finset.mem_filter.mp hm).2
        rcases Finset.mem_union.mp h1 with h1 | h3
        · rcases Finset.mem_union.mp h1 with h1 | h2
          · rcases Finset.mem_union.mp h1 with h0 | h1
            · have := (Finset.mem_filter.mp h0).2; simp_all
            · rw [Finset.mem_singleton] at h1
              have hpeq := Prod.mk.inj h1
              have h1' : u.val < m.val := hm'.1; have h2' : m.val < v.val := hm'.2
              have h3' := congr_arg Fin.val hpeq.1; have h4' := congr_arg Fin.val hpeq.2
              omega
          · rcases Finset.mem_union.mp h2 with h2 | h2 <;>
            · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2
              have hiu : i.val < u.val := (Finset.mem_filter.mp hi).2
              have hpeq := Prod.mk.inj heq
              have h1' : u.val < m.val := hm'.1; have h2' : m.val < v.val := hm'.2
              have h3' := congr_arg Fin.val hpeq.1; have h4' := congr_arg Fin.val hpeq.2
              omega
        · rcases Finset.mem_union.mp h3 with h3 | h3 <;>
          · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h3
            have hvj : v.val < j.val := (Finset.mem_filter.mp hj).2
            have hpeq := Prod.mk.inj heq
            have h1' : u.val < m.val := hm'.1; have h2' : m.val < v.val := hm'.2
            have h3' := congr_arg Fin.val hpeq.1; have h4' := congr_arg Fin.val hpeq.2
            omega
    rw [← Finset.sum_union hd01, ← Finset.sum_union hd012, ← Finset.sum_union hd0123,
        ← Finset.sum_union hd01234]
    symm
    refine Finset.sum_subset (Finset.subset_univ U) fun p _ hpU => ?_
    by_cases hlt : p.1 < p.2
    · exfalso; apply hpU
      by_cases h1u : p.1 = u
      · by_cases h2v : p.2 = v
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Prod.ext h1u h2v)))))
        · by_cases h2lt : p.2 < v
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1u ▸ hlt, h2lt⟩, Prod.ext h1u.symm rfl⟩))
          · have hv2 : v < p.2 := lt_of_le_of_ne (le_of_not_gt h2lt) (Ne.symm h2v)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, Prod.ext h1u.symm rfl⟩)))
      · by_cases h1v : p.1 = v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1v ▸ hlt⟩, Prod.ext h1v.symm rfl⟩)))
        · by_cases h2u : p.2 = u
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2u ▸ hlt⟩, Prod.ext rfl h2u.symm⟩))))
          · by_cases h2v : p.2 = v
            · by_cases h1lt : p.1 < u
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1lt⟩, Prod.ext rfl h2v.symm⟩))))
              · have hu1 : u < p.1 := lt_of_le_of_ne (le_of_not_gt h1lt) (Ne.symm h1u)
                exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, h2v ▸ hlt⟩, Prod.ext rfl h2v.symm⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1u, h1v, h2u, h2v⟩))))
    · simp [f, hlt]
  rw [hsplit a, hsplit b]
  have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v), f a p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v), f b p :=
    Finset.sum_congr rfl fun p hp => by
      obtain ⟨h1u, h1v, h2u, h2v⟩ := (Finset.mem_filter.mp hp).2
      simp [f, hbo p.1 h1u h1v, hbo p.2 h2u h2v]
  have h1 : f a (u, v) < f b (u, v) := by
    have hnot : ¬ a u < a v := not_lt.mpr hav.le
    simp [f, huv, hnot, hbu, hbv, hav]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < u), (f a (i, u) + f a (i, v)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < u), (f b (i, u) + f b (i, v)) :=
    Finset.sum_congr rfl fun i hi => by
      have hiu : i < u := (Finset.mem_filter.mp hi).2
      have hiv : i < v := lt_trans hiu huv
      simp only [f, hiu, hiv, true_and, hbu, hbv, hbo i (ne_of_lt hiu) (ne_of_lt hiv)]
      omega
  have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => v < j), (f a (u, j) + f a (v, j)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => v < j), (f b (u, j) + f b (v, j)) :=
    Finset.sum_congr rfl fun j hj => by
      have hvj : v < j := (Finset.mem_filter.mp hj).2
      have huj : u < j := lt_trans huv hvj
      simp only [f, huj, hvj, true_and, hbu, hbv, hbo j (ne_of_gt huj) (ne_of_gt hvj)]
      omega
  have h4 : ∑ m ∈ Finset.univ.filter (fun m : Fin N => u < m ∧ m < v), (f a (u, m) + f a (m, v)) ≤
      ∑ m ∈ Finset.univ.filter (fun m : Fin N => u < m ∧ m < v), (f b (u, m) + f b (m, v)) :=
    Finset.sum_le_sum fun m hm => by
      obtain ⟨hum, hmv⟩ := (Finset.mem_filter.mp hm).2
      simp only [f, hum, hmv, true_and, hbu, hbv, hbo m (ne_of_gt hum) (ne_of_lt hmv)]
      split_ifs <;> omega
  omega

def kPrime (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => j < i ∧ lam i ≤ lam j)).card

def kDoublePrime (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => i < j ∧ lam i < lam j)).card

def barLamPoly (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : Polynomial ℚ :=
  Polynomial.X * Polynomial.C (lam i : ℚ) -
    Polynomial.C ((kPrime N lam i + kDoublePrime N lam i : ℕ) : ℚ)

def barLam (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) : Coefficient :=
  algebraMap (Polynomial ℚ) Coefficient (barLamPoly N lam i)

lemma barLam_eq (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) :
    barLam N lam i =
      (RatFunc.X : Coefficient) * (lam i : Coefficient) -
        ((kPrime N lam i : Coefficient) + (kDoublePrime N lam i : Coefficient)) := by
  simp [barLam, barLamPoly, map_sub, map_mul, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

lemma barLam_inj {N : ℕ} {lam mu : Fin N → ℕ} (h : barLam N lam = barLam N mu) : lam = mu := by
  funext i
  have hi := congr_fun h i
  have hpoly : barLamPoly N lam i = barLamPoly N mu i :=
    IsFractionRing.injective (Polynomial ℚ) Coefficient hi
  have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 1) hpoly
  simp only [barLamPoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C,
    Nat.one_ne_zero, ↓reduceIte, sub_zero] at hc
  exact Nat.cast_injective hc

lemma barLamPoly_eq_adj_sub_one {N : ℕ} (lam : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (heq : lam i = lam ⟨i.val + 1, hi⟩) :
    barLamPoly N lam ⟨i.val + 1, hi⟩ = barLamPoly N lam i - 1 := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hk' : kPrime N lam i' = kPrime N lam i + 1 := by
    unfold kPrime
    have hfilt : Finset.univ.filter (fun j : Fin N => j < i' ∧ lam i' ≤ lam j) =
        insert i (Finset.univ.filter (fun j : Fin N => j < i ∧ lam i ≤ lam j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, i', Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hji : j.val = i.val
        · exact Or.inl hji
        · exact Or.inr ⟨by omega, heq.symm ▸ h2⟩
      · rintro (hji | ⟨h1, h2⟩)
        · have hjeq : j = i := Fin.ext hji; subst hjeq; exact ⟨by omega, heq.symm.le⟩
        · exact ⟨by omega, heq ▸ h2⟩
    have hnot : i ∉ Finset.univ.filter (fun j : Fin N => j < i ∧ lam i ≤ lam j) := by simp
    rw [hfilt, Finset.card_insert_of_notMem hnot]
  have hk'' : kDoublePrime N lam i' = kDoublePrime N lam i := by
    unfold kDoublePrime
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, heq.symm ▸ h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hji' : j.val = i.val + 1
      · have hjeq : j = i' := Fin.ext hji'; subst hjeq; exact absurd h2 (by rw [heq]; exact lt_irrefl _)
      · exact ⟨by omega, heq ▸ h2⟩
  unfold barLamPoly
  rw [← heq, hk', hk'']
  push_cast
  rw [← Polynomial.C_1]
  simp only [map_add, map_one]; ring

lemma barLam_eq_adj_no_match {N : ℕ} (lam : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (heq : lam i = lam ⟨i.val + 1, hi⟩) (mu : Fin N → ℕ) :
    (barLam N lam ∘ Equiv.swap i ⟨i.val + 1, hi⟩) ≠ barLam N mu := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  intro h
  have hmu_eq : mu = lam := by
    funext k
    have hk := congr_fun h k
    have hpoly : barLamPoly N lam (Equiv.swap i i' k) = barLamPoly N mu k :=
      IsFractionRing.injective (Polynomial ℚ) Coefficient hk
    have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 1) hpoly
    simp only [barLamPoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, sub_zero] at hc
    have hnat : lam (Equiv.swap i i' k) = mu k := Nat.cast_injective hc
    rw [← hnat]
    by_cases hki : k = i
    · rw [hki]; simp [i', heq]
    · by_cases hki' : k = i'
      · rw [hki']; simp [i', heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hki']
  subst mu
  have hi_eq := congr_fun h i
  simp only [Function.comp_apply, Equiv.swap_apply_left] at hi_eq
  have hpoly : barLamPoly N lam i' = barLamPoly N lam i :=
    IsFractionRing.injective (Polynomial ℚ) Coefficient hi_eq
  rw [barLamPoly_eq_adj_sub_one lam i hi heq] at hpoly
  have h10 : (-1 : Polynomial ℚ) = 0 := by linear_combination hpoly
  exact neg_ne_zero.mpr one_ne_zero h10

/-- `EigVal (a)` part 1 & 2: triangularity and diagonal eigenvalue of `ξ_i` on monomials in `ksLt`. -/
lemma cherednik_monomial_coeff_and_support {N : ℕ} (i : Fin N) (a : Fin N → ℕ) (c : Coefficient) :
    (cherednik N i (MvPolynomial.monomial (compFinsupp a) c)).coeff (compFinsupp a) = barLam N a i * c ∧
    ∀ e ∈ (cherednik N i (MvPolynomial.monomial (compFinsupp a) c)).support,
      e = compFinsupp a ∨ ksLt (fun l => e l) a := by
  have hX_mul : ∀ (g : Fin N → ℕ) (t : Fin N) (d : Coefficient),
      (MvPolynomial.X t : SymmetricPolynomial N) * MvPolynomial.monomial (compFinsupp g) d =
        MvPolynomial.monomial (compFinsupp (Function.update g t (g t + 1))) d := fun g t d => by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    apply congr_arg (fun d' => MvPolynomial.monomial d' d)
    ext l; simp only [Finsupp.add_apply, compFinsupp_apply]
    by_cases hlt : l = t
    · subst hlt; simp [Nat.add_comm]
    · simp [Function.update_of_ne hlt, Ne.symm hlt]
  -- Helper: update both `u` and `v` simultaneously matches `a ∘ Equiv.swap u v`
  have hupd_swap : ∀ (u v : Fin N), u ≠ v →
      Function.update (Function.update a u (a v)) v (a u) = a ∘ Equiv.swap u v := fun u v huv => by
    funext l
    by_cases hlv : l = v
    · subst hlv; simp
    · by_cases hlu : l = u
      · subst hlu; simp [Function.update_of_ne huv]
      · simp [Function.update_of_ne hlu, Function.update_of_ne hlv, Equiv.swap_apply_of_ne_of_ne hlu hlv]
  -- Helper for `j < i` term `Nij i j (X j * monomial a c)`
  have hlt_term : ∀ j : Fin N, j < i →
      (Nij i j (MvPolynomial.X j * MvPolynomial.monomial (compFinsupp a) c)).coeff (compFinsupp a) =
        (if a i ≤ a j then -c else 0) ∧
      ∀ e ∈ (Nij i j (MvPolynomial.X j * MvPolynomial.monomial (compFinsupp a) c)).support,
        e = compFinsupp a ∨ ksLt (fun l => e l) a := by
    intro j hji
    have hij : i ≠ j := ne_of_gt hji
    let a' : Fin N → ℕ := Function.update a j (a j + 1)
    have ha'i : a' i = a i := Function.update_of_ne hij _ a
    have ha'j : a' j = a j + 1 := Function.update_self j _ a
    have hupd_a' : ∀ (p q : ℕ),
        Function.update (Function.update a' i p) j q = Function.update (Function.update a i p) j q := fun p q => by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp
      · by_cases hli : l = i
        · subst hli; simp [Function.update_of_ne hij]
        · simp [a', Function.update_of_ne hlj, Function.update_of_ne hli]
    rw [hX_mul, Nij_monomial]
    have hNij_eq : NijMonom i j (compFinsupp a') c =
        if a j + 1 < a i then
          ∑ k ∈ Finset.range (a i - (a j + 1)),
            MvPolynomial.monomial (compFinsupp (Function.update (Function.update a' i (a i - 1 - k)) j (a j + 1 + k))) c
        else if a i < a j + 1 then
          - ∑ k ∈ Finset.range (a j + 1 - a i),
            MvPolynomial.monomial (compFinsupp (Function.update (Function.update a' i (a i + k)) j (a j + 1 - 1 - k))) c
        else 0 := by
      unfold NijMonom; rw [if_neg hij]
      simp only [compFinsupp_apply, ha'i, ha'j]; rfl
    rw [hNij_eq]
    by_cases h1 : a j + 1 < a i
    · rw [if_pos h1, if_neg (by omega : ¬ a i ≤ a j)]
      have hks : ∀ k ∈ Finset.range (a i - (a j + 1)),
          ksLt (Function.update (Function.update a' i (a i - 1 - k)) j (a j + 1 + k)) a := by
        intro k hk; rw [Finset.mem_range] at hk
        rw [hupd_a']
        have hcomm : Function.update (Function.update a i (a i - 1 - k)) j (a j + 1 + k) =
            Function.update (Function.update a j (a j + (k + 1))) i (a i - (k + 1)) := by
          funext l
          by_cases hlj : l = j
          · subst hlj; simp [Function.update_of_ne (Ne.symm hij)]; omega
          · by_cases hli : l = i
            · subst hli; simp [Function.update_of_ne hij]; omega
            · simp [Function.update_of_ne hlj, Function.update_of_ne hli]
        rw [hcomm]
        exact Or.inl (strictDom_pinch a (Ne.symm hij) (by omega) (by omega) (by omega))
      constructor
      · rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        exact ksLt_irrefl a (by
          have hk' := hks k hk
          have hf : Function.update (Function.update a' i (a i - 1 - k)) j (a j + 1 + k) = a := by
            funext l; exact congr_fun (congr_arg DFunLike.coe heq) l
          rwa [hf] at hk')
      · intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
        obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        rw [MvPolynomial.coeff_monomial] at hkne
        split_ifs at hkne with heq
        · right; subst heq; exact hks k hk
        · exact absurd rfl hkne
    · rw [if_neg h1]
      by_cases h2 : a i < a j + 1
      · rw [if_pos h2, if_pos (by omega : a i ≤ a j)]
        have h0 : Function.update (Function.update a' i (a i + 0)) j (a j + 1 - 1 - 0) = a := by
          rw [hupd_a']; funext l
          by_cases hlj : l = j
          · subst hlj; simp
          · by_cases hli : l = i
            · subst hli; simp [Function.update_of_ne hij]
            · simp [Function.update_of_ne hlj, Function.update_of_ne hli]
        have hks_pos : ∀ k ∈ Finset.range (a j + 1 - a i), 0 < k →
            ksLt (Function.update (Function.update a' i (a i + k)) j (a j + 1 - 1 - k)) a := by
          intro k hk hkpos; rw [Finset.mem_range] at hk
          rw [hupd_a']
          by_cases htop : k < a j - a i
          · have heq : a j + 1 - 1 - k = a j - k := by omega
            rw [heq]
            exact Or.inl (strictDom_pinch a hij (by omega) hkpos htop)
          · have hkeq : k = a j - a i := by omega
            have hsw : Function.update (Function.update a i (a i + k)) j (a j + 1 - 1 - k) = a ∘ Equiv.swap j i := by
              rw [show a i + k = a j by omega, show a j + 1 - 1 - k = a i by omega, hupd_swap i j hij, Equiv.swap_comm]
            rw [hsw]
            exact Or.inr ⟨sortToShape_comp_perm a (Equiv.swap j i), invCount_swap_gt a hji (by omega)⟩
        constructor
        · rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
          · rw [show compFinsupp (Function.update (Function.update a' i (a i + 0)) j (a j + 1 - 1 - 0)) = compFinsupp a by rw [h0]]
            rw [MvPolynomial.coeff_monomial, if_pos rfl]
          · intro k hk hk0
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have hk' := hks_pos k hk (Nat.pos_of_ne_zero hk0)
            have hf : Function.update (Function.update a' i (a i + k)) j (a j + 1 - 1 - k) = a := by
              funext l; exact congr_fun (congr_arg DFunLike.coe heq) l
            exact ksLt_irrefl a (by rwa [hf] at hk')
          · intro h0not; exact absurd (Finset.mem_range.mpr (by omega)) h0not
        · intro e he
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero, MvPolynomial.coeff_sum] at he
          obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          rw [MvPolynomial.coeff_monomial] at hkne
          split_ifs at hkne with heq
          · subst heq
            by_cases hk0 : k = 0
            · subst hk0; left; exact congr_arg compFinsupp h0
            · right; exact hks_pos k hk (Nat.pos_of_ne_zero hk0)
          · exact absurd rfl hkne
      · rw [if_neg h2, if_neg (by omega : ¬ a i ≤ a j)]
        simp
  -- Helper for `i < j` term `X j * Nij i j (monomial a c)`
  have hgt_term : ∀ j : Fin N, i < j →
      (MvPolynomial.X j * Nij i j (MvPolynomial.monomial (compFinsupp a) c)).coeff (compFinsupp a) =
        (if a i < a j then -c else 0) ∧
      ∀ e ∈ (MvPolynomial.X j * Nij i j (MvPolynomial.monomial (compFinsupp a) c)).support,
        e = compFinsupp a ∨ ksLt (fun l => e l) a := by
    intro j hij_lt
    have hij : i ≠ j := ne_of_lt hij_lt
    rw [Nij_monomial]
    have hNij_eq : NijMonom i j (compFinsupp a) c =
        if a j < a i then
          ∑ k ∈ Finset.range (a i - a j),
            MvPolynomial.monomial (compFinsupp (Function.update (Function.update a i (a i - 1 - k)) j (a j + k))) c
        else if a i < a j then
          - ∑ k ∈ Finset.range (a j - a i),
            MvPolynomial.monomial (compFinsupp (Function.update (Function.update a i (a i + k)) j (a j - 1 - k))) c
        else 0 := by
      unfold NijMonom; rw [if_neg hij]; rfl
    rw [hNij_eq]
    by_cases h1 : a j < a i
    · rw [if_pos h1, if_neg (by omega : ¬ a i < a j), Finset.mul_sum]
      have hterm : ∀ k : ℕ,
          (MvPolynomial.X j : SymmetricPolynomial N) *
            MvPolynomial.monomial (compFinsupp (Function.update (Function.update a i (a i - 1 - k)) j (a j + k))) c =
          MvPolynomial.monomial (compFinsupp (Function.update (Function.update a i (a i - 1 - k)) j (a j + k + 1))) c := fun k => by
        rw [hX_mul]; apply congr_arg (fun d => MvPolynomial.monomial (compFinsupp d) c); funext l
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [Function.update_of_ne hlj]
      have hks : ∀ k ∈ Finset.range (a i - a j),
          ksLt (Function.update (Function.update a i (a i - 1 - k)) j (a j + k + 1)) a := by
        intro k hk; rw [Finset.mem_range] at hk
        by_cases htop : k + 1 < a i - a j
        · have hcomm : Function.update (Function.update a i (a i - 1 - k)) j (a j + k + 1) =
              Function.update (Function.update a j (a j + (k + 1))) i (a i - (k + 1)) := by
            funext l
            by_cases hlj : l = j
            · subst hlj; simp [Function.update_of_ne (Ne.symm hij)]; omega
            · by_cases hli : l = i
              · subst hli; simp [Function.update_of_ne hij]; omega
              · simp [Function.update_of_ne hlj, Function.update_of_ne hli]
          rw [hcomm]
          exact Or.inl (strictDom_pinch a (Ne.symm hij) h1 (by omega) htop)
        · have hkeq : k + 1 = a i - a j := by omega
          have hsw : Function.update (Function.update a i (a i - 1 - k)) j (a j + k + 1) = a ∘ Equiv.swap i j := by
            rw [show a i - 1 - k = a j by omega, show a j + k + 1 = a i by omega, hupd_swap i j hij]
          rw [hsw]
          exact Or.inr ⟨sortToShape_comp_perm a (Equiv.swap i j), invCount_swap_gt a hij_lt h1⟩
      constructor
      · rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hterm k, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        have hk' := hks k hk
        have hf : Function.update (Function.update a i (a i - 1 - k)) j (a j + k + 1) = a := by
          funext l; exact congr_fun (congr_arg DFunLike.coe heq) l
        exact ksLt_irrefl a (by rwa [hf] at hk')
      · intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
        obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        rw [hterm k, MvPolynomial.coeff_monomial] at hkne
        split_ifs at hkne with heq
        · right; subst heq; exact hks k hk
        · exact absurd rfl hkne
    · rw [if_neg h1]
      by_cases h2 : a i < a j
      · rw [if_pos h2, if_pos h2, mul_neg, Finset.mul_sum]
        have hterm : ∀ k : ℕ,
            (MvPolynomial.X j : SymmetricPolynomial N) *
              MvPolynomial.monomial (compFinsupp (Function.update (Function.update a i (a i + k)) j (a j - 1 - k))) c =
            MvPolynomial.monomial (compFinsupp (Function.update (Function.update a i (a i + k)) j (a j - 1 - k + 1))) c := fun k => by
          rw [hX_mul]; apply congr_arg (fun d => MvPolynomial.monomial (compFinsupp d) c); funext l
          by_cases hlj : l = j
          · subst hlj; simp
          · simp [Function.update_of_ne hlj]
        have h0 : Function.update (Function.update a i (a i + 0)) j (a j - 1 - 0 + 1) = a := by
          funext l
          by_cases hlj : l = j
          · subst hlj; simp; omega
          · by_cases hli : l = i
            · subst hli; simp [Function.update_of_ne hij]
            · simp [Function.update_of_ne hlj, Function.update_of_ne hli]
        have hks_pos : ∀ k ∈ Finset.range (a j - a i), 0 < k →
            ksLt (Function.update (Function.update a i (a i + k)) j (a j - 1 - k + 1)) a := by
          intro k hk hkpos; rw [Finset.mem_range] at hk
          have heq : a j - 1 - k + 1 = a j - k := by omega
          rw [heq]
          exact Or.inl (strictDom_pinch a hij h2 hkpos hk)
        constructor
        · rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
          · rw [hterm 0, show compFinsupp (Function.update (Function.update a i (a i + 0)) j (a j - 1 - 0 + 1)) = compFinsupp a by rw [h0]]
            rw [MvPolynomial.coeff_monomial, if_pos rfl]
          · intro k hk hk0
            rw [hterm k, MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have hk' := hks_pos k hk (Nat.pos_of_ne_zero hk0)
            have hf : Function.update (Function.update a i (a i + k)) j (a j - 1 - k + 1) = a := by
              funext l; exact congr_fun (congr_arg DFunLike.coe heq) l
            exact ksLt_irrefl a (by rwa [hf] at hk')
          · intro h0not; exact absurd (Finset.mem_range.mpr (by omega)) h0not
        · intro e he
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero, MvPolynomial.coeff_sum] at he
          obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          rw [hterm k, MvPolynomial.coeff_monomial] at hkne
          split_ifs at hkne with heq
          · subst heq
            by_cases hk0 : k = 0
            · subst hk0; left; exact congr_arg compFinsupp h0
            · right; exact hks_pos k hk (Nat.pos_of_ne_zero hk0)
          · exact absurd rfl hkne
      · rw [if_neg h2, if_neg h2, mul_zero]; simp
  -- Combine all three parts of `cherednik`
  unfold cherednik
  constructor
  · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, eulerPoly_monomial, MvPolynomial.smul_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, if_pos rfl,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
          (Nij i j (MvPolynomial.X j * MvPolynomial.monomial (compFinsupp a) c)).coeff (compFinsupp a) =
        -(kPrime N a i : Coefficient) * c := by
      rw [Finset.sum_congr rfl fun j hj => (hlt_term j (Finset.mem_filter.mp hj).2).1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ.filter (fun j : Fin N => j < i)).filter (fun j : Fin N => a i ≤ a j) =
          Finset.univ.filter (fun j : Fin N => j < i ∧ a i ≤ a j) := by
        ext j; simp
      rw [hf]; change (kPrime N a i : Coefficient) * (-c) = _; ring
    have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (MvPolynomial.X j * Nij i j (MvPolynomial.monomial (compFinsupp a) c)).coeff (compFinsupp a) =
        -(kDoublePrime N a i : Coefficient) * c := by
      rw [Finset.sum_congr rfl fun j hj => (hgt_term j (Finset.mem_filter.mp hj).2).1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ.filter (fun j : Fin N => i < j)).filter (fun j : Fin N => a i < a j) =
          Finset.univ.filter (fun j : Fin N => i < j ∧ a i < a j) := by
        ext j; simp
      rw [hf]; change (kDoublePrime N a i : Coefficient) * (-c) = _; ring
    rw [hs1, hs2, barLam_eq]; simp only [compFinsupp_apply, smul_eq_mul]; ring
  · intro e he
    have he1 := MvPolynomial.support_add he
    rcases Finset.mem_union.mp he1 with he12 | he3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add he12) with he_eul | he2
      · rw [eulerPoly_monomial, MvPolynomial.smul_monomial, MvPolynomial.C_mul_monomial] at he_eul
        left; exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he_eul)
      · obtain ⟨j, hj, hje⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he2)
        exact (hlt_term j (Finset.mem_filter.mp hj).2).2 e hje
    · obtain ⟨j, hj, hje⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he3)
      exact (hgt_term j (Finset.mem_filter.mp hj).2).2 e hje

/-- Simultaneous eigenfunction predicate for Cherednik operators `ξ_0, ..., ξ_{N-1}`. -/
def IsCherednikEigen (N : ℕ) (ev : Fin N → Coefficient) (f : SymmetricPolynomial N) : Prop :=
  ∀ i : Fin N, cherednik N i f = MvPolynomial.C (ev i) * f

lemma cherednik_as_sum {N : ℕ} (i : Fin N) (f : SymmetricPolynomial N) :
    cherednik N i f = ∑ e ∈ f.support, cherednik N i (MvPolynomial.monomial e (f.coeff e)) := by
  conv_lhs => rw [f.as_sum]
  induction f.support using Finset.induction_on with
  | empty => simp [cherednik_zero]
  | insert e S he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he, cherednik_add, ih]

lemma cherednik_coeff_at_maximal {N : ℕ} (i : Fin N) (f : SymmetricPolynomial N) {e₀ : Fin N →₀ ℕ}
    (hmax : ∀ e ∈ f.support, ¬ ksLt (fun l => e₀ l) (fun l => e l)) :
    (cherednik N i f).coeff e₀ = barLam N (fun l => e₀ l) i * f.coeff e₀ := by
  rw [cherednik_as_sum, MvPolynomial.coeff_sum]
  by_cases he₀ : e₀ ∈ f.support
  · rw [Finset.sum_eq_single e₀]
    · have h := (cherednik_monomial_coeff_and_support i (fun l => e₀ l) (f.coeff e₀)).1
      simpa [compFinsupp_eta] using h
    · intro e he hne
      by_contra hnz
      have hmem : e₀ ∈ (cherednik N i (MvPolynomial.monomial e (f.coeff e))).support :=
        MvPolynomial.mem_support_iff.mpr hnz
      have hsupp := (cherednik_monomial_coeff_and_support i (fun l => e l) (f.coeff e)).2 e₀
        (by simpa [compFinsupp_eta] using hmem)
      rcases hsupp with rfl | hlt
      · exact hne (compFinsupp_eta e).symm
      · exact hmax e he hlt
    · intro hnot; exact absurd he₀ hnot
  · rw [MvPolynomial.notMem_support_iff.mp he₀, mul_zero]
    refine Finset.sum_eq_zero fun e he => ?_
    by_contra hnz
    have hmem : e₀ ∈ (cherednik N i (MvPolynomial.monomial e (f.coeff e))).support :=
      MvPolynomial.mem_support_iff.mpr hnz
    have hsupp := (cherednik_monomial_coeff_and_support i (fun l => e l) (f.coeff e)).2 e₀
      (by simpa [compFinsupp_eta] using hmem)
    rcases hsupp with rfl | hlt
    · exact he₀ (by simpa [compFinsupp_eta] using he)
    · exact hmax e he hlt

lemma cherednikEigen_zero_of_no_match {N : ℕ} {ev : Fin N → Coefficient} {f : SymmetricPolynomial N}
    (hf : IsCherednikEigen N ev f) (hno : ∀ lam : Fin N → ℕ, ev ≠ barLam N lam) : f = 0 := by
  by_contra hne
  have hsupp_ne : (f.support.image (fun e : Fin N →₀ ℕ => fun l => e l)).Nonempty :=
    Finset.Nonempty.image (MvPolynomial.support_nonempty.mpr hne) _
  obtain ⟨a₀, ha₀_img, ha₀_max⟩ := exists_ksLt_maximal hsupp_ne
  obtain ⟨e₀, he₀, ha₀_eq⟩ := Finset.mem_image.mp ha₀_img
  have hmax : ∀ e ∈ f.support, ¬ ksLt (fun l => e₀ l) (fun l => e l) := fun e he => by
    rw [ha₀_eq]; exact ha₀_max (fun l => e l) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  apply hno (fun l => e₀ l)
  funext i
  have h1 := congr_arg (MvPolynomial.coeff e₀) (hf i)
  rw [cherednik_coeff_at_maximal i f hmax, MvPolynomial.coeff_C_mul] at h1
  exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he₀) h1.symm

lemma cherednikEigen_support_and_leading {N : ℕ} {lam : Fin N → ℕ} {f : SymmetricPolynomial N}
    (hf : IsCherednikEigen N (barLam N lam) f) (hne : f ≠ 0) :
    (∀ e ∈ f.support, e = compFinsupp lam ∨ ksLt (fun l => e l) lam) ∧
    f.coeff (compFinsupp lam) ≠ 0 := by
  have hsupp : ∀ e ∈ f.support, e = compFinsupp lam ∨ ksLt (fun l => e l) lam := by
    let T := f.support.filter (fun e => ¬ (e = compFinsupp lam ∨ ksLt (fun l => e l) lam))
    by_contra hbad
    push_neg at hbad
    obtain ⟨eb, heb, hnb⟩ := hbad
    have hTne : (T.image (fun e : Fin N →₀ ℕ => fun l => e l)).Nonempty :=
      Finset.Nonempty.image ⟨eb, Finset.mem_filter.mpr ⟨heb, by tauto⟩⟩ _
    obtain ⟨a₀, ha₀_img, ha₀_max⟩ := exists_ksLt_maximal hTne
    obtain ⟨e₀, he₀T, ha₀_eq⟩ := Finset.mem_image.mp ha₀_img
    obtain ⟨he₀_supp, he₀_not⟩ := Finset.mem_filter.mp he₀T
    have hmax : ∀ e ∈ f.support, ¬ ksLt (fun l => e₀ l) (fun l => e l) := by
      intro e he hlt
      by_cases heT : e ∈ T
      · exact ha₀_max (fun l => e l) (Finset.mem_image.mpr ⟨e, heT, rfl⟩) (ha₀_eq ▸ hlt)
      · have hor : e = compFinsupp lam ∨ ksLt (fun l => e l) lam := by
          by_contra h; exact heT (Finset.mem_filter.mpr ⟨he, h⟩)
        rcases hor with rfl | hel
        · exact he₀_not (Or.inr hlt)
        · exact he₀_not (Or.inr (ksLt_trans hlt hel))
    have hbar : barLam N (fun l => e₀ l) = barLam N lam := by
      funext i
      have h1 := congr_arg (MvPolynomial.coeff e₀) (hf i)
      rw [cherednik_coeff_at_maximal i f hmax, MvPolynomial.coeff_C_mul] at h1
      exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he₀_supp) h1
    have haeq : (fun l => e₀ l) = lam := barLam_inj hbar
    exact he₀_not (Or.inl (by rw [← compFinsupp_eta e₀, haeq]))
  refine ⟨hsupp, ?_⟩
  intro hc0
  have hsupp_ne : (f.support.image (fun e : Fin N →₀ ℕ => fun l => e l)).Nonempty :=
    Finset.Nonempty.image (MvPolynomial.support_nonempty.mpr hne) _
  obtain ⟨a₀, ha₀_img, ha₀_max⟩ := exists_ksLt_maximal hsupp_ne
  obtain ⟨e₀, he₀, ha₀_eq⟩ := Finset.mem_image.mp ha₀_img
  have hmax : ∀ e ∈ f.support, ¬ ksLt (fun l => e₀ l) (fun l => e l) := fun e he => by
    rw [ha₀_eq]; exact ha₀_max (fun l => e l) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have hbar : barLam N (fun l => e₀ l) = barLam N lam := by
    funext i
    have h1 := congr_arg (MvPolynomial.coeff e₀) (hf i)
    rw [cherednik_coeff_at_maximal i f hmax, MvPolynomial.coeff_C_mul] at h1
    exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he₀) h1
  have haeq : (fun l => e₀ l) = lam := barLam_inj hbar
  have heq : e₀ = compFinsupp lam := by rw [← compFinsupp_eta e₀, haeq]
  exact MvPolynomial.mem_support_iff.mp he₀ (heq ▸ hc0)

lemma cherednikEigen_eq_smul {N : ℕ} {lam : Fin N → ℕ} {f g : SymmetricPolynomial N}
    (hf : IsCherednikEigen N (barLam N lam) f) (hg : IsCherednikEigen N (barLam N lam) g) (hg_ne : g ≠ 0) :
    f = MvPolynomial.C (f.coeff (compFinsupp lam) / g.coeff (compFinsupp lam)) * g := by
  let c : Coefficient := f.coeff (compFinsupp lam) / g.coeff (compFinsupp lam)
  let h : SymmetricPolynomial N := f - MvPolynomial.C c * g
  have hh_eig : IsCherednikEigen N (barLam N lam) h := fun i => by
    dsimp only [h]; rw [cherednik_sub, cherednik_C_mul, hf i, hg i]; ring
  have hg_lead : g.coeff (compFinsupp lam) ≠ 0 := (cherednikEigen_support_and_leading hg hg_ne).2
  have hh_coeff : h.coeff (compFinsupp lam) = 0 := by
    dsimp only [h, c]
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, div_mul_cancel₀ _ hg_lead, sub_self]
  by_contra hne
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
  exact (cherednikEigen_support_and_leading hh_eig hh_ne).2 hh_coeff

/-- `Symmetry`: if `λ_i = λ_{i+1}`, then any simultaneous `barLam N λ`-eigenfunction is `s_i`-invariant. -/
lemma cherednikEigen_swap_eq_of_eq {N : ℕ} {lam : Fin N → ℕ} {f : SymmetricPolynomial N}
    (hf : IsCherednikEigen N (barLam N lam) f) (i : Fin N) (hi : i.val + 1 < N)
    (heq : lam i = lam ⟨i.val + 1, hi⟩) :
    swapPoly i ⟨i.val + 1, hi⟩ f = f := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let g : SymmetricPolynomial N := swapPoly i i' f - f
  have hbar_sub : barLam N lam i' = barLam N lam i - 1 := by
    unfold barLam; rw [barLamPoly_eq_adj_sub_one lam i hi heq, map_sub, map_one]
  have hg_eig : IsCherednikEigen N (barLam N lam ∘ Equiv.swap i i') g := by
    intro k
    dsimp only [g]
    rw [cherednik_sub]
    by_cases hki : k = i
    · subst k
      have h1 := cherednik_swap_left i hi f
      have h2 : cherednik N i (swapPoly i i' f) = swapPoly i i' (cherednik N i' f) + f := by
        linear_combination h1
      rw [h2, hf i', hf i, map_mul, show swapPoly i i' (MvPolynomial.C (barLam N lam i')) =
          MvPolynomial.C (barLam N lam i') from MvPolynomial.rename_C _ _]
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      have hC : (MvPolynomial.C (barLam N lam i') : SymmetricPolynomial N) = MvPolynomial.C (barLam N lam i) - 1 := by
        rw [hbar_sub, map_sub, map_one]
      rw [hC]; ring
    · by_cases hki' : k = i'
      · subst hki'
        have h1 := cherednik_swap_right i hi f
        have h2 : cherednik N i' (swapPoly i i' f) = swapPoly i i' (cherednik N i f) - f := by
          linear_combination h1
        rw [h2, hf i, hf i', map_mul, show swapPoly i i' (MvPolynomial.C (barLam N lam i)) =
            MvPolynomial.C (barLam N lam i) from MvPolynomial.rename_C _ _]
        simp only [Function.comp_apply, Equiv.swap_apply_right]
        have hC : (MvPolynomial.C (barLam N lam i') : SymmetricPolynomial N) = MvPolynomial.C (barLam N lam i) - 1 := by
          rw [hbar_sub, map_sub, map_one]
        rw [hC]; ring
      · rw [cherednik_swap_other i hi hki hki' f, hf k, map_mul,
            show swapPoly i i' (MvPolynomial.C (barLam N lam k)) = MvPolynomial.C (barLam N lam k) from
              MvPolynomial.rename_C _ _]
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hki']
        ring
  exact sub_eq_zero.mp (cherednikEigen_zero_of_no_match hg_eig (barLam_eq_adj_no_match lam i hi heq))

/-! ### 3.2C: Knop–Sahi `dBoxPoly`, `D_poly`, `F_poly`, `F_coeff_isCherednikEigen`, `LemA`, `Stable1`, `CoeffNS` -/

def armComp {N : ℕ} (lam : Fin N → ℕ) (i : Fin N) (j : ℕ) : ℕ :=
  lam i - (j + 1)

def legPrime (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin N => k < i ∧ j ≤ lam k ∧ lam k < lam i)).card

def legDoublePrime (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin N => i < k ∧ j < lam k ∧ lam k ≤ lam i)).card

def legComp (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) (j : ℕ) : ℕ :=
  legPrime N lam i j + legDoublePrime N lam i j

def dBoxPoly (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) (j : ℕ) : Polynomial ℚ :=
  Polynomial.X * Polynomial.C ((armComp lam i j + 1 : ℕ) : ℚ) +
    Polynomial.C ((legComp N lam i j + 1 : ℕ) : ℚ)

def D_poly (N : ℕ) (lam : Fin N → ℕ) : Polynomial ℚ :=
  ∏ i : Fin N, ∏ j ∈ Finset.range (lam i), dBoxPoly N lam i j

def D_coeff (N : ℕ) (lam : Fin N → ℕ) : Coefficient :=
  algebraMap (Polynomial ℚ) Coefficient (D_poly N lam)

lemma dBoxPoly_ne_zero (N : ℕ) (lam : Fin N → ℕ) (i : Fin N) (j : ℕ) :
    dBoxPoly N lam i j ≠ 0 := by
  intro h
  have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 1) h
  simp only [dBoxPoly, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C,
    Nat.one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] at hc
  exact_mod_cast Nat.succ_ne_zero (armComp lam i j) (Nat.cast_injective (R := ℚ) hc)

lemma D_poly_ne_zero (N : ℕ) (lam : Fin N → ℕ) : D_poly N lam ≠ 0 := by
  unfold D_poly
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => dBoxPoly_ne_zero N lam i j

lemma D_coeff_ne_zero (N : ℕ) (lam : Fin N → ℕ) : D_coeff N lam ≠ 0 := by
  intro h
  exact D_poly_ne_zero N lam (IsFractionRing.injective (Polynomial ℚ) Coefficient (by simpa [D_coeff] using h))

/-- `dPol` (0-indexed): `d_λ(i, 0) = bar_λ(i) + (i + 1) + #{k > i : 0 < λ_k}`. -/
lemma dBoxPoly_zero_eq {N : ℕ} (lam : Fin N → ℕ) (i : Fin N) (hi : 0 < lam i) :
    dBoxPoly N lam i 0 =
      barLamPoly N lam i +
        Polynomial.C ((i.val + 1 + (Finset.univ.filter (fun k : Fin N => i < k ∧ 0 < lam k)).card : ℕ) : ℚ) := by
  have harm : armComp lam i 0 + 1 = lam i := by unfold armComp; omega
  have hlt_card : (Finset.univ.filter (fun k : Fin N => k < i)).card = i.val := by
    have hbij : Finset.univ.filter (fun k : Fin N => k < i) =
        (Finset.range i.val).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) i.isLt⟩) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Finset.mem_range, Subtype.exists, Fin.lt_def]
      exact ⟨fun hk => ⟨k.val, hk, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
    rw [hbij, Finset.card_image_of_injective]; · simp
    · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
  have hlp : legPrime N lam i 0 + kPrime N lam i = i.val := by
    unfold legPrime kPrime
    rw [← hlt_card]
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin N => k < i ∧ 0 ≤ lam k ∧ lam k < lam i))
        (Finset.univ.filter (fun k : Fin N => k < i ∧ lam i ≤ lam k)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro h1; by_cases hle : lam i ≤ lam k
      · exact Or.inr ⟨h1, hle⟩
      · exact Or.inl ⟨h1, Nat.zero_le _, by omega⟩
  have hldp : legDoublePrime N lam i 0 + kDoublePrime N lam i =
      (Finset.univ.filter (fun k : Fin N => i < k ∧ 0 < lam k)).card := by
    unfold legDoublePrime kDoublePrime
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin N => i < k ∧ 0 < lam k ∧ lam k ≤ lam i))
        (Finset.univ.filter (fun k : Fin N => i < k ∧ lam i < lam k)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : lam k ≤ lam i
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, by omega⟩
  unfold dBoxPoly barLamPoly legComp
  rw [harm]
  have hnat : (legPrime N lam i 0 + legDoublePrime N lam i 0 + 1) + (kPrime N lam i + kDoublePrime N lam i) =
      i.val + 1 + (Finset.univ.filter (fun k : Fin N => i < k ∧ 0 < lam k)).card := by omega
  have hq : ((legPrime N lam i 0 + legDoublePrime N lam i 0 + 1 : ℕ) : ℚ) =
      ((i.val + 1 + (Finset.univ.filter (fun k : Fin N => i < k ∧ 0 < lam k)).card : ℕ) : ℚ) -
      ((kPrime N lam i + kDoublePrime N lam i : ℕ) : ℚ) := by
    have : ((legPrime N lam i 0 + legDoublePrime N lam i 0 + 1 : ℕ) : ℚ) +
        ((kPrime N lam i + kDoublePrime N lam i : ℕ) : ℚ) =
        ((i.val + 1 + (Finset.univ.filter (fun k : Fin N => i < k ∧ 0 < lam k)).card : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith
  rw [hq, map_sub]; ring

def lastNonzero {N : ℕ} (lam : Fin N → ℕ) (h : ∃ i : Fin N, lam i ≠ 0) : Fin N :=
  (Finset.univ.filter (fun i : Fin N => lam i ≠ 0)).max' (by
    obtain ⟨i, hi⟩ := h; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

lemma lastNonzero_ne_zero {N : ℕ} (lam : Fin N → ℕ) (h : ∃ i : Fin N, lam i ≠ 0) :
    lam (lastNonzero lam h) ≠ 0 := by
  unfold lastNonzero
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter (fun i : Fin N => lam i ≠ 0)) _)).2

lemma eq_zero_of_gt_lastNonzero {N : ℕ} (lam : Fin N → ℕ) (h : ∃ i : Fin N, lam i ≠ 0)
    (k : Fin N) (hk : lastNonzero lam h < k) : lam k = 0 := by
  by_contra hne
  have hle : k ≤ lastNonzero lam h :=
    Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
  exact not_lt.mpr hle hk

def lamStar {N : ℕ} (lam : Fin N → ℕ) (m₀ : Fin N) : Fin N → ℕ :=
  fun j =>
    if j.val = 0 then lam m₀ - 1
    else if j.val ≤ m₀.val then lam ⟨j.val - 1, by have := j.isLt; omega⟩
    else 0

lemma lamStar_eq_zero_of_gt {N : ℕ} (lam : Fin N → ℕ) (m₀ : Fin N) {j : Fin N} (hj : m₀ < j) :
    lamStar lam m₀ j = 0 := by
  have h0 : j.val ≠ 0 := by have : m₀.val < j.val := hj; omega
  have hle : ¬ j.val ≤ m₀.val := by have : m₀.val < j.val := hj; omega
  simp [lamStar, h0, hle]

lemma sum_lamStar_add_one {N : ℕ} (lam : Fin N → ℕ) (m₀ : Fin N)
    (hm₀ : lam m₀ ≠ 0) (hgt : ∀ k : Fin N, m₀ < k → lam k = 0) :
    (∑ j : Fin N, lamStar lam m₀ j) + 1 = ∑ j : Fin N, lam j := by
  have h0N : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m₀.isLt
  have hsum_cyc : ∑ j : Fin N, lam (cycPerm m₀ j) = ∑ j : Fin N, lam j :=
    Equiv.sum_comp (cycPerm m₀) lam
  have hpt : ∀ j : Fin N, lamStar lam m₀ j =
      if j = ⟨0, h0N⟩ then lam (cycPerm m₀ j) - 1 else lam (cycPerm m₀ j) := fun j => by
    unfold lamStar
    by_cases h0 : j.val = 0
    · have hj0 : j = ⟨0, h0N⟩ := Fin.ext h0
      rw [if_pos h0, if_pos hj0]; simp [hj0, cycPerm]
    · have hj0 : j ≠ ⟨0, h0N⟩ := fun h => h0 (congr_arg Fin.val h)
      rw [if_neg h0, if_neg hj0]
      by_cases hle : j.val ≤ m₀.val
      · rw [if_pos hle]; simp [cycPerm, h0, show j ≤ m₀ from Fin.le_def.mpr hle]
      · rw [if_neg hle]; simp only [cycPerm, Equiv.coe_fn_mk, h0, ↓reduceIte, hle]
        exact (hgt j (Fin.lt_def.mpr (by omega))).symm
  rw [Finset.sum_congr rfl fun j _ => hpt j]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0N⟩ : Fin N)),
      ← hsum_cyc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0N⟩ : Fin N))]
  rw [if_pos rfl]
  have hrest : ∑ j ∈ Finset.univ.erase (⟨0, h0N⟩ : Fin N),
        (if j = ⟨0, h0N⟩ then lam (cycPerm m₀ j) - 1 else lam (cycPerm m₀ j)) =
      ∑ j ∈ Finset.univ.erase (⟨0, h0N⟩ : Fin N), lam (cycPerm m₀ j) :=
    Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
  rw [hrest]
  have hcyc0 : lam (cycPerm m₀ ⟨0, h0N⟩) = lam m₀ := by simp [cycPerm]
  rw [hcyc0]; omega

lemma sum_lamStar_lt {N : ℕ} (lam : Fin N → ℕ) (m₀ : Fin N)
    (hm₀ : lam m₀ ≠ 0) (hgt : ∀ k : Fin N, m₀ < k → lam k = 0) :
    ∑ j : Fin N, lamStar lam m₀ j < ∑ j : Fin N, lam j := by
  have := sum_lamStar_add_one lam m₀ hm₀ hgt; omega

/-- Recursion identity for `D_poly`: `D_λ = d_λ(m₀, 0) * D_{λ*}`. -/
lemma D_poly_rec {N : ℕ} (lam : Fin N → ℕ) (m₀ : Fin N)
    (hm₀ : 0 < lam m₀) (hgt : ∀ k : Fin N, m₀ < k → lam k = 0) :
    D_poly N lam = dBoxPoly N lam m₀ 0 * D_poly N (lamStar lam m₀) := by
  have h0N : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m₀.isLt
  let ls := lamStar lam m₀
  have hls_gt : ∀ k : Fin N, m₀ < k → ls k = 0 := fun k hk => lamStar_eq_zero_of_gt lam m₀ hk
  have hls0 : ls ⟨0, h0N⟩ = lam m₀ - 1 := by simp [ls, lamStar]
  have hls_succ : ∀ (i : Fin N) (hi : i < m₀), ls ⟨i.val + 1, by have := m₀.isLt; have : i.val < m₀.val := hi; omega⟩ = lam i := by
    intro i hi; simp only [ls, lamStar, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hle : i.val + 1 ≤ m₀.val := by have : i.val < m₀.val := hi; omega
    simp [hle]
  -- 1) Boxes `(m₀, j + 1)` of `lam` match `(0, j)` of `ls`
  have hd_row0 : ∀ j : ℕ, j < lam m₀ - 1 → dBoxPoly N lam m₀ (j + 1) = dBoxPoly N ls ⟨0, h0N⟩ j := by
    intro j hj
    unfold dBoxPoly
    have harm : armComp lam m₀ (j + 1) = armComp ls ⟨0, h0N⟩ j := by
      unfold armComp; rw [hls0]; omega
    have hlp_ls : legPrime N ls ⟨0, h0N⟩ j = 0 := by
      unfold legPrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; simp [Fin.lt_def]
    have hldp_lam : legDoublePrime N lam m₀ (j + 1) = 0 := by
      unfold legDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; rintro ⟨hk, hlt, _⟩; rw [hgt k hk] at hlt; omega
    have hleg_eq : legPrime N lam m₀ (j + 1) = legDoublePrime N ls ⟨0, h0N⟩ j := by
      unfold legPrime legDoublePrime
      refine Finset.card_bij (fun k hk => ⟨k.val + 1, by
          have : k.val < m₀.val := (Finset.mem_filter.mp hk).2.1; have := m₀.isLt; omega⟩) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkm, hjk, hkl⟩ := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hls_succ k hkm, hls0]
        omega
      · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
      · intro k' hk'
        obtain ⟨hk0, hjk', hkl'⟩ := (Finset.mem_filter.mp hk').2
        have hk'le : k'.val ≤ m₀.val := by
          by_contra hbig
          have hgt' : m₀ < k' := Fin.lt_def.mpr (by omega)
          rw [hls_gt k' hgt'] at hjk'; omega
        have hk'pos : 0 < k'.val := hk0
        let k : Fin N := ⟨k'.val - 1, by have := k'.isLt; omega⟩
        have hkm : k < m₀ := Fin.lt_def.mpr (by simp only [k]; omega)
        have hk'eq : (⟨k.val + 1, by have := m₀.isLt; have : k.val < m₀.val := hkm; omega⟩ : Fin N) = k' :=
          Fin.ext (by simp only [k]; omega)
        have hlk : ls k' = lam k := by rw [← hk'eq, hls_succ k hkm]
        refine ⟨k, ?_, hk'eq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkm, true_and]
        rw [hlk] at hjk' hkl'; rw [hls0] at hkl'; omega
    rw [harm, legComp, legComp, hlp_ls, hldp_lam, zero_add, add_zero, hleg_eq]
  -- 2) Boxes `(i, j)` of `lam` (`i < m₀`) match `(i + 1, j)` of `ls`
  have hd_row_lt : ∀ (i : Fin N) (hi : i < m₀) (j : ℕ), j < lam i →
      dBoxPoly N lam i j = dBoxPoly N ls ⟨i.val + 1, by have := m₀.isLt; have : i.val < m₀.val := hi; omega⟩ j := by
    intro i hi j hj
    let i1 : Fin N := ⟨i.val + 1, by have := m₀.isLt; have : i.val < m₀.val := hi; omega⟩
    have hlsi1 : ls i1 = lam i := hls_succ i hi
    unfold dBoxPoly
    have harm : armComp lam i j = armComp ls i1 j := by unfold armComp; rw [hlsi1]
    -- Split `legPrime ls i1 j` into `{k' = 0}` + `{0 < k' < i1}`, and `legDoublePrime lam i j` into `{i < k < m₀}` + `{k = m₀}`
    have hcard_total : legComp N lam i j = legComp N ls i1 j := by
      unfold legComp legPrime legDoublePrime
      -- Map `k < i` to `k + 1` (which is `0 < k' < i1`)
      have hpart1 : (Finset.univ.filter (fun k : Fin N => k < i ∧ j ≤ lam k ∧ lam k < lam i)).card =
          (Finset.univ.filter (fun k' : Fin N => 0 < k'.val ∧ k' < i1 ∧ j ≤ ls k' ∧ ls k' < ls i1)).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val + 1, by
            have : k.val < i.val := (Finset.mem_filter.mp hk).2.1; have := i1.isLt; dsimp [i1] at this; omega⟩) ?_ ?_ ?_
        · intro k hk
          obtain ⟨hki, hjk, hkl⟩ := (Finset.mem_filter.mp hk).2
          have hkm : k < m₀ := lt_trans hki hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i1, hls_succ k hkm, hlsi1]
          exact ⟨Nat.succ_pos _, by have : k.val < i.val := hki; omega, hjk, hkl⟩
        · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
        · intro k' hk'
          obtain ⟨hk0, hki1, hjk', hkl'⟩ := (Finset.mem_filter.mp hk').2
          let k : Fin N := ⟨k'.val - 1, by have := k'.isLt; omega⟩
          have hki : k < i := Fin.lt_def.mpr (by simp only [k]; have : k'.val < i1.val := hki1; dsimp [i1] at this; omega)
          have hkm : k < m₀ := lt_trans hki hi
          have hk'eq : (⟨k.val + 1, by have := i1.isLt; have : k.val < i.val := hki; omega⟩ : Fin N) = k' :=
            Fin.ext (by simp only [k]; omega)
          have hlk : ls k' = lam k := by
            have h' : (⟨k.val + 1, by have := m₀.isLt; have : k.val < m₀.val := hkm; omega⟩ : Fin N) = k' :=
              Fin.ext (by simp only [k]; omega)
            rw [← h', hls_succ k hkm]
          refine ⟨k, ?_, hk'eq⟩
          rw [hlk] at hjk' hkl'; rw [hlsi1] at hkl'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hjk', hkl'⟩
      -- Map `i < k < m₀` to `k + 1` (which is `i1 < k' ≤ m₀`)
      have hpart2 : (Finset.univ.filter (fun k : Fin N => i < k ∧ k < m₀ ∧ j < lam k ∧ lam k ≤ lam i)).card =
          (Finset.univ.filter (fun k' : Fin N => i1 < k' ∧ j < ls k' ∧ ls k' ≤ ls i1)).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val + 1, by
            have : k.val < m₀.val := (Finset.mem_filter.mp hk).2.2.1; have := m₀.isLt; omega⟩) ?_ ?_ ?_
        · intro k hk
          obtain ⟨hik, hkm, hjk, hkl⟩ := (Finset.mem_filter.mp hk).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i1, hls_succ k hkm, hlsi1]
          exact ⟨by have : i.val < k.val := hik; omega, hjk, hkl⟩
        · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
        · intro k' hk'
          obtain ⟨hi1k', hjk', hkl'⟩ := (Finset.mem_filter.mp hk').2
          have hk'le : k'.val ≤ m₀.val := by
            by_contra hbig
            have hgt' : m₀ < k' := Fin.lt_def.mpr (by omega)
            rw [hls_gt k' hgt'] at hjk'; omega
          have hk'pos : 0 < k'.val := by have : i1.val < k'.val := hi1k'; dsimp [i1] at this; omega
          let k : Fin N := ⟨k'.val - 1, by have := k'.isLt; omega⟩
          have hkm : k < m₀ := Fin.lt_def.mpr (by simp only [k]; omega)
          have hik : i < k := Fin.lt_def.mpr (by simp only [k]; have : i1.val < k'.val := hi1k'; dsimp [i1] at this; omega)
          have hk'eq : (⟨k.val + 1, by have := m₀.isLt; have : k.val < m₀.val := hkm; omega⟩ : Fin N) = k' :=
            Fin.ext (by simp only [k]; omega)
          have hlk : ls k' = lam k := by rw [← hk'eq, hls_succ k hkm]
          refine ⟨k, ?_, hk'eq⟩
          rw [hlk] at hjk' hkl'; rw [hlsi1] at hkl'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hkm, hjk', hkl'⟩
      -- Split `legDoublePrime lam i j` at `k = m₀` and `legPrime ls i1 j` at `k' = 0`
      have hsplit_lam : (Finset.univ.filter (fun k : Fin N => i < k ∧ j < lam k ∧ lam k ≤ lam i)).card =
          (Finset.univ.filter (fun k : Fin N => i < k ∧ k < m₀ ∧ j < lam k ∧ lam k ≤ lam i)).card +
          (if j < lam m₀ ∧ lam m₀ ≤ lam i then 1 else 0) := by
        by_cases hcond : j < lam m₀ ∧ lam m₀ ≤ lam i
        · rw [if_pos hcond]
          have heq : Finset.univ.filter (fun k : Fin N => i < k ∧ j < lam k ∧ lam k ≤ lam i) =
              insert m₀ (Finset.univ.filter (fun k : Fin N => i < k ∧ k < m₀ ∧ j < lam k ∧ lam k ≤ lam i)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hik, hjk, hkl⟩
              by_cases hkm : k = m₀
              · exact Or.inl hkm
              · right; refine ⟨hik, ?_, hjk, hkl⟩
                by_contra hnot; have hgt' : m₀ < k := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hkm)
                rw [hgt k hgt'] at hjk; omega
            · rintro (rfl | ⟨hik, _, hjk, hkl⟩)
              · exact ⟨hi, hcond.1, hcond.2⟩
              · exact ⟨hik, hjk, hkl⟩
          rw [heq, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg hcond, add_zero]
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hik, hjk, hkl⟩
            have hkm_ne : k ≠ m₀ := fun h => hcond (h ▸ ⟨hjk, hkl⟩)
            have hkm : k < m₀ := by
              by_contra hnot; have hgt' : m₀ < k := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hkm_ne)
              rw [hgt k hgt'] at hjk; omega
            exact ⟨hik, hkm, hjk, hkl⟩
          · rintro ⟨hik, _, hjk, hkl⟩; exact ⟨hik, hjk, hkl⟩
      have hsplit_ls : (Finset.univ.filter (fun k' : Fin N => k' < i1 ∧ j ≤ ls k' ∧ ls k' < ls i1)).card =
          (Finset.univ.filter (fun k' : Fin N => 0 < k'.val ∧ k' < i1 ∧ j ≤ ls k' ∧ ls k' < ls i1)).card +
          (if j < lam m₀ ∧ lam m₀ ≤ lam i then 1 else 0) := by
        have hiff : (j ≤ ls ⟨0, h0N⟩ ∧ ls ⟨0, h0N⟩ < ls i1) ↔ (j < lam m₀ ∧ lam m₀ ≤ lam i) := by
          rw [hls0, hlsi1]; omega
        by_cases hcond : j < lam m₀ ∧ lam m₀ ≤ lam i
        · rw [if_pos hcond]
          have hcond' := hiff.mpr hcond
          have heq : Finset.univ.filter (fun k' : Fin N => k' < i1 ∧ j ≤ ls k' ∧ ls k' < ls i1) =
              insert ⟨0, h0N⟩ (Finset.univ.filter (fun k' : Fin N => 0 < k'.val ∧ k' < i1 ∧ j ≤ ls k' ∧ ls k' < ls i1)) := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hk'i1, hjk', hkl'⟩
              by_cases hk0 : k' = ⟨0, h0N⟩
              · exact Or.inl hk0
              · exact Or.inr ⟨Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)), hk'i1, hjk', hkl'⟩
            · rintro (rfl | ⟨_, hk'i1, hjk', hkl'⟩)
              · exact ⟨Fin.mk_lt_mk.mpr (Nat.succ_pos _), hcond'.1, hcond'.2⟩
              · exact ⟨hk'i1, hjk', hkl'⟩
          rw [heq, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg hcond, add_zero]
          congr 1; ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk'i1, hjk', hkl'⟩
            have hk0 : k' ≠ ⟨0, h0N⟩ := fun h => hcond (hiff.mp (h ▸ ⟨hjk', hkl'⟩))
            exact ⟨Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)), hk'i1, hjk', hkl'⟩
          · rintro ⟨_, hk'i1, hjk', hkl'⟩; exact ⟨hk'i1, hjk', hkl'⟩
      omega
    rw [harm, hcard_total]
  -- Now compare the full products `D_poly N lam` and `dBoxPoly N lam m₀ 0 * D_poly N ls`
  unfold D_poly
  have hprod_lam_gt : ∀ i : Fin N, m₀ < i → ∏ j ∈ Finset.range (lam i), dBoxPoly N lam i j = 1 := fun i hi => by
    rw [hgt i hi]; simp
  have hprod_ls_gt : ∀ i : Fin N, m₀ < i → ∏ j ∈ Finset.range (ls i), dBoxPoly N ls i j = 1 := fun i hi => by
    rw [hls_gt i hi]; simp
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin N => i ≤ m₀)))
        (fun i _ hi => hprod_lam_gt i (lt_of_not_ge (by simpa using hi))),
      ← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin N => i ≤ m₀)))
        (fun i _ hi => hprod_ls_gt i (lt_of_not_ge (by simpa using hi)))]
  -- Split `lam` at `m₀` and `ls` at `0`
  have hle_m₀ : Finset.univ.filter (fun i : Fin N => i ≤ m₀) =
      insert m₀ (Finset.univ.filter (fun i : Fin N => i < m₀)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; exact le_iff_eq_or_lt
  have hle_0 : Finset.univ.filter (fun i : Fin N => i ≤ m₀) =
      insert ⟨0, h0N⟩ (Finset.univ.filter (fun i : Fin N => 0 < i.val ∧ i ≤ m₀)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  conv_lhs => rw [hle_m₀, Finset.prod_insert (by simp)]
  conv_rhs => rw [hle_0, Finset.prod_insert (by simp)]
  have hrow_m₀ : ∏ j ∈ Finset.range (lam m₀), dBoxPoly N lam m₀ j =
      dBoxPoly N lam m₀ 0 * ∏ j ∈ Finset.range (ls ⟨0, h0N⟩), dBoxPoly N ls ⟨0, h0N⟩ j := by
    rw [show lam m₀ = (lam m₀ - 1) + 1 by omega, Finset.prod_range_succ', hls0]
    rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j hj => hd_row0 j (Finset.mem_range.mp hj)
  have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i < m₀), ∏ j ∈ Finset.range (lam i), dBoxPoly N lam i j =
      ∏ i' ∈ Finset.univ.filter (fun i' : Fin N => 0 < i'.val ∧ i' ≤ m₀), ∏ j ∈ Finset.range (ls i'), dBoxPoly N ls i' j := by
    refine Finset.prod_bij (fun i hi => ⟨i.val + 1, by
        have : i.val < m₀.val := (Finset.mem_filter.mp hi).2; have := m₀.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢
      exact ⟨Nat.succ_pos _, by have : i.val < m₀.val := hi; omega⟩
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · intro i' hi'
      obtain ⟨h0, hle⟩ := (Finset.mem_filter.mp hi').2
      refine ⟨⟨i'.val - 1, by have := i'.isLt; omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      have : i'.val ≤ m₀.val := hle; omega
    · intro i hi
      have hlt : i < m₀ := (Finset.mem_filter.mp hi).2
      rw [hls_succ i hlt]
      exact Finset.prod_congr rfl fun j hj => hd_row_lt i hlt j (Finset.mem_range.mp hj)
  rw [hrow_m₀, hrest]; ring

/-- Knop–Sahi integral nonsymmetric Jack polynomial `F_λ ∈ ℚ[α][x_0, ..., x_{N-1}]`. -/
def F_poly (N : ℕ) (lam : Fin N → ℕ) : MvPolynomial (Fin N) (Polynomial ℚ) :=
  if h : ∃ i : Fin N, lam i ≠ 0 then
    let m₀ := lastNonzero lam h
    let d0 : Polynomial ℚ := barLamPoly N lam m₀ + Polynomial.C ((m₀.val + 1 : ℕ) : ℚ)
    let fstar := F_poly N (lamStar lam m₀)
    MvPolynomial.C d0 * PhiPoly m₀ fstar +
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => m₀ < k), PhiPoly k fstar
  else 1
termination_by ∑ i : Fin N, lam i
decreasing_by
  exact sum_lamStar_lt lam (lastNonzero lam h) (lastNonzero_ne_zero lam h) (eq_zero_of_gt_lastNonzero lam h)

def polyToCoeff (N : ℕ) : MvPolynomial (Fin N) (Polynomial ℚ) →+* SymmetricPolynomial N :=
  MvPolynomial.map (algebraMap (Polynomial ℚ) Coefficient)

def F_coeff (N : ℕ) (lam : Fin N → ℕ) : SymmetricPolynomial N :=
  polyToCoeff N (F_poly N lam)

lemma polyToCoeff_injective (N : ℕ) : Function.Injective (polyToCoeff N) :=
  MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial ℚ) Coefficient)

lemma polyToCoeff_PhiPoly {N : ℕ} (k : Fin N) (f : MvPolynomial (Fin N) (Polynomial ℚ)) :
    polyToCoeff N (PhiPoly k f) = PhiPoly k (polyToCoeff N f) := by
  simp only [PhiPoly, polyToCoeff, map_mul, MvPolynomial.map_X]
  congr 1
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c => simp [MvPolynomial.rename_monomial, MvPolynomial.map_monomial]

lemma polyToCoeff_swapPoly {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) (Polynomial ℚ)) :
    polyToCoeff N (swapPoly i j f) = swapPoly i j (polyToCoeff N f) := by
  simp only [swapPoly, polyToCoeff]
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c => simp [MvPolynomial.rename_monomial, MvPolynomial.map_monomial]

lemma F_poly_zero {N : ℕ} {lam : Fin N → ℕ} (h : ∀ i : Fin N, lam i = 0) :
    F_poly N lam = 1 := by
  conv_lhs => unfold F_poly
  rw [dif_neg (by push Not; exact h)]

lemma F_poly_rec {N : ℕ} {lam : Fin N → ℕ} (h : ∃ i : Fin N, lam i ≠ 0) :
    F_poly N lam =
      MvPolynomial.C (barLamPoly N lam (lastNonzero lam h) + Polynomial.C (((lastNonzero lam h).val + 1 : ℕ) : ℚ)) *
        PhiPoly (lastNonzero lam h) (F_poly N (lamStar lam (lastNonzero lam h))) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => lastNonzero lam h < k),
        PhiPoly k (F_poly N (lamStar lam (lastNonzero lam h))) := by
  conv_lhs => unfold F_poly
  rw [dif_pos h]

lemma F_coeff_rec {N : ℕ} {lam : Fin N → ℕ} (h : ∃ i : Fin N, lam i ≠ 0) :
    F_coeff N lam =
      MvPolynomial.C (barLam N lam (lastNonzero lam h) + (((lastNonzero lam h).val + 1 : ℕ) : Coefficient)) *
        PhiPoly (lastNonzero lam h) (F_coeff N (lamStar lam (lastNonzero lam h))) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => lastNonzero lam h < k),
        PhiPoly k (F_coeff N (lamStar lam (lastNonzero lam h))) := by
  unfold F_coeff
  rw [F_poly_rec h, map_add, map_mul, map_sum, polyToCoeff_PhiPoly]
  congr 1
  · congr 1
    simp only [polyToCoeff, MvPolynomial.map_C, map_add, barLam, Polynomial.C_eq_natCast, map_natCast]
  · exact Finset.sum_congr rfl fun k _ => polyToCoeff_PhiPoly k _

/-- Exact coefficient formula for `PhiPoly k f` at any exponent `e`. -/
lemma PhiPoly_coeff {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (f : MvPolynomial (Fin N) R)
    (e : Fin N →₀ ℕ) :
    (PhiPoly k f).coeff e =
      if e k = 0 then 0
      else f.coeff (compFinsupp (fun j : Fin N =>
        if j.val = 0 then e k - 1 else e (cycPerm k j))) := by
  unfold PhiPoly
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial d c =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hek : e k = 0
    · rw [if_pos hek, if_neg]
      intro h; have hk := congr_fun (congr_arg DFunLike.coe h) k
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hk; omega
    · rw [if_neg hek]
      have hiff : Finsupp.single k 1 + Finsupp.mapDomain (cycPerm k) d = e ↔
          d = compFinsupp (fun j : Fin N => if j.val = 0 then e k - 1 else e (cycPerm k j)) := by
        constructor
        · intro h; ext j; simp only [compFinsupp_apply]
          have hj := congr_fun (congr_arg DFunLike.coe h) (cycPerm k j)
          rw [Finsupp.add_apply, Finsupp.mapDomain_apply (cycPerm k).injective] at hj
          by_cases h0 : j.val = 0
          · have hck : cycPerm k j = k := by simp [cycPerm, h0]
            rw [hck, Finsupp.single_eq_same] at hj
            rw [if_pos h0]; omega
          · have hck : cycPerm k j ≠ k := fun hc => by
              have hinv := congr_arg (cycPerm k).symm hc
              rw [Equiv.symm_apply_apply] at hinv
              have h0' : ((cycPerm k).symm k).val = 0 := by simp [cycPerm]
              rw [← hinv] at h0'; exact h0 h0'
            rw [Finsupp.single_eq_of_ne hck, zero_add] at hj
            rw [if_neg h0, hj]
        · intro h; subst h; ext l; rw [Finsupp.add_apply]
          have hmd : Finsupp.mapDomain (cycPerm k)
              (compFinsupp (fun j : Fin N => if j.val = 0 then e k - 1 else e (cycPerm k j))) l =
              (if ((cycPerm k).symm l).val = 0 then e k - 1 else e l) := by
            conv_lhs => rw [show l = cycPerm k ((cycPerm k).symm l) from (Equiv.apply_symm_apply _ _).symm]
            rw [Finsupp.mapDomain_apply (cycPerm k).injective, compFinsupp_apply, Equiv.apply_symm_apply]
          rw [hmd]
          by_cases hlk : l = k
          · subst l
            have h0' : ((cycPerm k).symm k).val = 0 := by simp [cycPerm]
            rw [Finsupp.single_eq_same, if_pos h0']; omega
          · have h0' : ((cycPerm k).symm l).val ≠ 0 := by
              intro h0
              have hcyc0 : ∀ x : Fin N, x.val = 0 → cycPerm k x = k := fun x hx => by simp [cycPerm, hx]
              have h1 := hcyc0 ((cycPerm k).symm l) h0
              rw [Equiv.apply_symm_apply] at h1; exact hlk h1
            rw [Finsupp.single_eq_of_ne hlk, if_neg h0', zero_add]
      by_cases h : d = compFinsupp (fun j : Fin N => if j.val = 0 then e k - 1 else e (cycPerm k j))
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Leading coefficient of `F_poly`: `[x^λ] F_poly N λ = D_poly N λ`. -/
lemma F_poly_coeff_self (N : ℕ) (lam : Fin N → ℕ) :
    (F_poly N lam).coeff (compFinsupp lam) = D_poly N lam := by
  suffices h : ∀ d : ℕ, ∀ lam : Fin N → ℕ, (∑ i : Fin N, lam i) = d →
      (F_poly N lam).coeff (compFinsupp lam) = D_poly N lam from h _ lam rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lam hsum
    by_cases hne : ∃ i : Fin N, lam i ≠ 0
    · let m₀ := lastNonzero lam hne
      have hm₀ : 0 < lam m₀ := Nat.pos_of_ne_zero (lastNonzero_ne_zero lam hne)
      have hgt : ∀ k : Fin N, m₀ < k → lam k = 0 := fun k hk => eq_zero_of_gt_lastNonzero lam hne k hk
      rw [F_poly_rec hne, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => m₀ < k),
            (PhiPoly k (F_poly N (lamStar lam m₀))).coeff (compFinsupp lam) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [PhiPoly_coeff, compFinsupp_apply, hgt k (Finset.mem_filter.mp hk).2, if_pos rfl]
      rw [hsum0, add_zero, PhiPoly_coeff, compFinsupp_apply, if_neg (ne_of_gt hm₀)]
      have hls_eq : (fun j : Fin N => if j.val = 0 then lam m₀ - 1 else lam (cycPerm m₀ j)) = lamStar lam m₀ := by
        funext j; unfold lamStar
        by_cases h0 : j.val = 0
        · simp [h0]
        · by_cases hle : j.val ≤ m₀.val
          · simp [h0, hle, cycPerm, show j ≤ m₀ from Fin.le_def.mpr hle]
          · simp only [h0, ↓reduceIte, hle, cycPerm, Equiv.coe_fn_mk]
            exact hgt j (Fin.lt_def.mpr (by omega))
      simp only [compFinsupp_apply]
      change (barLamPoly N lam m₀ + Polynomial.C ((m₀.val + 1 : ℕ) : ℚ)) *
          (F_poly N (lamStar lam m₀)).coeff (compFinsupp (fun j => if j.val = 0 then lam m₀ - 1 else lam (cycPerm m₀ j))) = _
      rw [hls_eq, ih (∑ i, lamStar lam m₀ i) (by rw [← hsum]; exact sum_lamStar_lt lam m₀ (ne_of_gt hm₀) hgt) _ rfl]
      have hd0 : barLamPoly N lam m₀ + Polynomial.C ((m₀.val + 1 : ℕ) : ℚ) = dBoxPoly N lam m₀ 0 := by
        rw [dBoxPoly_zero_eq lam m₀ hm₀]
        have hemp : Finset.univ.filter (fun k : Fin N => m₀ < k ∧ 0 < lam k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _; rintro ⟨hk, hpos⟩; rw [hgt k hk] at hpos; omega
        rw [hemp, Finset.card_empty, add_zero]
      rw [hd0, D_poly_rec lam m₀ hm₀ hgt]
    · push_neg at hne
      rw [F_poly_zero hne]
      have h0 : compFinsupp lam = 0 := by ext i; simp [hne i]
      rw [h0, MvPolynomial.coeff_one, if_pos rfl]
      unfold D_poly
      exact (Finset.prod_eq_one fun i _ => by rw [hne i]; simp).symm

lemma F_coeff_coeff_self (N : ℕ) (lam : Fin N → ℕ) :
    (F_coeff N lam).coeff (compFinsupp lam) = D_coeff N lam := by
  unfold F_coeff polyToCoeff D_coeff
  rw [MvPolynomial.coeff_map, F_poly_coeff_self]

lemma F_coeff_ne_zero (N : ℕ) (lam : Fin N → ℕ) : F_coeff N lam ≠ 0 := by
  intro h
  have := congr_arg (MvPolynomial.coeff (compFinsupp lam)) h
  rw [F_coeff_coeff_self, MvPolynomial.coeff_zero] at this
  exact D_coeff_ne_zero N lam this

lemma swap_PhiPoly_lt {R : Type*} [CommRing R] {N : ℕ} {r k : Fin N} (hrk : r.val + 1 < k.val)
    (f : MvPolynomial (Fin N) R) :
    swapPoly r ⟨r.val + 1, by have := k.isLt; omega⟩ (PhiPoly k f) =
      PhiPoly k (swapPoly ⟨r.val + 1, by have := k.isLt; omega⟩ ⟨r.val + 2, by have := k.isLt; omega⟩ f) := by
  have hr1 : r.val + 1 < N := by have := k.isLt; omega
  have hr2 : r.val + 2 < N := by have := k.isLt; omega
  have hkr : k ≠ r := Fin.ne_of_val_ne (by omega)
  have hkr1 : k ≠ ⟨r.val + 1, hr1⟩ := Fin.ne_of_val_ne (by simp only; omega)
  simp only [PhiPoly, swapPoly, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_rename]
  rw [Equiv.swap_apply_of_ne_of_ne hkr hkr1]
  congr 1
  apply congr_arg (fun φ => MvPolynomial.rename φ f)
  funext j
  simp only [Function.comp_apply, cycPerm, Equiv.coe_fn_mk]
  by_cases hj0 : j.val = 0
  · have hne1 : j ≠ ⟨r.val + 1, hr1⟩ := Fin.ne_of_val_ne (by simp only; omega)
    have hne2 : j ≠ ⟨r.val + 2, hr2⟩ := Fin.ne_of_val_ne (by simp only; omega)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    simp only [hj0, ↓reduceIte]
    exact Equiv.swap_apply_of_ne_of_ne hkr hkr1
  · by_cases hj1 : j = ⟨r.val + 1, hr1⟩
    · subst j
      rw [Equiv.swap_apply_left]
      have h1_0 : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
      have h2_0 : r.val + 2 ≠ 0 := Nat.succ_ne_zero _
      have h1_le : r.val + 1 ≤ k.val := by omega
      have h2_le : r.val + 2 ≤ k.val := by omega
      simp only [h1_0, h2_0, ↓reduceIte, h1_le, h2_le]
      have hsub1 : (⟨r.val + 1 - 1, by omega⟩ : Fin N) = r := Fin.ext (by simp)
      have hsub2 : (⟨r.val + 2 - 1, by omega⟩ : Fin N) = ⟨r.val + 1, hr1⟩ := Fin.ext (by simp)
      rw [hsub1, hsub2, Equiv.swap_apply_left]
    · by_cases hj2 : j = ⟨r.val + 2, hr2⟩
      · subst j
        rw [Equiv.swap_apply_right]
        have h1_0 : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have h2_0 : r.val + 2 ≠ 0 := Nat.succ_ne_zero _
        have h1_le : r.val + 1 ≤ k.val := by omega
        have h2_le : r.val + 2 ≤ k.val := by omega
        simp only [h1_0, h2_0, ↓reduceIte, h1_le, h2_le]
        have hsub1 : (⟨r.val + 1 - 1, by omega⟩ : Fin N) = r := Fin.ext (by simp)
        have hsub2 : (⟨r.val + 2 - 1, by omega⟩ : Fin N) = ⟨r.val + 1, hr1⟩ := Fin.ext (by simp)
        rw [hsub1, hsub2, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        by_cases hjle : j.val ≤ k.val
        · simp only [hj0, ↓reduceIte, hjle]
          have hne_r : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin N) ≠ r :=
            Fin.ne_of_val_ne (by simp only; have : j.val ≠ r.val + 1 := fun h => hj1 (Fin.ext h); omega)
          have hne_r1 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin N) ≠ ⟨r.val + 1, hr1⟩ :=
            Fin.ne_of_val_ne (by simp only; have : j.val ≠ r.val + 2 := fun h => hj2 (Fin.ext h); omega)
          exact Equiv.swap_apply_of_ne_of_ne hne_r hne_r1
        · simp only [hj0, ↓reduceIte, hjle]
          have hne_r : j ≠ r := Fin.ne_of_val_ne (by omega)
          have hne_r1 : j ≠ ⟨r.val + 1, hr1⟩ := Fin.ne_of_val_ne (by simp only; omega)
          exact Equiv.swap_apply_of_ne_of_ne hne_r hne_r1

/-- Eigenvalue change under adjacent swap when `μ_r > μ_{r+1}`: `bar_{s_r μ} = bar_μ ∘ s_r`. -/
lemma barLam_swap_of_gt {N : ℕ} (mu : Fin N → ℕ) (r : Fin N) (hr : r.val + 1 < N)
    (hgt : mu ⟨r.val + 1, hr⟩ < mu r) :
    barLam N (mu ∘ Equiv.swap r ⟨r.val + 1, hr⟩) = barLam N mu ∘ Equiv.swap r ⟨r.val + 1, hr⟩ := by
  let r1 : Fin N := ⟨r.val + 1, hr⟩
  let σ : Equiv.Perm (Fin N) := Equiv.swap r r1
  funext k
  unfold barLam; apply congr_arg (algebraMap (Polynomial ℚ) Coefficient)
  unfold barLamPoly; simp only [Function.comp_apply]
  congr 1; congr 1; congr 1
  -- Show `kPrime (mu ∘ σ) k + kDoublePrime (mu ∘ σ) k = kPrime mu (σ k) + kDoublePrime mu (σ k)`
  by_cases hkr : k = r
  · subst k; simp only [Equiv.swap_apply_left]
    have h1 : kPrime N (mu ∘ σ) r + 1 = kPrime N mu r1 := by
      unfold kPrime
      have heq : Finset.univ.filter (fun j : Fin N => j < r1 ∧ mu r1 ≤ mu j) =
          insert r (Finset.univ.filter (fun j : Fin N => j < r ∧ mu r1 ≤ (mu ∘ σ) j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, r1, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hjr : j.val = r.val
          · exact Or.inl hjr
          · right; refine ⟨by omega, ?_⟩
            have hne1 : j ≠ r := Fin.ne_of_val_ne hjr
            have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using h2
        · rintro (hjr | ⟨h1, h2⟩)
          · have hje : j = r := Fin.ext hjr; subst hje; exact ⟨by omega, hgt.le⟩
          · have hne1 : j ≠ r := Fin.ne_of_val_ne (by omega)
            have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
            refine ⟨by omega, ?_⟩
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using h2
      rw [heq, Finset.card_insert_of_notMem (by simp)]
      have hμr : mu (σ r) = mu r1 := by simp [σ]
      simp only [Function.comp_apply, hμr]
    have h2 : kDoublePrime N (mu ∘ σ) r = kDoublePrime N mu r1 + 1 := by
      unfold kDoublePrime
      have heq : Finset.univ.filter (fun j : Fin N => r < j ∧ (mu ∘ σ) r < (mu ∘ σ) j) =
          insert r1 (Finset.univ.filter (fun j : Fin N => r1 < j ∧ mu r1 < mu j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, r1, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hjr1 : j.val = r.val + 1
          · exact Or.inl hjr1
          · right; refine ⟨by omega, ?_⟩
            have hne1 : j ≠ r := Fin.ne_of_val_ne (by omega)
            have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using h2
        · rintro (hjr1 | ⟨h1, h2⟩)
          · have hje : j = r1 := Fin.ext hjr1; subst hje
            simp only [Function.comp_apply, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact ⟨by simp only [r1]; omega, hgt⟩
          · have hne1 : j ≠ r := Fin.ne_of_val_ne (by omega)
            have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
            refine ⟨by omega, ?_⟩
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using h2
      rw [heq, Finset.card_insert_of_notMem (by simp)]
    change kPrime N (mu ∘ σ) r + kDoublePrime N (mu ∘ σ) r = kPrime N mu r1 + kDoublePrime N mu r1
    omega
  · by_cases hkr1 : k = r1
    · subst k; simp only [r1, σ, Equiv.swap_apply_right]
      have h1 : kPrime N (mu ∘ σ) r1 = kPrime N mu r := by
        unfold kPrime; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, r1, Function.comp_apply, σ, Equiv.swap_apply_right]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hjr : j.val = r.val
          · have hje : j = r := Fin.ext hjr; subst hje; rw [Equiv.swap_apply_left] at h2; omega
          · have hne1 : j ≠ r := Fin.ne_of_val_ne hjr
            have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at h2
            exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          have hne1 : j ≠ r := Fin.ne_of_val_ne (by omega)
          have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact ⟨by omega, h2⟩
      have h2 : kDoublePrime N (mu ∘ σ) r1 = kDoublePrime N mu r := by
        unfold kDoublePrime; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, r1, Function.comp_apply, σ, Equiv.swap_apply_right]
        constructor
        · rintro ⟨h1, h2⟩
          have hne1 : j ≠ r := Fin.ne_of_val_ne (by omega)
          have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at h2
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hjr1 : j.val = r.val + 1
          · have hje : j = r1 := Fin.ext hjr1; subst hje; dsimp only [r1] at h2; omega
          · have hne1 : j ≠ r := Fin.ne_of_val_ne (by omega)
            have hne2 : j ≠ r1 := Fin.ne_of_val_ne (by dsimp [r1]; omega)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact ⟨by omega, h2⟩
      change kPrime N (mu ∘ σ) r1 + kDoublePrime N (mu ∘ σ) r1 = kPrime N mu r + kDoublePrime N mu r
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hkr hkr1]
      have hσk : σ k = k := Equiv.swap_apply_of_ne_of_ne hkr hkr1
      have hlt_iff : ∀ j : Fin N, σ j < k ↔ j < k := fun j => by
        by_cases hjr : j = r
        · rw [hjr]; simp only [σ, Equiv.swap_apply_left, Fin.lt_def, r1]
          have : k.val ≠ r.val := fun h => hkr (Fin.ext h)
          have : k.val ≠ r.val + 1 := fun h => hkr1 (Fin.ext h); omega
        · by_cases hjr1 : j = r1
          · rw [hjr1]; simp only [σ, Equiv.swap_apply_right, Fin.lt_def, r1]
            have : k.val ≠ r.val := fun h => hkr (Fin.ext h)
            have : k.val ≠ r.val + 1 := fun h => hkr1 (Fin.ext h); omega
          · rw [Equiv.swap_apply_of_ne_of_ne hjr hjr1]
      have hgt_iff : ∀ j : Fin N, k < σ j ↔ k < j := fun j => by
        by_cases hjr : j = r
        · rw [hjr]; simp only [σ, Equiv.swap_apply_left, Fin.lt_def, r1]
          have : k.val ≠ r.val := fun h => hkr (Fin.ext h)
          have : k.val ≠ r.val + 1 := fun h => hkr1 (Fin.ext h); omega
        · by_cases hjr1 : j = r1
          · rw [hjr1]; simp only [σ, Equiv.swap_apply_right, Fin.lt_def, r1]
            have : k.val ≠ r.val := fun h => hkr (Fin.ext h)
            have : k.val ≠ r.val + 1 := fun h => hkr1 (Fin.ext h); omega
          · rw [Equiv.swap_apply_of_ne_of_ne hjr hjr1]
      have h1 : kPrime N (mu ∘ σ) k = kPrime N mu k := by
        unfold kPrime
        refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
        · intro j hj; obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
          simp only [Function.comp_apply, hσk] at hj2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_iff j).mpr hj1, hj2⟩
        · intro a _ b _ h; exact σ.injective h
        · intro j hj; obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨σ j, ?_, Equiv.swap_apply_self r r1 j⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_iff j).mpr hj1, ?_⟩
          simp only [Function.comp_apply, hσk]; dsimp only [σ]; rw [Equiv.swap_apply_self]; exact hj2
      have h2 : kDoublePrime N (mu ∘ σ) k = kDoublePrime N mu k := by
        unfold kDoublePrime
        refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
        · intro j hj; obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
          simp only [Function.comp_apply, hσk] at hj2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgt_iff j).mpr hj1, hj2⟩
        · intro a _ b _ h; exact σ.injective h
        · intro j hj; obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨σ j, ?_, Equiv.swap_apply_self r r1 j⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgt_iff j).mpr hj1, ?_⟩
          simp only [Function.comp_apply, hσk]; dsimp only [σ]; rw [Equiv.swap_apply_self]; exact hj2
      change kPrime N (mu ∘ σ) k + kDoublePrime N (mu ∘ σ) k = kPrime N mu k + kDoublePrime N mu k
      omega

/-- Universal Hecke intertwiner: if `h` is a `barLam (μ ∘ s_r)`-eigenfunction (`μ_r > μ_{r+1}`),
then `(x s_r + 1) h` is a `barLam μ`-eigenfunction with `x = bar_μ r - bar_μ (r + 1)`. -/
lemma cherednikEigen_intertwiner {N : ℕ} {mu : Fin N → ℕ} {r : Fin N} (hr : r.val + 1 < N)
    (hgt : mu ⟨r.val + 1, hr⟩ < mu r) {h : SymmetricPolynomial N}
    (hh : IsCherednikEigen N (barLam N (mu ∘ Equiv.swap r ⟨r.val + 1, hr⟩)) h) :
    IsCherednikEigen N (barLam N mu)
      (MvPolynomial.C (barLam N mu r - barLam N mu ⟨r.val + 1, hr⟩) * swapPoly r ⟨r.val + 1, hr⟩ h + h) := by
  let r1 : Fin N := ⟨r.val + 1, hr⟩
  let x : Coefficient := barLam N mu r - barLam N mu r1
  have hbar := barLam_swap_of_gt mu r hr hgt
  intro k
  rw [cherednik_add, cherednik_C_mul]
  by_cases hkr : k = r
  · subst k
    have h1 := cherednik_swap_left r hr h
    have h2 : cherednik N r (swapPoly r r1 h) = swapPoly r r1 (cherednik N r1 h) + h := by linear_combination h1
    have hhr : cherednik N r h = MvPolynomial.C (barLam N mu r1) * h := by
      have := hh r; rw [hbar] at this; simpa [r1] using this
    have hhr1 : cherednik N r1 h = MvPolynomial.C (barLam N mu r) * h := by
      have := hh r1; rw [hbar] at this; simpa [r1] using this
    rw [h2, hhr1, hhr, map_mul, show swapPoly r r1 (MvPolynomial.C (barLam N mu r)) =
        MvPolynomial.C (barLam N mu r) from MvPolynomial.rename_C _ _]
    have hxC : (MvPolynomial.C x : SymmetricPolynomial N) =
        MvPolynomial.C (barLam N mu r) - MvPolynomial.C (barLam N mu r1) := map_sub _ _ _
    linear_combination h * hxC
  · by_cases hkr1 : k = r1
    · subst k
      have h1 := cherednik_swap_right r hr h
      have h2 : cherednik N r1 (swapPoly r r1 h) = swapPoly r r1 (cherednik N r h) - h := by linear_combination h1
      have hhr : cherednik N r h = MvPolynomial.C (barLam N mu r1) * h := by
        have := hh r; rw [hbar] at this; simpa [r1] using this
      have hhr1 : cherednik N r1 h = MvPolynomial.C (barLam N mu r) * h := by
        have := hh r1; rw [hbar] at this; simpa [r1] using this
      rw [h2, hhr, hhr1, map_mul, show swapPoly r r1 (MvPolynomial.C (barLam N mu r1)) =
          MvPolynomial.C (barLam N mu r1) from MvPolynomial.rename_C _ _]
      have hxC : (MvPolynomial.C x : SymmetricPolynomial N) =
          MvPolynomial.C (barLam N mu r) - MvPolynomial.C (barLam N mu r1) := map_sub _ _ _
      linear_combination -h * hxC
    · have hhk : cherednik N k h = MvPolynomial.C (barLam N mu k) * h := by
        have := hh k; rw [hbar] at this
        have hkr1' : k ≠ ⟨r.val + 1, hr⟩ := hkr1
        simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hkr hkr1'] using this
      rw [cherednik_swap_other r hr hkr hkr1 h, hhk, map_mul,
          show swapPoly r r1 (MvPolynomial.C (barLam N mu k)) = MvPolynomial.C (barLam N mu k) from
            MvPolynomial.rename_C _ _]
      ring

/-- Main Knop–Sahi eigenfunction theorem: `F_coeff N λ` is a simultaneous `barLam N λ`-eigenfunction! -/
theorem F_coeff_isCherednikEigen (N : ℕ) (lam : Fin N → ℕ) :
    IsCherednikEigen N (barLam N lam) (F_coeff N lam) := by
  suffices h : ∀ d : ℕ, ∀ lam : Fin N → ℕ, (∑ i : Fin N, lam i) = d →
      IsCherednikEigen N (barLam N lam) (F_coeff N lam) from h _ lam rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lam hsum
    by_cases hne : ∃ i : Fin N, lam i ≠ 0
    · let m₀ := lastNonzero lam hne
      have hm₀ : 0 < lam m₀ := Nat.pos_of_ne_zero (lastNonzero_ne_zero lam hne)
      have hgt : ∀ k : Fin N, m₀ < k → lam k = 0 := fun k hk => eq_zero_of_gt_lastNonzero lam hne k hk
      have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m₀.isLt
      let lastN : Fin N := ⟨N - 1, by omega⟩
      let ls := lamStar lam m₀
      have hls_gt : ∀ k : Fin N, m₀ < k → ls k = 0 := fun k hk => lamStar_eq_zero_of_gt lam m₀ hk
      let Fstar := F_coeff N ls
      have hFstar_eig : IsCherednikEigen N (barLam N ls) Fstar :=
        ih (∑ i, ls i) (by rw [← hsum]; exact sum_lamStar_lt lam m₀ (ne_of_gt hm₀) hgt) ls rfl
      -- Define intermediate compositions `lamAt r` placing `lam m₀` at position `r ≥ m₀`
      let lamAt : Fin N → (Fin N → ℕ) := fun r j =>
        if j < m₀ then lam j else if j = r then lam m₀ else 0
      have hlamAt_m₀ : lamAt m₀ = lam := by
        funext j; dsimp only [lamAt]
        by_cases hjm : j < m₀
        · rw [if_pos hjm]
        · rw [if_neg hjm]
          by_cases hje : j = m₀
          · subst hje; rw [if_pos rfl]
          · rw [if_neg hje]; exact (hgt j (lt_of_le_of_ne (le_of_not_gt hjm) (Ne.symm hje))).symm
      -- Step 1: `PhiPoly lastN Fstar` is a `barLam N (lamAt lastN)`-eigenfunction!
      have hbar_sharp : ∀ i : Fin N,
          barLam N (lamAt lastN) i =
            if hi : i.val + 1 < N then barLam N ls ⟨i.val + 1, hi⟩
            else barLam N ls ⟨0, hN⟩ + RatFunc.X := by
        intro i
        by_cases hi : i.val + 1 < N
        · rw [dif_pos hi]
          unfold barLam; apply congr_arg (algebraMap (Polynomial ℚ) Coefficient); unfold barLamPoly
          let i1 : Fin N := ⟨i.val + 1, hi⟩
          have hi_ne_last : i ≠ lastN := Fin.ne_of_val_ne (by dsimp [lastN]; omega)
          have hval : lamAt lastN i = ls i1 := by
            dsimp only [lamAt, ls, lamStar]
            by_cases him : i < m₀
            · rw [if_pos him]; simp [i1, show i.val + 1 ≤ m₀.val by have : i.val < m₀.val := him; omega]
            · rw [if_neg him, if_neg hi_ne_last]
              have hnot : ¬ i.val + 1 ≤ m₀.val := by have : m₀.val ≤ i.val := le_of_not_gt him; omega
              simp [i1, hnot]
          rw [hval]; congr 1; congr 1; congr 1
          by_cases him : i < m₀
          · -- `i < m₀`: `kPrime (lamAt lastN) i + kDoublePrime (lamAt lastN) i = kPrime ls i1 + kDoublePrime ls i1`
            have hp1 : kPrime N (lamAt lastN) i =
                (Finset.univ.filter (fun j' : Fin N => 0 < j'.val ∧ j' < i1 ∧ ls i1 ≤ ls j')).card := by
              unfold kPrime
              refine Finset.card_bij (fun j hj => ⟨j.val + 1, by
                  have : j.val < i.val := (Finset.mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
              · intro j hj
                obtain ⟨hji, hle⟩ := (Finset.mem_filter.mp hj).2
                have hjm : j < m₀ := lt_trans hji him
                have hj1 : ls ⟨j.val + 1, by have : j.val < i.val := hji; omega⟩ = lam j := by
                  simp [ls, lamStar, show j.val + 1 ≤ m₀.val by have : j.val < m₀.val := hjm; omega]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i1, hj1, ← hval]
                exact ⟨Nat.succ_pos _, by have : j.val < i.val := hji; omega, by simpa [lamAt, hjm] using hle⟩
              · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
              · intro j' hj'
                obtain ⟨h0, hj'i1, hle⟩ := (Finset.mem_filter.mp hj').2
                let j : Fin N := ⟨j'.val - 1, by have := j'.isLt; omega⟩
                have hji : j < i := Fin.lt_def.mpr (by simp only [j]; have : j'.val < i1.val := hj'i1; dsimp [i1] at this; omega)
                have hjm : j < m₀ := lt_trans hji him
                have hj'eq : (⟨j.val + 1, by have : j.val < i.val := hji; omega⟩ : Fin N) = j' := Fin.ext (by simp only [j]; omega)
                have hlsj' : ls j' = lam j := by
                  rw [← hj'eq]; simp [ls, lamStar, show j.val + 1 ≤ m₀.val by have : j.val < m₀.val := hjm; omega]
                refine ⟨j, ?_, hj'eq⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hji, true_and, lamAt, hjm, ↓reduceIte]
                rwa [hlsj', ← hval] at hle
            have hp2 : (Finset.univ.filter (fun j : Fin N => i < j ∧ j < m₀ ∧ lamAt lastN i < lamAt lastN j)).card =
                kDoublePrime N ls i1 := by
              unfold kDoublePrime
              refine Finset.card_bij (fun j hj => ⟨j.val + 1, by
                  have : j.val < m₀.val := (Finset.mem_filter.mp hj).2.2.1; have := m₀.isLt; omega⟩) ?_ ?_ ?_
              · intro j hj
                obtain ⟨hij, hjm, hlt⟩ := (Finset.mem_filter.mp hj).2
                have hj1 : ls ⟨j.val + 1, by have : j.val < m₀.val := hjm; have := m₀.isLt; omega⟩ = lam j := by
                  simp [ls, lamStar, show j.val + 1 ≤ m₀.val by have : j.val < m₀.val := hjm; omega]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, i1, hj1, ← hval]
                exact ⟨by have : i.val < j.val := hij; omega, by simpa [lamAt, hjm] using hlt⟩
              · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
              · intro j' hj'
                obtain ⟨hi1j', hlt⟩ := (Finset.mem_filter.mp hj').2
                have hj'le : j'.val ≤ m₀.val := by
                  by_contra hbig
                  have hgt' : m₀ < j' := Fin.lt_def.mpr (by omega)
                  rw [hls_gt j' hgt'] at hlt; omega
                have hj'pos : 0 < j'.val := by have : i1.val < j'.val := hi1j'; dsimp [i1] at this; omega
                let j : Fin N := ⟨j'.val - 1, by have := j'.isLt; omega⟩
                have hjm : j < m₀ := Fin.lt_def.mpr (by simp only [j]; omega)
                have hij : i < j := Fin.lt_def.mpr (by simp only [j]; have : i1.val < j'.val := hi1j'; dsimp [i1] at this; omega)
                have hj'eq : (⟨j.val + 1, by have := m₀.isLt; have : j.val < m₀.val := hjm; omega⟩ : Fin N) = j' :=
                  Fin.ext (by simp only [j]; omega)
                have hlsj' : ls j' = lam j := by
                  rw [← hj'eq]; simp [ls, lamStar, show j.val + 1 ≤ m₀.val by have : j.val < m₀.val := hjm; omega]
                refine ⟨j, ?_, hj'eq⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, hjm, lamAt, ↓reduceIte, true_and]
                rwa [hlsj', ← hval] at hlt
            -- Extra contribution: `j = lastN` in `kDoublePrime (lamAt lastN) i` matches `j' = 0` in `kPrime ls i1`!
            have hcond_iff : (lamAt lastN i < lamAt lastN lastN) ↔ (ls i1 ≤ ls ⟨0, hN⟩) := by
              rw [hval]
              have hlast_val : lamAt lastN lastN = lam m₀ := by
                dsimp only [lamAt]
                by_cases hlm : lastN < m₀
                · exfalso; have := m₀.isLt; have : lastN.val < m₀.val := hlm; dsimp [lastN] at this; omega
                · simp [hlm]
              have hls0 : ls ⟨0, hN⟩ = lam m₀ - 1 := by simp [ls, lamStar]
              rw [hlast_val, hls0]; omega
            have hsp_lam : kDoublePrime N (lamAt lastN) i =
                (Finset.univ.filter (fun j : Fin N => i < j ∧ j < m₀ ∧ lamAt lastN i < lamAt lastN j)).card +
                (if lamAt lastN i < lamAt lastN lastN then 1 else 0) := by
              unfold kDoublePrime
              by_cases hc : lamAt lastN i < lamAt lastN lastN
              · rw [if_pos hc]
                have heq : Finset.univ.filter (fun j : Fin N => i < j ∧ lamAt lastN i < lamAt lastN j) =
                    insert lastN (Finset.univ.filter (fun j : Fin N => i < j ∧ j < m₀ ∧ lamAt lastN i < lamAt lastN j)) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  constructor
                  · rintro ⟨hij, hlt⟩
                    by_cases hjl : j = lastN
                    · exact Or.inl hjl
                    · right; refine ⟨hij, ?_, hlt⟩
                      by_contra hnot; simp only [lamAt, hnot, ↓reduceIte, hjl] at hlt; omega
                  · rintro (rfl | ⟨hij, _, hlt⟩)
                    · exact ⟨Fin.lt_def.mpr (by dsimp [lastN]; omega), hc⟩
                    · exact ⟨hij, hlt⟩
                rw [heq, Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                  intro _ hlm; have := m₀.isLt; have : lastN.val < m₀.val := hlm; dsimp [lastN] at this; omega)]
              · rw [if_neg hc, add_zero]; congr 1; ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hij, hlt⟩
                  have hjl : j ≠ lastN := fun h => hc (h ▸ hlt)
                  have hjm : j < m₀ := by by_contra hnot; simp only [lamAt, hnot, ↓reduceIte, hjl] at hlt; omega
                  exact ⟨hij, hjm, hlt⟩
                · rintro ⟨hij, _, hlt⟩; exact ⟨hij, hlt⟩
            have hsp_ls : kPrime N ls i1 =
                (Finset.univ.filter (fun j' : Fin N => 0 < j'.val ∧ j' < i1 ∧ ls i1 ≤ ls j')).card +
                (if ls i1 ≤ ls ⟨0, hN⟩ then 1 else 0) := by
              unfold kPrime
              by_cases hc : ls i1 ≤ ls ⟨0, hN⟩
              · rw [if_pos hc]
                have heq : Finset.univ.filter (fun j' : Fin N => j' < i1 ∧ ls i1 ≤ ls j') =
                    insert ⟨0, hN⟩ (Finset.univ.filter (fun j' : Fin N => 0 < j'.val ∧ j' < i1 ∧ ls i1 ≤ ls j')) := by
                  ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  constructor
                  · rintro ⟨hj'i1, hle⟩
                    by_cases hj0 : j' = ⟨0, hN⟩
                    · exact Or.inl hj0
                    · exact Or.inr ⟨Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h)), hj'i1, hle⟩
                  · rintro (rfl | ⟨_, hj'i1, hle⟩)
                    · exact ⟨Fin.mk_lt_mk.mpr (Nat.succ_pos _), hc⟩
                    · exact ⟨hj'i1, hle⟩
                rw [heq, Finset.card_insert_of_notMem (by simp)]
              · rw [if_neg hc, add_zero]; congr 1; ext j'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hj'i1, hle⟩
                  have hj0 : j' ≠ ⟨0, hN⟩ := fun h => hc (h ▸ hle)
                  exact ⟨Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h)), hj'i1, hle⟩
                · rintro ⟨_, hj'i1, hle⟩; exact ⟨hj'i1, hle⟩
            change kPrime N (lamAt lastN) i + kDoublePrime N (lamAt lastN) i = kPrime N ls i1 + kDoublePrime N ls i1
            rw [hsp_lam, hsp_ls, hp1, hp2]
            by_cases hc : lamAt lastN i < lamAt lastN lastN
            · rw [if_pos hc, if_pos (hcond_iff.mp hc)]; omega
            · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h))]; omega
          · -- `m₀ ≤ i < lastN`: both `lamAt lastN i = 0` and `ls i1 = 0`, both counts equal `i.val + 1`!
            have h0_lam : lamAt lastN i = 0 := by simp [lamAt, him, hi_ne_last]
            have h0_ls : ls i1 = 0 := by rw [← hval, h0_lam]
            have hk1 : kPrime N (lamAt lastN) i = i.val := by
              unfold kPrime
              have heq : Finset.univ.filter (fun j : Fin N => j < i ∧ lamAt lastN i ≤ lamAt lastN j) =
                  Finset.univ.filter (fun j : Fin N => j < i) := by
                ext j; simp [h0_lam]
              rw [heq]
              have hbij : Finset.univ.filter (fun j : Fin N => j < i) =
                  (Finset.range i.val).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) i.isLt⟩) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.lt_def]
                exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
              rw [hbij, Finset.card_image_of_injective]; · simp
              · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
            have hk2 : kDoublePrime N (lamAt lastN) i = 1 := by
              unfold kDoublePrime
              have heq : Finset.univ.filter (fun j : Fin N => i < j ∧ lamAt lastN i < lamAt lastN j) = {lastN} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h0_lam]
                constructor
                · rintro ⟨hij, hpos⟩
                  have hjnot : ¬ j < m₀ := fun h => him (lt_trans hij h)
                  by_contra hne_l; simp [lamAt, hjnot, hne_l] at hpos
                · rintro rfl
                  have hlast_not : ¬ lastN < m₀ := fun h => by
                    have := m₀.isLt; have : lastN.val < m₀.val := h; dsimp [lastN] at this; omega
                  exact ⟨Fin.lt_def.mpr (by dsimp [lastN]; omega), by simp [lamAt, hlast_not, hm₀]⟩
              rw [heq, Finset.card_singleton]
            have hk1' : kPrime N ls i1 = i.val + 1 := by
              unfold kPrime
              have heq : Finset.univ.filter (fun j : Fin N => j < i1 ∧ ls i1 ≤ ls j) =
                  Finset.univ.filter (fun j : Fin N => j < i1) := by ext j; simp [h0_ls]
              rw [heq]
              have hbij : Finset.univ.filter (fun j : Fin N => j < i1) =
                  (Finset.range i1.val).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) i1.isLt⟩) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.lt_def]
                exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
              rw [hbij, Finset.card_image_of_injective]; · simp [i1]
              · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
            have hk2' : kDoublePrime N ls i1 = 0 := by
              unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; rintro ⟨hi1j, hpos⟩
              have hm₀j : m₀ < j := Fin.lt_def.mpr (by
                have h1 : i.val + 1 < j.val := hi1j; have h2 : m₀.val ≤ i.val := le_of_not_gt him; omega)
              rw [hls_gt j hm₀j] at hpos; omega
            change kPrime N (lamAt lastN) i + kDoublePrime N (lamAt lastN) i = kPrime N ls i1 + kDoublePrime N ls i1
            omega
        · -- `i = lastN`
          rw [dif_neg hi]
          have hil : i = lastN := Fin.ext (by have := i.isLt; dsimp [lastN]; omega)
          subst hil
          have hlast_not : ¬ lastN < m₀ := fun h => by
            have := m₀.isLt; have : lastN.val < m₀.val := h; dsimp [lastN] at this; omega
          have hlast_val : lamAt lastN lastN = lam m₀ := by simp [lamAt, hlast_not]
          have hls0 : ls ⟨0, hN⟩ = lam m₀ - 1 := by simp [ls, lamStar]
          have hk2_last : kDoublePrime N (lamAt lastN) lastN = 0 := by
            unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; rintro ⟨hlt, _⟩; have := j.isLt; have : lastN.val < j.val := hlt; dsimp [lastN] at this; omega
          have hk1_0 : kPrime N ls ⟨0, hN⟩ = 0 := by
            unfold kPrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; simp [Fin.lt_def]
          have hk_eq : kPrime N (lamAt lastN) lastN = kDoublePrime N ls ⟨0, hN⟩ := by
            unfold kPrime kDoublePrime
            refine Finset.card_bij (fun j hj => ⟨j.val + 1, by
                have hjm : j < m₀ := by
                  by_contra hnot
                  have hne_l : j ≠ lastN := ne_of_lt (Finset.mem_filter.mp hj).2.1
                  have hle := (Finset.mem_filter.mp hj).2.2
                  simp only [lamAt, hnot, ↓reduceIte, hne_l, hlast_val] at hle; omega
                have := m₀.isLt; have : j.val < m₀.val := hjm; omega⟩) ?_ ?_ ?_
            · intro j hj
              obtain ⟨hjl, hle⟩ := (Finset.mem_filter.mp hj).2
              have hjm : j < m₀ := by
                by_contra hnot; have hne_l : j ≠ lastN := ne_of_lt hjl
                simp only [lamAt, hnot, ↓reduceIte, hne_l, hlast_val] at hle; omega
              have hlsj : ls ⟨j.val + 1, by have := m₀.isLt; have : j.val < m₀.val := hjm; omega⟩ = lam j := by
                simp [ls, lamStar, show j.val + 1 ≤ m₀.val by have : j.val < m₀.val := hjm; omega]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hlsj, hls0]
              rw [hlast_val] at hle; simp only [lamAt, hjm, ↓reduceIte] at hle
              exact ⟨Nat.succ_pos _, by omega⟩
            · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
            · intro j' hj'
              obtain ⟨hj0, hlt⟩ := (Finset.mem_filter.mp hj').2
              have hj'le : j'.val ≤ m₀.val := by
                by_contra hbig; have hgt' : m₀ < j' := Fin.lt_def.mpr (by omega)
                rw [hls_gt j' hgt'] at hlt; omega
              have hj'pos : 0 < j'.val := hj0
              let j : Fin N := ⟨j'.val - 1, by have := j'.isLt; omega⟩
              have hjm : j < m₀ := Fin.lt_def.mpr (by simp only [j]; omega)
              have hj'eq : (⟨j.val + 1, by have := m₀.isLt; have : j.val < m₀.val := hjm; omega⟩ : Fin N) = j' :=
                Fin.ext (by simp only [j]; omega)
              have hlsj' : ls j' = lam j := by
                rw [← hj'eq]; simp [ls, lamStar, show j.val + 1 ≤ m₀.val by have : j.val < m₀.val := hjm; omega]
              refine ⟨j, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlast_val, lamAt, hjm, ↓reduceIte]
                rw [hlsj', hls0] at hlt
                exact ⟨Fin.lt_def.mpr (by simp only [j, lastN]; have := m₀.isLt; omega), by omega⟩
              · exact hj'eq
          rw [barLam_eq, barLam_eq, hlast_val, hls0, hk2_last, hk1_0, hk_eq]
          have hcast : (lam m₀ : Coefficient) = ((lam m₀ - 1 : ℕ) : Coefficient) + 1 := by
            have : lam m₀ = (lam m₀ - 1) + 1 := by omega
            exact_mod_cast this
          rw [hcast]; ring
      have hPhi_eig : IsCherednikEigen N (barLam N (lamAt lastN)) (PhiPoly lastN Fstar) := by
        intro i
        rw [hbar_sharp i]
        by_cases hi : i.val + 1 < N
        · rw [dif_pos hi, cherednik_Phi_lt hN i hi Fstar, hFstar_eig ⟨i.val + 1, hi⟩, PhiPoly_C_mul]
        · rw [dif_neg hi]
          have hil : i = lastN := Fin.ext (by have := i.isLt; dsimp [lastN]; omega)
          subst hil
          rw [cherednik_Phi_last hN Fstar, hFstar_eig ⟨0, hN⟩, ← add_mul, ← map_add, PhiPoly_C_mul]
      -- Step 2: Walk `r` backwards from `lastN` down to `m₀`!
      let G : Fin N → SymmetricPolynomial N := fun r =>
        MvPolynomial.C (barLam N lam m₀ + ((r.val + 1 : ℕ) : Coefficient)) * PhiPoly r Fstar +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => r < k), PhiPoly k Fstar
      have hwalk : ∀ t : ℕ, (ht : m₀.val + t < N) →
          IsCherednikEigen N (barLam N (lamAt ⟨N - 1 - t, by omega⟩)) (G ⟨N - 1 - t, by omega⟩) := by
        intro t
        induction t with
        | zero =>
          intro _
          have heq : (⟨N - 1 - 0, by omega⟩ : Fin N) = lastN := Fin.ext (by simp [lastN])
          rw [heq]
          have hemp : Finset.univ.filter (fun k : Fin N => lastN < k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro k _; simp only [not_lt, Fin.le_def, lastN]; have := k.isLt; omega
          have hG : G lastN = MvPolynomial.C (barLam N lam m₀ + ((lastN.val + 1 : ℕ) : Coefficient)) * PhiPoly lastN Fstar := by
            simp [G, hemp]
          rw [hG]
          intro i; rw [cherednik_C_mul, hPhi_eig i]; ring
        | succ t ih =>
          intro ht
          let r : Fin N := ⟨N - 1 - (t + 1), by omega⟩
          have hr1_lt : r.val + 1 < N := by dsimp [r]; omega
          let r1 : Fin N := ⟨r.val + 1, hr1_lt⟩
          have hr1_eq : r1 = ⟨N - 1 - t, by omega⟩ := Fin.ext (by dsimp [r, r1]; omega)
          have hih : IsCherednikEigen N (barLam N (lamAt r1)) (G r1) := by
            rw [hr1_eq]; exact ih (by omega)
          have hrm : m₀ ≤ r := Fin.le_def.mpr (by simp only [r]; omega)
          have hr_not_lt : ¬ r < m₀ := not_lt.mpr hrm
          have hr1_not_lt : ¬ r1 < m₀ := not_lt.mpr (le_trans hrm (Fin.le_def.mpr (by simp only [r1]; omega)))
          have hr_ne_r1 : r ≠ r1 := Fin.ne_of_val_ne (by simp only [r1]; omega)
          have hswap_lamAt : lamAt r ∘ Equiv.swap r r1 = lamAt r1 := by
            funext j; simp only [Function.comp_apply, lamAt]
            by_cases hjm : j < m₀
            · have hjr : j ≠ r := ne_of_lt (lt_of_lt_of_le hjm hrm)
              have hjr1 : j ≠ r1 := ne_of_lt (lt_of_lt_of_le hjm (le_trans hrm (Fin.le_def.mpr (by simp only [r1]; omega))))
              rw [Equiv.swap_apply_of_ne_of_ne hjr hjr1, if_pos hjm, if_pos hjm]
            · by_cases hjr : j = r
              · subst j; simp [hr1_not_lt, hr_not_lt, hr_ne_r1, hr_ne_r1.symm]
              · by_cases hjr1 : j = r1
                · subst j; simp [hr_not_lt, hr1_not_lt]
                · rw [Equiv.swap_apply_of_ne_of_ne hjr hjr1, if_neg hjm, if_neg hjm, if_neg hjr, if_neg hjr1]
          have hgt_r : lamAt r r1 < lamAt r r := by
            simp [lamAt, hr_not_lt, hr1_not_lt, Fin.ne_of_val_ne (by dsimp [r1]; omega : r1.val ≠ r.val), hm₀]
          -- Compute `barLam N (lamAt r) r = barLam N lam m₀` and `barLam N (lamAt r) r1 = -(r.val + 1)`
          have hbar_r : barLam N (lamAt r) r = barLam N lam m₀ := by
            unfold barLam; apply congr_arg (algebraMap (Polynomial ℚ) Coefficient); unfold barLamPoly
            have hval : lamAt r r = lam m₀ := by simp [lamAt, hr_not_lt]
            rw [hval]; congr 1; congr 1; congr 1
            have hk1 : kPrime N (lamAt r) r = kPrime N lam m₀ := by
              unfold kPrime; congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval]
              constructor
              · rintro ⟨hjr, hle⟩
                have hjm : j < m₀ := by
                  by_contra hnot; have hne : j ≠ r := ne_of_lt hjr
                  simp [lamAt, hnot, hne] at hle; omega
                exact ⟨hjm, by simpa [lamAt, hjm] using hle⟩
              · rintro ⟨hjm, hle⟩
                exact ⟨lt_of_lt_of_le hjm hrm, by simpa [lamAt, hjm] using hle⟩
            have hk2 : kDoublePrime N (lamAt r) r = 0 := by
              unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; rintro ⟨hrj, hlt⟩
              have hjnot : ¬ j < m₀ := fun h => not_lt.mpr hrm (lt_trans hrj h)
              have hne : j ≠ r := ne_of_gt hrj
              simp [lamAt, hjnot, hne] at hlt
            have hk2' : kDoublePrime N lam m₀ = 0 := by
              unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; rintro ⟨hmj, hlt⟩; rw [hgt j hmj] at hlt; omega
            omega
          have hbar_r1 : barLam N (lamAt r) r1 = -((r.val + 1 : ℕ) : Coefficient) := by
            rw [barLam_eq]
            have hval : lamAt r r1 = 0 := by
              simp [lamAt, hr1_not_lt, Fin.ne_of_val_ne (by dsimp [r1]; omega : r1.val ≠ r.val)]
            have hk1 : kPrime N (lamAt r) r1 = r.val + 1 := by
              unfold kPrime
              have heq : Finset.univ.filter (fun j : Fin N => j < r1 ∧ lamAt r r1 ≤ lamAt r j) =
                  Finset.univ.filter (fun j : Fin N => j < r1) := by ext j; simp [hval]
              rw [heq]
              have hbij : Finset.univ.filter (fun j : Fin N => j < r1) =
                  (Finset.range r1.val).attach.image (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) r1.isLt⟩) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.lt_def]
                exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨t, ht, hteq⟩ => hteq ▸ ht⟩
              rw [hbij, Finset.card_image_of_injective]; · simp [r1]
              · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
            have hk2 : kDoublePrime N (lamAt r) r1 = 0 := by
              unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; rintro ⟨hr1j, hlt⟩
              have hjnot : ¬ j < m₀ := fun h => hr1_not_lt (lt_trans hr1j h)
              have hne : j ≠ r := Fin.ne_of_val_ne (by have : r1.val < j.val := hr1j; dsimp [r1] at this; omega)
              simp [lamAt, hjnot, hne] at hlt
            rw [hval, hk1, hk2]; simp
          have hinter := cherednikEigen_intertwiner hr1_lt hgt_r (by rw [hswap_lamAt]; exact hih)
          let x : Coefficient := barLam N lam m₀ + ((r.val + 1 : ℕ) : Coefficient)
          have hx_eq : barLam N (lamAt r) r - barLam N (lamAt r) r1 = x := by
            rw [hbar_r, hbar_r1]; ring
          rw [hx_eq] at hinter
          -- Show `C x * swapPoly r r1 (G r1) + G r1 = C (x + 1) * G r`!
          have hswap_Gr1 : swapPoly r r1 (G r1) =
              MvPolynomial.C (x + 1) * PhiPoly r Fstar +
                ∑ k ∈ Finset.univ.filter (fun k : Fin N => r1 < k), PhiPoly k Fstar := by
            dsimp only [G]
            have hcast1 : barLam N lam m₀ + ((r1.val + 1 : ℕ) : Coefficient) = x + 1 := by
              dsimp only [x, r1]; push_cast; ring
            rw [hcast1, map_add, map_mul, show swapPoly r r1 (MvPolynomial.C (x + 1)) = MvPolynomial.C (x + 1) from
                MvPolynomial.rename_C _ _, swap_PhiPoly_succ r hr1_lt Fstar, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hrk : r.val + 1 < k.val := (Finset.mem_filter.mp hk).2
            rw [swap_PhiPoly_lt hrk Fstar]
            congr 1
            -- `Fstar` is symmetric in `r + 1` and `r + 2` since `m₀ < r + 1 < r + 2`, so `ls (r+1) = ls (r+2) = 0`!
            have hr1_gt : m₀ < ⟨r.val + 1, by have := k.isLt; omega⟩ :=
              Fin.lt_def.mpr (by simp only; have : m₀.val ≤ r.val := hrm; omega)
            have hr2_gt : m₀ < ⟨r.val + 2, by have := k.isLt; omega⟩ :=
              Fin.lt_def.mpr (by simp only; have : m₀.val ≤ r.val := hrm; omega)
            have hls_eq : ls ⟨r.val + 1, by have := k.isLt; omega⟩ = ls ⟨r.val + 2, by have := k.isLt; omega⟩ := by
              rw [hls_gt _ hr1_gt, hls_gt _ hr2_gt]
            exact cherednikEigen_swap_eq_of_eq hFstar_eig ⟨r.val + 1, by have := k.isLt; omega⟩
              (by simp only; have := k.isLt; omega) hls_eq
          have hfilt_r : Finset.univ.filter (fun k : Fin N => r < k) =
              insert r1 (Finset.univ.filter (fun k : Fin N => r1 < k)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, r1, Fin.ext_iff]
            omega
          have hcomb : MvPolynomial.C x * swapPoly r r1 (G r1) + G r1 = MvPolynomial.C (x + 1) * G r := by
            rw [hswap_Gr1]
            dsimp only [G]
            have hcast1 : barLam N lam m₀ + ((r1.val + 1 : ℕ) : Coefficient) = x + 1 := by
              dsimp only [x, r1]; push_cast; ring
            rw [hcast1, hfilt_r, Finset.sum_insert (by simp)]
            change MvPolynomial.C x * (MvPolynomial.C (x + 1) * PhiPoly r Fstar + ∑ k with r1 < k, PhiPoly k Fstar) +
                (MvPolynomial.C (x + 1) * PhiPoly r1 Fstar + ∑ k with r1 < k, PhiPoly k Fstar) =
              MvPolynomial.C (x + 1) * (MvPolynomial.C x * PhiPoly r Fstar + (PhiPoly r1 Fstar + ∑ k with r1 < k, PhiPoly k Fstar))
            rw [show (MvPolynomial.C (x + 1) : SymmetricPolynomial N) = MvPolynomial.C x + 1 by rw [map_add, map_one]]
            ring
          rw [hcomb] at hinter
          -- Cancel the nonzero scalar `x + 1` (its `α`-coeff is `lam m₀ > 0`!)
          have hx1_ne : x + 1 ≠ 0 := by
            intro h0
            have hpoly : barLamPoly N lam m₀ + Polynomial.C ((r.val + 1 : ℕ) : ℚ) + 1 = 0 :=
              IsFractionRing.injective (Polynomial ℚ) Coefficient (by
                simpa [x, barLam, map_add, map_one, RatFunc.algebraMap_C] using h0)
            have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 1) hpoly
            simp only [barLamPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
              Polynomial.coeff_C, Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte, sub_zero, add_zero,
              Polynomial.coeff_zero] at hc
            exact ne_of_gt hm₀ (Nat.cast_injective (R := ℚ) hc)
          intro i
          have hi_eq := hinter i
          rw [cherednik_C_mul] at hi_eq
          have hC_ne : (MvPolynomial.C (x + 1) : SymmetricPolynomial N) ≠ 0 := by
            intro hc0; exact hx1_ne (MvPolynomial.C_eq_zero.mp hc0)
          apply mul_left_cancel₀ hC_ne
          rw [hi_eq]; ring
      -- Instantiate `hwalk` at `t = N - 1 - m₀.val`!
      have ht_lt : m₀.val + (N - 1 - m₀.val) < N := by have := m₀.isLt; omega
      have hfin := hwalk (N - 1 - m₀.val) ht_lt
      have hm₀_eq : (⟨N - 1 - (N - 1 - m₀.val), by omega⟩ : Fin N) = m₀ := Fin.ext (by simp only; have := m₀.isLt; omega)
      rw [hm₀_eq, hlamAt_m₀] at hfin
      have hG_m₀ : G m₀ = F_coeff N lam := by
        rw [F_coeff_rec hne]
      rwa [hG_m₀] at hfin
    · push Not at hne
      have hF1 : F_coeff N lam = 1 := by simp [F_coeff, F_poly_zero hne]
      rw [hF1]
      intro i
      have hbar0 : barLam N lam i = -((i.val : ℕ) : Coefficient) := by
        rw [barLam_eq, hne i]
        have hk1 : kPrime N lam i = i.val := by
          unfold kPrime
          have heq : Finset.univ.filter (fun j : Fin N => j < i ∧ lam i ≤ lam j) = Finset.univ.filter (fun j : Fin N => j < i) := by
            ext j; simp [hne i]
          rw [heq]
          have hbij : Finset.univ.filter (fun j : Fin N => j < i) =
              (Finset.range i.val).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) i.isLt⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.lt_def]
            exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
          rw [hbij, Finset.card_image_of_injective]; · simp
          · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
        have hk2 : kDoublePrime N lam i = 0 := by
          unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; simp [hne j]
        rw [hk1, hk2]; simp
      have hch1 : cherednik N i (1 : SymmetricPolynomial N) = MvPolynomial.C (-((i.val : ℕ) : Coefficient)) := by
        unfold cherednik
        have heul : eulerPoly i (1 : SymmetricPolynomial N) = 0 := by
          rw [← MvPolynomial.C_1]; exact eulerPoly_C i 1
        have hlt_s : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), Nij i j (MvPolynomial.X j * 1) =
            MvPolynomial.C (-((i.val : ℕ) : Coefficient)) := by
          have hterm : ∀ j : Fin N, j < i → Nij i j (MvPolynomial.X j * (1 : SymmetricPolynomial N)) = -1 := fun j hj => by
            rw [mul_one]
            apply mul_left_cancel₀ (X_sub_X_ne_zero (R := Coefficient) (ne_of_gt hj))
            rw [mul_X_sub_X_Nij]; simp [swapPoly]
          rw [Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun j : Fin N => j < i)).card = i.val := by
            have hbij : Finset.univ.filter (fun j : Fin N => j < i) =
                (Finset.range i.val).attach.image (fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) i.isLt⟩) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.lt_def]
              exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
            rw [hbij, Finset.card_image_of_injective]; · simp
            · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
          rw [hcard, map_neg, map_natCast]; ring
        have hgt_s : ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), MvPolynomial.X j * Nij i j (1 : SymmetricPolynomial N) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have h0 : Nij i j (1 : SymmetricPolynomial N) = 0 := by
            apply mul_left_cancel₀ (X_sub_X_ne_zero (R := Coefficient) (ne_of_lt (Finset.mem_filter.mp hj).2))
            rw [mul_X_sub_X_Nij, map_one, sub_self, mul_zero]
          rw [h0, mul_zero]
        rw [heul, hlt_s, hgt_s]; ring
      rw [hbar0, hch1, mul_one]

/-- `Symmetry` in `ℚ[α][x_0, ..., x_{N-1}]`. -/
lemma F_poly_swap_eq_of_eq {N : ℕ} {lam : Fin N → ℕ} (i : Fin N) (hi : i.val + 1 < N)
    (heq : lam i = lam ⟨i.val + 1, hi⟩) :
    swapPoly i ⟨i.val + 1, hi⟩ (F_poly N lam) = F_poly N lam := by
  apply polyToCoeff_injective N
  rw [polyToCoeff_swapPoly]
  exact cherednikEigen_swap_eq_of_eq (F_coeff_isCherednikEigen N lam) i hi heq

/-- `LemA` in `ℚ[α][x_0, ..., x_{N-1}]`: if `λ_i > λ_{i+1}`,
`D_{s_i λ} * x * F_λ = D_λ * (x s_i + 1) F_{s_i λ}` with `x = bar_λ i - bar_λ (i + 1)`. -/
lemma F_poly_LemA {N : ℕ} (lam : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (hgt : lam ⟨i.val + 1, hi⟩ < lam i) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let xp : Polynomial ℚ := barLamPoly N lam i - barLamPoly N lam i'
    let lam' : Fin N → ℕ := lam ∘ Equiv.swap i i'
    MvPolynomial.C (D_poly N lam' * xp) * F_poly N lam =
      MvPolynomial.C (D_poly N lam) * (MvPolynomial.C xp * swapPoly i i' (F_poly N lam') + F_poly N lam') := by
  intro i' xp lam'
  apply polyToCoeff_injective N
  simp only [map_mul, map_add, polyToCoeff_swapPoly]
  have hmap_C : ∀ p : Polynomial ℚ, polyToCoeff N (MvPolynomial.C p) = MvPolynomial.C (algebraMap (Polynomial ℚ) Coefficient p) :=
    fun p => MvPolynomial.map_C _ p
  simp only [hmap_C, xp, map_sub]
  rw [← map_sub (MvPolynomial.C : Coefficient →+* SymmetricPolynomial N)]
  change MvPolynomial.C (D_coeff N lam') * MvPolynomial.C (barLam N lam i - barLam N lam i') * F_coeff N lam =
    MvPolynomial.C (D_coeff N lam) *
      (MvPolynomial.C (barLam N lam i - barLam N lam i') * swapPoly i i' (F_coeff N lam') + F_coeff N lam')
  rw [← map_mul (MvPolynomial.C : Coefficient →+* SymmetricPolynomial N)]
  let rhs : SymmetricPolynomial N :=
    MvPolynomial.C (barLam N lam i - barLam N lam i') * swapPoly i i' (F_coeff N lam') + F_coeff N lam'
  have hrhs_eig : IsCherednikEigen N (barLam N lam) rhs :=
    cherednikEigen_intertwiner hi hgt (F_coeff_isCherednikEigen N lam')
  have hsmul := cherednikEigen_eq_smul hrhs_eig (F_coeff_isCherednikEigen N lam) (F_coeff_ne_zero N lam)
  -- Compute `rhs.coeff (compFinsupp lam)`
  have hnot_mem : (F_coeff N lam').coeff (compFinsupp lam) = 0 := by
    by_contra hnz
    have hsupp := (cherednikEigen_support_and_leading (F_coeff_isCherednikEigen N lam') (F_coeff_ne_zero N lam')).1
      (compFinsupp lam) (MvPolynomial.mem_support_iff.mpr hnz)
    have hlt_ks : ksLt lam' lam :=
      Or.inr ⟨sortToShape_comp_perm lam (Equiv.swap i i'), invCount_swap_gt lam (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) hgt⟩
    rcases hsupp with heq | hlt
    · have hfl : lam = lam' := by funext l; exact congr_fun (congr_arg DFunLike.coe heq) l
      exact ksLt_irrefl lam (hfl ▸ hlt_ks)
    · exact ksLt_irrefl lam' (ksLt_trans hlt_ks hlt)
  have hswap_coeff : (swapPoly i i' (F_coeff N lam')).coeff (compFinsupp lam) = D_coeff N lam' := by
    have hmd : Finsupp.mapDomain (Equiv.swap i i') (compFinsupp lam') = compFinsupp lam := by
      ext l
      conv_lhs => rw [show l = Equiv.swap i i' (Equiv.swap i i' l) from (Equiv.swap_apply_self i i' l).symm]
      rw [Finsupp.mapDomain_apply (Equiv.swap i i').injective]
      simp [lam']
    rw [← hmd, swapPoly, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap i i').injective, F_coeff_coeff_self]
  have hrhs_coeff : rhs.coeff (compFinsupp lam) = (barLam N lam i - barLam N lam i') * D_coeff N lam' := by
    dsimp only [rhs]
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, hswap_coeff, hnot_mem, add_zero]
  rw [hrhs_coeff, F_coeff_coeff_self] at hsmul
  have hDne : D_coeff N lam ≠ 0 := D_coeff_ne_zero N lam
  calc MvPolynomial.C (D_coeff N lam' * (barLam N lam i - barLam N lam i')) * F_coeff N lam
      = MvPolynomial.C (D_coeff N lam * (((barLam N lam i - barLam N lam i') * D_coeff N lam') / D_coeff N lam)) * F_coeff N lam := by
        congr 1; field_simp [hDne]
    _ = MvPolynomial.C (D_coeff N lam) *
          (MvPolynomial.C (((barLam N lam i - barLam N lam i') * D_coeff N lam') / D_coeff N lam) * F_coeff N lam) := by
        rw [map_mul, mul_assoc]
    _ = MvPolynomial.C (D_coeff N lam) * rhs := by rw [← hsmul]

/-- Evaluate the last variable `x_N = 0` in `MvPolynomial (Fin (N + 1)) R`. -/
def evalLastZero {R : Type*} [CommRing R] {N : ℕ} :
    MvPolynomial (Fin (N + 1)) R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.aeval (fun i : Fin (N + 1) => if h : i.val < N then MvPolynomial.X ⟨i.val, h⟩ else 0)

lemma evalLastZero_X_castSucc {R : Type*} [CommRing R] {N : ℕ} (i : Fin N) :
    evalLastZero (MvPolynomial.X i.castSucc : MvPolynomial (Fin (N + 1)) R) = MvPolynomial.X i := by
  simp [evalLastZero, i.isLt]

lemma evalLastZero_X_last {R : Type*} [CommRing R] {N : ℕ} :
    evalLastZero (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) R) = 0 := by
  simp [evalLastZero]

lemma evalLastZero_PhiPoly_castSucc {R : Type*} [CommRing R] {N : ℕ} (k : Fin N)
    (f : MvPolynomial (Fin (N + 1)) R) :
    evalLastZero (PhiPoly k.castSucc f) = PhiPoly k (evalLastZero f) := by
  simp only [PhiPoly, map_mul, evalLastZero_X_castSucc]
  congr 1
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c =>
    rw [MvPolynomial.rename_monomial, evalLastZero, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
        map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod, ← Equiv.prod_comp (cycPerm k.castSucc) (fun i => _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finsupp.mapDomain_apply (cycPerm k.castSucc).injective]
    by_cases hj : j.val < N
    · have hck_lt : (cycPerm k.castSucc j).val < N := by
        simp only [cycPerm, Equiv.coe_fn_mk]
        split_ifs
        · exact k.isLt
        · dsimp only; omega
        · exact hj
      have hck_eq : (⟨(cycPerm k.castSucc j).val, hck_lt⟩ : Fin N) = cycPerm k ⟨j.val, hj⟩ := by
        apply Fin.ext; simp only [cycPerm, Equiv.coe_fn_mk, Fin.val_castSucc]
        split_ifs <;> rfl
      simp only [dif_pos hj, dif_pos hck_lt, map_pow, MvPolynomial.rename_X, hck_eq]
    · have hjl : j = Fin.last N := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
      subst hjl
      have hfix : cycPerm k.castSucc (Fin.last N) = Fin.last N := by
        simp only [cycPerm, Equiv.coe_fn_mk, Fin.val_last, Fin.val_castSucc]
        have hkN : k.val < N := k.isLt
        have h1 : N ≠ 0 := by omega
        have h2 : ¬ N ≤ k.val := by omega
        simp [h1, h2]
      rw [hfix, dif_neg (by simp), map_pow, map_zero]

/-- `Stable1` in `ℚ[α][x_0, ..., x_{N-1}]` (proved directly by structural induction on `F_poly`!). -/
lemma F_poly_eval_last_zero (N : ℕ) (lam : Fin (N + 1) → ℕ) :
    evalLastZero (F_poly (N + 1) lam) =
      if lam (Fin.last N) = 0 then F_poly N (fun i : Fin N => lam i.castSucc) else 0 := by
  suffices h : ∀ d : ℕ, ∀ lam : Fin (N + 1) → ℕ, (∑ i : Fin (N + 1), lam i) = d →
      evalLastZero (F_poly (N + 1) lam) =
        if lam (Fin.last N) = 0 then F_poly N (fun i : Fin N => lam i.castSucc) else 0 from h _ lam rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lam hsum
    by_cases hlast : lam (Fin.last N) = 0
    · rw [if_pos hlast]
      let lam' : Fin N → ℕ := fun i => lam i.castSucc
      by_cases hne : ∃ i : Fin (N + 1), lam i ≠ 0
      · have hne' : ∃ i : Fin N, lam' i ≠ 0 := by
          obtain ⟨i, hi⟩ := hne
          have hilt : i.val < N := by
            by_contra hge
            have : i = Fin.last N := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
            exact hi (this ▸ hlast)
          exact ⟨⟨i.val, hilt⟩, by simpa [lam'] using hi⟩
        let m₀ := lastNonzero lam hne
        let m₀' := lastNonzero lam' hne'
        have hm₀_eq : m₀ = m₀'.castSucc := by
          apply le_antisymm
          · have hlt : m₀.val < N := by
              by_contra hge
              have hml : m₀ = Fin.last N := Fin.ext (by have := m₀.isLt; simp [Fin.val_last]; omega)
              exact lastNonzero_ne_zero lam hne (by rw [show lastNonzero lam hne = Fin.last N from hml]; exact hlast)
            have hle : (⟨m₀.val, hlt⟩ : Fin N) ≤ m₀' := by
              unfold m₀' lastNonzero
              exact Finset.le_max' _ (⟨m₀.val, hlt⟩ : Fin N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lam'] using lastNonzero_ne_zero lam hne⟩)
            exact Fin.le_def.mpr hle
          · unfold m₀ lastNonzero
            exact Finset.le_max' _ m₀'.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastNonzero_ne_zero lam' hne'⟩)
        have hls_last : lamStar lam m₀ (Fin.last N) = 0 :=
          lamStar_eq_zero_of_gt lam m₀ (by rw [hm₀_eq]; exact Fin.castSucc_lt_last m₀')
        have hls_cast : (fun i : Fin N => lamStar lam m₀ i.castSucc) = lamStar lam' m₀' := by
          funext i; simp only [lamStar, Fin.val_castSucc, hm₀_eq, lam']
          split_ifs <;> rfl
        have hbar_eq : barLamPoly (N + 1) lam m₀ = barLamPoly N lam' m₀' := by
          unfold barLamPoly; rw [hm₀_eq]
          have hval : lam m₀'.castSucc = lam' m₀' := rfl
          have hk1 : kPrime (N + 1) lam m₀'.castSucc = kPrime N lam' m₀' := by
            unfold kPrime
            refine Finset.card_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2.1 m₀'.isLt⟩) ?_ ?_ ?_
            · intro j hj; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa [lam'] using h2⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro j hj; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
              exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
          have hk2 : kDoublePrime (N + 1) lam m₀'.castSucc = kDoublePrime N lam' m₀' := by
            unfold kDoublePrime
            have hm₀_pos : 0 < lam' m₀' := Nat.pos_of_ne_zero (lastNonzero_ne_zero lam' hne')
            refine Finset.card_bij (fun j hj => ⟨j.val, by
                by_contra hge
                have hjl : j = Fin.last N := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
                have hlt := (Finset.mem_filter.mp hj).2.2; rw [hjl, hlast, hval] at hlt; omega⟩) ?_ ?_ ?_
            · intro j hj; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa [lam'] using h2⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro j hj; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
              exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
          rw [hval, hk1, hk2]
        rw [F_poly_rec hne, F_poly_rec hne', map_add, map_mul, evalLastZero, MvPolynomial.aeval_C]
        change MvPolynomial.C (barLamPoly (N + 1) lam m₀ + Polynomial.C ((m₀.val + 1 : ℕ) : ℚ)) *
            evalLastZero (PhiPoly m₀ (F_poly (N + 1) (lamStar lam m₀))) +
          evalLastZero (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => m₀ < k),
            PhiPoly k (F_poly (N + 1) (lamStar lam m₀))) =
          MvPolynomial.C (barLamPoly N lam' m₀' + Polynomial.C ((m₀'.val + 1 : ℕ) : ℚ)) *
            PhiPoly m₀' (F_poly N (lamStar lam' m₀')) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => m₀' < k), PhiPoly k (F_poly N (lamStar lam' m₀'))
        have hih_ls : evalLastZero (F_poly (N + 1) (lamStar lam m₀)) = F_poly N (lamStar lam' m₀') := by
          have hlt := sum_lamStar_lt lam m₀ (lastNonzero_ne_zero lam hne) (eq_zero_of_gt_lastNonzero lam hne)
          rw [ih _ (hsum ▸ hlt) _ rfl, if_pos hls_last, hls_cast]
        have hih_ls' : evalLastZero (F_poly (N + 1) (lamStar lam m₀'.castSucc)) = F_poly N (lamStar lam' m₀') :=
          hm₀_eq ▸ hih_ls
        rw [hbar_eq, hm₀_eq, Fin.val_castSucc, evalLastZero_PhiPoly_castSucc, hih_ls', map_sum]
        congr 1
        have hfilt_split : Finset.univ.filter (fun k : Fin (N + 1) => m₀'.castSucc < k) =
            insert (Fin.last N) ((Finset.univ.filter (fun k : Fin N => m₀' < k)).image Fin.castSucc) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk
            by_cases hkl : k = Fin.last N
            · exact Or.inl hkl
            · right; have hklt : k.val < N := by have := k.isLt; exact lt_of_le_of_ne (Nat.le_of_lt_succ this) (fun h => hkl (Fin.ext h))
              exact ⟨⟨k.val, hklt⟩, hk, Fin.ext rfl⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact Fin.castSucc_lt_last m₀'
            · exact hj
        rw [hfilt_split, Finset.sum_insert (by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
            intro j _ h; exact ne_of_lt (Fin.castSucc_lt_last j) h)]
        have hlast0 : evalLastZero (PhiPoly (Fin.last N) (F_poly (N + 1) (lamStar lam m₀'.castSucc))) = 0 := by
          simp [PhiPoly, map_mul, evalLastZero_X_last]
        rw [hlast0, zero_add, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]
        refine Finset.sum_congr rfl fun k _ => by rw [evalLastZero_PhiPoly_castSucc, hih_ls']
      · push Not at hne
        have hne' : ∀ i : Fin N, lam' i = 0 := fun i => hne i.castSucc
        rw [F_poly_zero hne, F_poly_zero hne', map_one]
    · rw [if_neg hlast]
      have hne : ∃ i : Fin (N + 1), lam i ≠ 0 := ⟨Fin.last N, hlast⟩
      have hm₀_last : lastNonzero lam hne = Fin.last N := by
        unfold lastNonzero
        exact le_antisymm (Fin.le_last _) (Finset.le_max' _ (Fin.last N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩))
      rw [F_poly_rec hne, hm₀_last]
      have hemp : Finset.univ.filter (fun k : Fin (N + 1) => Fin.last N < k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _; exact not_lt.mpr (Fin.le_last k)
      rw [hemp, Finset.sum_empty, add_zero, map_mul, PhiPoly, map_mul, evalLastZero_X_last, zero_mul, mul_zero]

/-- Squarefree exponent `x_m x_{m+1} ... x_{m+d-1}` in `Fin N`. -/
def sqfExp (N m d : ℕ) : Fin N → ℕ :=
  fun i => if m ≤ i.val ∧ i.val < m + d then 1 else 0

/-- `CoeffNS` in `ℚ[α][x_0, ..., x_{N-1}]`: if `λ_i = 0` for `i ≥ m` and `m + |λ| ≤ N`,
then `[x_m ... x_{m+|λ|-1}] F_poly N λ = |λ|!`. -/
lemma F_poly_coeff_sqf (N : ℕ) (lam : Fin N → ℕ) (m : ℕ)
    (hm : ∀ i : Fin N, m ≤ i.val → lam i = 0)
    (hN : m + ∑ i : Fin N, lam i ≤ N) :
    (F_poly N lam).coeff (compFinsupp (sqfExp N m (∑ i : Fin N, lam i))) =
      Polynomial.C ((∑ i : Fin N, lam i).factorial : ℚ) := by
  suffices h : ∀ d : ℕ, ∀ (lam : Fin N → ℕ) (m : ℕ),
      (∑ i : Fin N, lam i) = d → (∀ i : Fin N, m ≤ i.val → lam i = 0) → m + d ≤ N →
      (F_poly N lam).coeff (compFinsupp (sqfExp N m d)) = Polynomial.C (d.factorial : ℚ) from
    h _ lam m rfl hm hN
  intro d
  induction d with
  | zero =>
    intro lam m hsum _ _
    have h0 : ∀ i : Fin N, lam i = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
    rw [F_poly_zero h0]
    have hsq0 : compFinsupp (sqfExp N m 0) = 0 := by ext i; simp [sqfExp]
    rw [hsq0, MvPolynomial.coeff_one, if_pos rfl]; simp
  | succ d ih =>
    intro lam m hsum hm hleN
    have hne : ∃ i : Fin N, lam i ≠ 0 := by
      by_contra hall; push_neg at hall
      have : ∑ i : Fin N, lam i = 0 := Finset.sum_eq_zero fun i _ => hall i
      omega
    let m₀ := lastNonzero lam hne
    have hm₀_lt : m₀.val < m := by
      by_contra hge; exact lastNonzero_ne_zero lam hne (hm m₀ (Nat.le_of_not_lt hge))
    let ls := lamStar lam m₀
    have hls_sum : ∑ i : Fin N, ls i = d := by
      have := sum_lamStar_add_one lam m₀ (lastNonzero_ne_zero lam hne) (eq_zero_of_gt_lastNonzero lam hne)
      dsimp only [ls]; omega
    have hls_zero : ∀ i : Fin N, m + 1 ≤ i.val → ls i = 0 := fun i hi =>
      lamStar_eq_zero_of_gt lam m₀ (Fin.lt_def.mpr (by omega))
    rw [F_poly_rec hne, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    have hm₀_0 : (PhiPoly m₀ (F_poly N ls)).coeff (compFinsupp (sqfExp N m (d + 1))) = 0 := by
      rw [PhiPoly_coeff, compFinsupp_apply]
      have : sqfExp N m (d + 1) m₀ = 0 := by simp [sqfExp, show ¬ m ≤ m₀.val by omega]
      rw [this, if_pos rfl]
    rw [hm₀_0, mul_zero, zero_add]
    have hterm : ∀ k : Fin N,
        (PhiPoly k (F_poly N ls)).coeff (compFinsupp (sqfExp N m (d + 1))) =
          if m ≤ k.val ∧ k.val < m + (d + 1) then Polynomial.C (d.factorial : ℚ) else 0 := by
      intro k
      rw [PhiPoly_coeff, compFinsupp_apply]
      by_cases hk : m ≤ k.val ∧ k.val < m + (d + 1)
      · rw [if_pos hk]
        have h1 : sqfExp N m (d + 1) k = 1 := by simp [sqfExp, hk]
        rw [h1, if_neg one_ne_zero]
        have hexp : (fun j : Fin N => if j.val = 0 then (1 : ℕ) - 1 else sqfExp N m (d + 1) (cycPerm k j)) =
            sqfExp N (m + 1) d := by
          funext j
          by_cases hj0 : j.val = 0
          · simp [hj0, sqfExp]
          · rw [if_neg hj0]
            simp only [sqfExp, cycPerm, Equiv.coe_fn_mk, hj0, ↓reduceIte]
            by_cases hjle : j.val ≤ k.val
            · rw [if_pos hjle]; dsimp only; split_ifs <;> omega
            · rw [if_neg hjle]; split_ifs <;> omega
        simp only [compFinsupp_apply]
        rw [hexp]
        exact ih ls (m + 1) hls_sum hls_zero (by omega)
      · rw [if_neg hk]
        have h0 : sqfExp N m (d + 1) k = 0 := by simp [sqfExp, hk]
        rw [h0, if_pos rfl]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun k : Fin N => m₀ < k)).filter (fun k : Fin N => m ≤ k.val ∧ k.val < m + (d + 1)) =
        Finset.univ.filter (fun k : Fin N => m ≤ k.val ∧ k.val < m + (d + 1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun k : Fin N => m ≤ k.val ∧ k.val < m + (d + 1))).card = d + 1 := by
      have hbij : Finset.univ.filter (fun k : Fin N => m ≤ k.val ∧ k.val < m + (d + 1)) =
          (Finset.range (d + 1)).attach.image (fun r => ⟨m + r.1, by have := Finset.mem_range.mp r.2; omega⟩) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Finset.mem_range, Subtype.exists]
        constructor
        · intro hk; refine ⟨k.val - m, by omega, Fin.ext (by simp; omega)⟩
        · rintro ⟨r, hr, hreq⟩; subst hreq; simp; omega
      rw [hbij, Finset.card_image_of_injective]; · simp
      · intro a b h; exact Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    rw [hcard, Nat.factorial_succ, Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]

/-! ### 3.2D: `Space`, `Sym1`, `CoeffS`, `Sym2`, `J_poly`, and `cherednikProd` Eigenvalues -/

-- Minimal extra Section 1 / 3.1 helpers (already in `c2.lean`, stripped on integration)
lemma ks_rowLens_length_le_card (shape : YoungDiagram) : shape.rowLens.length ≤ shape.card := by
  rw [card_eq_sum_rowLen_range le_rfl]
  calc shape.rowLens.length = ∑ _ ∈ Finset.range shape.rowLens.length, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range shape.rowLens.length, shape.rowLen i := Finset.sum_le_sum fun i hi => by
        rw [Finset.mem_range, YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
            YoungDiagram.mem_iff_lt_rowLen] at hi; exact hi

lemma ks_card_eq_sum_rowLen_fin {n : ℕ} {shape : YoungDiagram} (h : shape.card ≤ n) :
    shape.card = ∑ i : Fin n, shape.rowLen i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  exact card_eq_sum_rowLen_range ((ks_rowLens_length_le_card shape).trans h)

lemma ks_ext_rowLen_fin {n : ℕ} {a b : YoungDiagram} (ha : a.card ≤ n) (hb : b.card ≤ n)
    (h : ∀ i : Fin n, a.rowLen i.val = b.rowLen i.val) : a = b := by
  apply ext_rowLen; intro i
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_ge (((ks_rowLens_length_le_card a).trans ha).trans (Nat.le_of_not_lt hi)),
        rowLen_eq_zero_of_ge (((ks_rowLens_length_le_card b).trans hb).trans (Nat.le_of_not_lt hi))]

lemma ks_sortToShape_eq_iff {n : ℕ} {a : Fin n →₀ ℕ} {shape : YoungDiagram} (h : shape.card ≤ n) :
    sortToShape a = shape ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, a i = shape.rowLen (σ i).val := by
  constructor
  · rintro rfl; obtain ⟨σ, hσ⟩ := perm_of_sortToShape a
    exact ⟨σ.symm, fun i => by simpa using hσ (σ.symm i)⟩
  · rintro ⟨σ, hσ⟩; obtain ⟨τ, hτ⟩ := perm_of_sortToShape a
    have hcard : (sortToShape a).card = shape.card := by
      rw [sortToShape_card, Finsupp.sum_fintype _ _ (fun _ => rfl), ks_card_eq_sum_rowLen_fin h,
          ← Equiv.sum_comp σ (fun i : Fin n => shape.rowLen i.val)]
      exact Finset.sum_congr rfl fun i _ => hσ i
    apply ks_ext_rowLen_fin (hcard ▸ h) h
    have hfun := antitone_eq_of_perm
      (fun _ _ hij => (sortToShape a).rowLen_anti _ _ hij)
      (fun _ _ hij => shape.rowLen_anti _ _ hij)
      (τ.trans σ) (fun i => by rw [← hτ i, hσ (τ i)]; rfl)
    intro i; exact congr_fun hfun i


-- End minimal extra helpers

/-- Symmetry of `F_poly` in the trailing zero variables `{m, ..., N - 1}`. -/
lemma F_poly_rename_of_zero_tail {N : ℕ} {lam : Fin N → ℕ} {m : ℕ}
    (hm : ∀ i : Fin N, m ≤ i.val → lam i = 0)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i : Fin N, i.val < m → σ i = i) :
    MvPolynomial.rename σ (F_poly N lam) = F_poly N lam := by
  have hswap_tail : ∀ (a b : Fin N), m ≤ a.val → m ≤ b.val →
      swapPoly a b (F_poly N lam) = F_poly N lam := by
    suffices hlt : ∀ d : ℕ, ∀ (a b : Fin N), m ≤ a.val → a.val + d = b.val →
        swapPoly a b (F_poly N lam) = F_poly N lam by
      intro a b ha hb
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact hlt (b.val - a.val) a b ha (by omega)
      · have hab : a = b := Fin.ext h; subst hab; simp [swapPoly]
      · rw [show swapPoly a b = swapPoly b a by unfold swapPoly; rw [Equiv.swap_comm]]
        exact hlt (a.val - b.val) b a hb (by omega)
    intro d
    induction d with
    | zero => intro a b _ h; have : a = b := Fin.ext (by omega); subst this; simp [swapPoly]
    | succ d ih =>
      intro a b ha h
      by_cases hd0 : d = 0
      · subst hd0
        have hb_eq : b = ⟨a.val + 1, by have := b.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hb_eq]
        exact F_poly_swap_eq_of_eq a (by have := b.isLt; omega) (by rw [hm a ha, hm _ (by simp only; omega)])
      · let c : Fin N := ⟨a.val + d, by have := b.isLt; omega⟩
        have hc_lt : c.val + 1 < N := by dsimp [c]; have := b.isLt; omega
        have hb_eq : b = ⟨c.val + 1, hc_lt⟩ := Fin.ext (by dsimp [c]; omega)
        have hcomp : Equiv.swap a b = Equiv.swap c b * (Equiv.swap a c * Equiv.swap c b) := by
          ext j
          have hac : a ≠ c := Fin.ne_of_val_ne (by dsimp [c]; omega)
          have hcb : c ≠ b := Fin.ne_of_val_ne (by dsimp [c]; omega)
          have hab : a ≠ b := Fin.ne_of_val_ne (by omega)
          by_cases h1 : j = a
          · subst j; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
          · by_cases h2 : j = b
            · subst j; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
            · by_cases h3 : j = c
              · subst j; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h1, h2, h3, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
        have hswap_cb : swapPoly c b (F_poly N lam) = F_poly N lam := by
          rw [hb_eq]
          exact F_poly_swap_eq_of_eq c hc_lt (by rw [hm c (by dsimp [c]; omega), hm _ (by simp only; dsimp [c]; omega)])
        have hswap_ac : swapPoly a c (F_poly N lam) = F_poly N lam := ih a c ha (by dsimp [c])
        change MvPolynomial.rename (Equiv.swap a b) (F_poly N lam) = _
        rw [hcomp]
        change MvPolynomial.rename ((Equiv.swap c b : Fin N → Fin N) ∘ ((Equiv.swap a c : Fin N → Fin N) ∘ Equiv.swap c b)) (F_poly N lam) = _
        rw [← MvPolynomial.rename_rename, ← MvPolynomial.rename_rename]
        exact by simpa [swapPoly] using (by rw [hswap_cb, hswap_ac, hswap_cb] : swapPoly c b (swapPoly a c (swapPoly c b (F_poly N lam))) = F_poly N lam)
  -- Express `σ` as `Equiv.Perm.ofSubtype τ` on `{i : Fin N // m ≤ i.val}` and use `swap_induction_on`!
  let p : Fin N → Prop := fun i => m ≤ i.val
  have hmem : ∀ i : Fin N, p i → p (σ i) := by
    intro i hi; by_contra hnot
    have hlt : (σ i).val < m := Nat.lt_of_not_le hnot
    have hfix := hσ (σ i) hlt
    have hi_eq : i = σ i := σ.injective hfix.symm
    exact hnot (hi_eq ▸ hi)
  have hmem_symm : ∀ i : Fin N, p i → p (σ.symm i) := by
    intro i hi; by_contra hnot
    have hlt : (σ.symm i).val < m := Nat.lt_of_not_le hnot
    have hfix := hσ (σ.symm i) hlt
    rw [Equiv.apply_symm_apply] at hfix
    exact hnot (hfix ▸ hi)
  let τ : Equiv.Perm (Subtype p) :=
    { toFun := fun x => ⟨σ x.1, hmem x.1 x.2⟩
      invFun := fun x => ⟨σ.symm x.1, hmem_symm x.1 x.2⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
      right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply σ x.1) }
  have hσ_eq : σ = Equiv.Perm.ofSubtype τ := by
    apply Equiv.ext; intro i
    by_cases hi : m ≤ i.val
    · exact (Equiv.Perm.ofSubtype_apply_of_mem τ hi).symm
    · rw [hσ i (Nat.lt_of_not_le hi), Equiv.Perm.ofSubtype_apply_of_not_mem τ hi]
  have hof_swap : ∀ a b : Subtype p, Equiv.Perm.ofSubtype (Equiv.swap a b) = Equiv.swap a.1 b.1 := fun a b => by
    apply Equiv.ext; intro i
    by_cases hi : p i
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
      by_cases hia : i = a.1
      · have : (⟨i, hi⟩ : Subtype p) = a := Subtype.ext hia
        rw [this, Equiv.swap_apply_left, hia, Equiv.swap_apply_left]
      · by_cases hib : i = b.1
        · have : (⟨i, hi⟩ : Subtype p) = b := Subtype.ext hib
          rw [this, Equiv.swap_apply_right, hib, Equiv.swap_apply_right]
        · have h1 : (⟨i, hi⟩ : Subtype p) ≠ a := fun h => hia (congr_arg Subtype.val h)
          have h2 : (⟨i, hi⟩ : Subtype p) ≠ b := fun h => hib (congr_arg Subtype.val h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hia hib]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi,
          Equiv.swap_apply_of_ne_of_ne (fun h => hi (by rw [h]; exact a.2)) (fun h => hi (by rw [h]; exact b.2))]
  rw [hσ_eq]
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, hof_swap]
    change MvPolynomial.rename ((Equiv.swap x.1 y.1 : Fin N → Fin N) ∘ Equiv.Perm.ofSubtype f) (F_poly N lam) = _
    rw [← MvPolynomial.rename_rename, ih]
    exact hswap_tail x.1 y.1 x.2 y.2

lemma F_coeff_rename_of_zero_tail {N : ℕ} {lam : Fin N → ℕ} {m : ℕ}
    (hm : ∀ i : Fin N, m ≤ i.val → lam i = 0)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i : Fin N, i.val < m → σ i = i) :
    MvPolynomial.rename σ (F_coeff N lam) = F_coeff N lam := by
  have hcomm : ∀ p : MvPolynomial (Fin N) (Polynomial ℚ),
      MvPolynomial.rename σ (polyToCoeff N p) = polyToCoeff N (MvPolynomial.rename σ p) := fun p => by
    induction p using MvPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial e c => simp [polyToCoeff, MvPolynomial.rename_monomial, MvPolynomial.map_monomial]
  unfold F_coeff
  rw [hcomm, F_poly_rename_of_zero_tail hm σ hσ]

/-- The `S_n`-orbit of a partition `lam` as compositions in `Fin n → ℕ`. -/
def orbit (n : ℕ) (lam : YoungDiagram) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ i => lam.rowLen (σ i).val)

lemma mem_orbit_iff {n : ℕ} {lam : YoungDiagram} (h : lam.card ≤ n) {η : Fin n → ℕ} :
    η ∈ orbit n lam ↔ sortToShape (compFinsupp η) = lam := by
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and, ks_sortToShape_eq_iff h,
    funext_iff, compFinsupp_apply]
  exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, fun i => (hσ i).symm⟩, fun ⟨σ, hσ⟩ => ⟨σ, fun i => (hσ i).symm⟩⟩

lemma shapeRow_mem_orbit {n : ℕ} {lam : YoungDiagram} :
    (fun i : Fin n => lam.rowLen i.val) ∈ orbit n lam :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

lemma orbit_comp_perm {n : ℕ} {lam : YoungDiagram} {η : Fin n → ℕ}
    (hη : η ∈ orbit n lam) (σ : Equiv.Perm (Fin n)) :
    (η ∘ σ) ∈ orbit n lam := by
  obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hη
  exact Finset.mem_image.mpr ⟨σ.trans τ, Finset.mem_univ _, rfl⟩

/-- `P_λ = span_Coefficient {F_coeff n η | η ∈ orbit n lam}`. -/
def InOrbitSpan (n : ℕ) (lam : YoungDiagram) (f : SymmetricPolynomial n) : Prop :=
  ∃ c : (Fin n → ℕ) → Coefficient, f = ∑ η ∈ orbit n lam, MvPolynomial.C (c η) * F_coeff n η

lemma inOrbitSpan_zero (n : ℕ) (lam : YoungDiagram) : InOrbitSpan n lam 0 :=
  ⟨fun _ => 0, by simp⟩

lemma inOrbitSpan_add {n : ℕ} {lam : YoungDiagram} {f g : SymmetricPolynomial n}
    (hf : InOrbitSpan n lam f) (hg : InOrbitSpan n lam g) : InOrbitSpan n lam (f + g) := by
  obtain ⟨cf, rfl⟩ := hf; obtain ⟨cg, rfl⟩ := hg
  refine ⟨fun η => cf η + cg η, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ => by rw [map_add, add_mul]

lemma inOrbitSpan_C_mul {n : ℕ} {lam : YoungDiagram} {f : SymmetricPolynomial n} (a : Coefficient)
    (hf : InOrbitSpan n lam f) : InOrbitSpan n lam (MvPolynomial.C a * f) := by
  obtain ⟨cf, rfl⟩ := hf
  refine ⟨fun η => a * cf η, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ => by rw [map_mul, mul_assoc]

lemma inOrbitSpan_sum {n : ℕ} {lam : YoungDiagram} {ι : Type*} (S : Finset ι)
    (g : ι → SymmetricPolynomial n) (hg : ∀ i ∈ S, InOrbitSpan n lam (g i)) :
    InOrbitSpan n lam (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using inOrbitSpan_zero n lam
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact inOrbitSpan_add (hg a (Finset.mem_insert_self _ _)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma inOrbitSpan_F_coeff {n : ℕ} {lam : YoungDiagram} {η : Fin n → ℕ} (hη : η ∈ orbit n lam) :
    InOrbitSpan n lam (F_coeff n η) := by
  refine ⟨fun ζ => if ζ = η then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single η]
  · simp
  · intro ζ _ hne; simp [hne]
  · intro hnot; exact absurd hη hnot

/-- `S_n`-stability of `P_λ` under adjacent swaps. -/
lemma inOrbitSpan_swap_adj {n : ℕ} {lam : YoungDiagram} {f : SymmetricPolynomial n}
    (hf : InOrbitSpan n lam f) (i : Fin n) (hi : i.val + 1 < n) :
    InOrbitSpan n lam (swapPoly i ⟨i.val + 1, hi⟩ f) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  obtain ⟨c, rfl⟩ := hf
  rw [map_sum]
  refine inOrbitSpan_sum _ _ fun η hη => ?_
  rw [map_mul, show swapPoly i i' (MvPolynomial.C (c η)) = MvPolynomial.C (c η) from MvPolynomial.rename_C _ _]
  refine inOrbitSpan_C_mul (c η) ?_
  have hη' : (η ∘ Equiv.swap i i') ∈ orbit n lam := orbit_comp_perm hη (Equiv.swap i i')
  have hx_ne : ∀ (μ : Fin n → ℕ), μ i' < μ i → barLam n μ i - barLam n μ i' ≠ 0 := by
    intro μ hlt h0
    have hpoly : barLamPoly n μ i - barLamPoly n μ i' = 0 :=
      IsFractionRing.injective (Polynomial ℚ) Coefficient (by simpa [barLam, map_sub] using h0)
    have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 1) hpoly
    simp only [barLamPoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    have : μ i = μ i' := Nat.cast_injective (R := ℚ) (by linarith)
    omega
  have hLemA_coeff : ∀ (μ : Fin n → ℕ), μ i' < μ i →
      MvPolynomial.C (D_coeff n (μ ∘ Equiv.swap i i')) * MvPolynomial.C (barLam n μ i - barLam n μ i') * F_coeff n μ =
        MvPolynomial.C (D_coeff n μ) *
          (MvPolynomial.C (barLam n μ i - barLam n μ i') * swapPoly i i' (F_coeff n (μ ∘ Equiv.swap i i')) +
            F_coeff n (μ ∘ Equiv.swap i i')) := by
    intro μ hlt
    have hlem := congr_arg (polyToCoeff n) (F_poly_LemA μ i hi hlt)
    have hmap_C : ∀ p : Polynomial ℚ, polyToCoeff n (MvPolynomial.C p) =
        MvPolynomial.C (algebraMap (Polynomial ℚ) Coefficient p) := fun p => MvPolynomial.map_C _ p
    simp only [map_mul, map_add, polyToCoeff_swapPoly, hmap_C, map_sub] at hlem
    rw [← map_sub (MvPolynomial.C : Coefficient →+* SymmetricPolynomial n)] at hlem
    exact hlem
  rcases lt_trichotomy (η i) (η i') with hlt | heq | hgt
  · -- `η i < η i'`, so `μ := η ∘ swap i i'` has `μ i > μ i'`! Apply `hLemA_coeff` to `μ`!
    let μ := η ∘ Equiv.swap i i'
    have hμ_gt : μ i' < μ i := by simp [μ, hlt]
    have hμ_sw : μ ∘ Equiv.swap i i' = η := by funext l; simp [μ]
    have h1 := hLemA_coeff μ hμ_gt
    rw [hμ_sw] at h1
    let x : Coefficient := barLam n μ i - barLam n μ i'
    have hxne : x ≠ 0 := hx_ne μ hμ_gt
    have hDne : D_coeff n μ ≠ 0 := D_coeff_ne_zero n μ
    have hEq : swapPoly i i' (F_coeff n η) =
        MvPolynomial.C (D_coeff n η / D_coeff n μ) * F_coeff n μ + MvPolynomial.C (-x⁻¹) * F_coeff n η := by
      generalize hda : D_coeff n η = d₁ at h1 ⊢
      generalize hdb : D_coeff n μ = d₂ at h1 hDne ⊢
      generalize hxv : x = xv at hxne ⊢
      have h1' : MvPolynomial.C d₁ * MvPolynomial.C xv * F_coeff n μ =
          MvPolynomial.C d₂ * (MvPolynomial.C xv * swapPoly i i' (F_coeff n η) + F_coeff n η) := hxv ▸ h1
      have hne_c : (MvPolynomial.C (d₂ * xv) : SymmetricPolynomial n) ≠ 0 := fun hc =>
        mul_ne_zero hDne hxne (MvPolynomial.C_eq_zero.mp hc)
      apply mul_left_cancel₀ hne_c
      have hc1 : d₂ * xv * (d₁ / d₂) = d₁ * xv := by field_simp [hDne]
      have hc2 : d₂ * xv * (-xv⁻¹) = -d₂ := by field_simp [hxne]
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc1, hc2, map_mul, map_mul, map_neg]
      linear_combination -h1'
    rw [hEq]
    exact inOrbitSpan_add (inOrbitSpan_C_mul _ (inOrbitSpan_F_coeff hη')) (inOrbitSpan_C_mul _ (inOrbitSpan_F_coeff hη))
  · -- `η i = η i'`: fixed by `Symmetry`!
    have hfix : swapPoly i i' (F_coeff n η) = F_coeff n η := by
      unfold F_coeff; rw [← polyToCoeff_swapPoly, F_poly_swap_eq_of_eq i hi heq]
    rw [hfix]; exact inOrbitSpan_F_coeff hη
  · -- `η i' < η i`: apply `hLemA_coeff` to `η`, then apply `swapPoly i i'`!
    have h1 := hLemA_coeff η hgt
    let x : Coefficient := barLam n η i - barLam n η i'
    have hxne : x ≠ 0 := hx_ne η hgt
    have hDne : D_coeff n η ≠ 0 := D_coeff_ne_zero n η
    have hDne' : D_coeff n (η ∘ Equiv.swap i i') ≠ 0 := D_coeff_ne_zero n _
    have hsw1 : swapPoly i i' (F_coeff n (η ∘ Equiv.swap i i')) =
        MvPolynomial.C (D_coeff n (η ∘ Equiv.swap i i') / D_coeff n η) * F_coeff n η +
          MvPolynomial.C (-x⁻¹) * F_coeff n (η ∘ Equiv.swap i i') := by
      generalize hda : D_coeff n (η ∘ Equiv.swap i i') = d₁ at h1 ⊢
      generalize hdb : D_coeff n η = d₂ at h1 hDne ⊢
      generalize hxv : x = xv at hxne ⊢
      have h1' : MvPolynomial.C d₁ * MvPolynomial.C xv * F_coeff n η =
          MvPolynomial.C d₂ * (MvPolynomial.C xv * swapPoly i i' (F_coeff n (η ∘ Equiv.swap i i')) + F_coeff n (η ∘ Equiv.swap i i')) := hxv ▸ h1
      have hne_c : (MvPolynomial.C (d₂ * xv) : SymmetricPolynomial n) ≠ 0 := fun hc =>
        mul_ne_zero hDne hxne (MvPolynomial.C_eq_zero.mp hc)
      apply mul_left_cancel₀ hne_c
      have hc1 : d₂ * xv * (d₁ / d₂) = d₁ * xv := by field_simp [hDne]
      have hc2 : d₂ * xv * (-xv⁻¹) = -d₂ := by field_simp [hxne]
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc1, hc2, map_mul, map_mul, map_neg]
      linear_combination -h1'
    have hsw2 := congr_arg (swapPoly i i') hsw1
    rw [swapPoly_invol, map_add, map_mul, map_mul,
        show swapPoly i i' (MvPolynomial.C _) = MvPolynomial.C _ from MvPolynomial.rename_C _ _,
        show swapPoly i i' (MvPolynomial.C _) = MvPolynomial.C _ from MvPolynomial.rename_C _ _,
        hsw1] at hsw2
    have hEq : swapPoly i i' (F_coeff n η) =
        MvPolynomial.C (D_coeff n η / D_coeff n (η ∘ Equiv.swap i i') * (1 - x⁻¹ * x⁻¹)) * F_coeff n (η ∘ Equiv.swap i i') +
          MvPolynomial.C (x⁻¹) * F_coeff n η := by
      generalize hda : D_coeff n (η ∘ Equiv.swap i i') = d₁ at hsw2 hDne' ⊢
      generalize hdb : D_coeff n η = d₂ at hsw2 hDne ⊢
      generalize hxv : x = xv at hsw2 hxne ⊢
      have hne_c : (MvPolynomial.C (d₁ / d₂) : SymmetricPolynomial n) ≠ 0 := fun hc =>
        div_ne_zero hDne' hDne (MvPolynomial.C_eq_zero.mp hc)
      apply mul_left_cancel₀ hne_c
      have hc1 : d₁ / d₂ * (d₂ / d₁ * (1 - xv⁻¹ * xv⁻¹)) = 1 - xv⁻¹ * xv⁻¹ := by field_simp [hDne, hDne']
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc1, map_sub, map_one, map_mul, map_mul]
      rw [map_neg] at hsw2
      linear_combination -hsw2
    rw [hEq]
    exact inOrbitSpan_add (inOrbitSpan_C_mul _ (inOrbitSpan_F_coeff hη')) (inOrbitSpan_C_mul _ (inOrbitSpan_F_coeff hη))

/-- `S_n`-stability of `P_λ` under arbitrary permutations `σ ∈ S_n`! -/
lemma inOrbitSpan_rename {n : ℕ} {lam : YoungDiagram} {f : SymmetricPolynomial n}
    (hf : InOrbitSpan n lam f) (σ : Equiv.Perm (Fin n)) :
    InOrbitSpan n lam (MvPolynomial.rename σ f) := by
  have hswap_any : ∀ (a b : Fin n) (g : SymmetricPolynomial n),
      InOrbitSpan n lam g → InOrbitSpan n lam (swapPoly a b g) := by
    suffices hlt : ∀ d : ℕ, ∀ (a b : Fin n) (g : SymmetricPolynomial n),
        a.val + d = b.val → InOrbitSpan n lam g → InOrbitSpan n lam (swapPoly a b g) by
      intro a b g hg
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact hlt (b.val - a.val) a b g (by omega) hg
      · have : a = b := Fin.ext h; subst this; simpa [swapPoly] using hg
      · rw [show swapPoly a b = swapPoly b a by unfold swapPoly; rw [Equiv.swap_comm]]
        exact hlt (a.val - b.val) b a g (by omega) hg
    intro d
    induction d with
    | zero => intro a b g h hg; have : a = b := Fin.ext (by omega); subst this; simpa [swapPoly] using hg
    | succ d ih =>
      intro a b g h hg
      by_cases hd0 : d = 0
      · subst hd0
        have hb_eq : b = ⟨a.val + 1, by have := b.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hb_eq]; exact inOrbitSpan_swap_adj hg a (by have := b.isLt; omega)
      · let c : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
        have hc_lt : c.val + 1 < n := by dsimp [c]; have := b.isLt; omega
        have hb_eq : b = ⟨c.val + 1, hc_lt⟩ := Fin.ext (by dsimp [c]; omega)
        have hcomp : Equiv.swap a b = Equiv.swap c b * (Equiv.swap a c * Equiv.swap c b) := by
          ext j
          have hac : a ≠ c := Fin.ne_of_val_ne (by dsimp [c]; omega)
          have hcb : c ≠ b := Fin.ne_of_val_ne (by dsimp [c]; omega)
          have hab : a ≠ b := Fin.ne_of_val_ne (by omega)
          by_cases h1 : j = a
          · subst j; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
          · by_cases h2 : j = b
            · subst j; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
            · by_cases h3 : j = c
              · subst j; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h1, h2, h3, hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
        have h1 : InOrbitSpan n lam (swapPoly c b g) := by rw [hb_eq]; exact inOrbitSpan_swap_adj hg c hc_lt
        have h2 : InOrbitSpan n lam (swapPoly a c (swapPoly c b g)) := ih a c _ (by dsimp [c]) h1
        have h3 : InOrbitSpan n lam (swapPoly c b (swapPoly a c (swapPoly c b g))) := by
          have h3' := inOrbitSpan_swap_adj h2 c hc_lt
          exact hb_eq.symm ▸ h3'
        have hEq : swapPoly a b g = swapPoly c b (swapPoly a c (swapPoly c b g)) := by
          change MvPolynomial.rename (Equiv.swap a b) g = _
          rw [hcomp]
          change MvPolynomial.rename ((Equiv.swap c b : Fin n → Fin n) ∘ ((Equiv.swap a c : Fin n → Fin n) ∘ Equiv.swap c b)) g = _
          rw [← MvPolynomial.rename_rename, ← MvPolynomial.rename_rename]; rfl
        rwa [hEq]
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simpa using hf
  | swap_mul τ x y _ ih =>
    change InOrbitSpan n lam (MvPolynomial.rename ((Equiv.swap x y : Fin n → Fin n) ∘ τ) f)
    rw [← MvPolynomial.rename_rename]
    exact hswap_any x y _ ih

/-- 6-line 1-dim uniqueness of `S_n`-invariants in `P_λ`! -/
lemma inOrbitSpan_symm_eq_zero_of_coeff_zero {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n)
    {f : SymmetricPolynomial n} (hf_span : InOrbitSpan n lam f) (hf_sym : MvPolynomial.IsSymmetric f)
    (h0 : f.coeff (shapeToFinsupp n lam) = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := hf_span
  let S := (orbit n lam).filter (fun η => c η ≠ 0)
  by_cases hS : S.Nonempty
  · exfalso
    obtain ⟨η₀, hη₀S, hη₀_min⟩ := Finset.exists_min_image S invCount hS
    obtain ⟨hη₀_orb, hcη₀⟩ := Finset.mem_filter.mp hη₀S
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hη₀_orb
    -- Since `f` is symmetric, `f.coeff (compFinsupp η₀) = f.coeff (shapeToFinsupp n lam) = 0`!
    have hcoeff0 : (∑ η ∈ orbit n lam, MvPolynomial.C (c η) * F_coeff n η).coeff (compFinsupp η₀) = 0 := by
      have hmd : Finsupp.mapDomain σ (compFinsupp η₀) = shapeToFinsupp n lam := by
        ext i
        conv_lhs => rw [show i = σ (σ.symm i) from (Equiv.apply_symm_apply σ i).symm]
        rw [Finsupp.mapDomain_apply σ.injective, compFinsupp_apply, ← hσ]; dsimp only
        rw [Equiv.apply_symm_apply]; rfl
      have hsym := congr_arg (MvPolynomial.coeff (shapeToFinsupp n lam)) (hf_sym σ)
      rw [← hmd, MvPolynomial.coeff_rename_mapDomain _ σ.injective] at hsym
      rw [hsym, hmd, h0]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single η₀] at hcoeff0
    · rw [MvPolynomial.coeff_C_mul, F_coeff_coeff_self] at hcoeff0
      exact mul_ne_zero hcη₀ (D_coeff_ne_zero n η₀) hcoeff0
    · intro η hη hne
      rw [MvPolynomial.coeff_C_mul]
      by_cases hcη : c η = 0
      · rw [hcη, zero_mul]
      · have hηS : η ∈ S := Finset.mem_filter.mpr ⟨hη, hcη⟩
        have hF0 : (F_coeff n η).coeff (compFinsupp η₀) = 0 := by
          by_contra hnz
          have hsupp := (cherednikEigen_support_and_leading (F_coeff_isCherednikEigen n η) (F_coeff_ne_zero n η)).1
            (compFinsupp η₀) (MvPolynomial.mem_support_iff.mpr hnz)
          rcases hsupp with heq | hlt
          · exact hne (by funext l; exact (congr_fun (congr_arg DFunLike.coe heq) l).symm)
          · have hs1 : sortToShape (compFinsupp η₀) = lam := (mem_orbit_iff hlam).mp hη₀_orb
            have hs2 : sortToShape (compFinsupp η) = lam := (mem_orbit_iff hlam).mp hη
            rcases hlt with hdom | ⟨_, hinv⟩
            · rw [compFinsupp_eta, hs1, hs2] at hdom; exact hdom.irrefl
            · exact not_lt.mpr (hη₀_min η hηS) hinv
        rw [hF0, mul_zero]
    · intro hnot; exact absurd hη₀_orb hnot
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine Finset.sum_eq_zero fun η hη => ?_
    have hc0 : c η = 0 := by
      by_contra hne
      exact Finset.notMem_empty η (hS ▸ Finset.mem_filter.mpr ⟨hη, hne⟩)
    rw [hc0, map_zero, zero_mul]

lemma inOrbitSpan_symm_unique {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n)
    {f g : SymmetricPolynomial n}
    (hf_span : InOrbitSpan n lam f) (hg_span : InOrbitSpan n lam g)
    (hf_sym : MvPolynomial.IsSymmetric f) (hg_sym : MvPolynomial.IsSymmetric g)
    {e : Fin n →₀ ℕ} (hge : g.coeff e ≠ 0) :
    f = MvPolynomial.C (f.coeff e / g.coeff e) * g := by
  have hg_ne : g ≠ 0 := fun h => hge (by simp [h])
  have hg_lead : g.coeff (shapeToFinsupp n lam) ≠ 0 := fun h0 =>
    hg_ne (inOrbitSpan_symm_eq_zero_of_coeff_zero hlam hg_span hg_sym h0)
  let c : Coefficient := f.coeff (shapeToFinsupp n lam) / g.coeff (shapeToFinsupp n lam)
  have hdiff_span : InOrbitSpan n lam (f + MvPolynomial.C (-c) * g) :=
    inOrbitSpan_add hf_span (inOrbitSpan_C_mul (-c) hg_span)
  have hdiff_sym : MvPolynomial.IsSymmetric (f + MvPolynomial.C (-c) * g) := fun σ => by
    rw [map_add, map_mul, MvPolynomial.rename_C, hf_sym σ, hg_sym σ]
  have hdiff_0 : (f + MvPolynomial.C (-c) * g).coeff (shapeToFinsupp n lam) = 0 := by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
    dsimp only [c]; field_simp [hg_lead]; ring
  have hfg : f = MvPolynomial.C c * g := by
    have h0 := inOrbitSpan_symm_eq_zero_of_coeff_zero hlam hdiff_span hdiff_sym hdiff_0
    rw [map_neg] at h0; linear_combination h0
  have hc_eq : c = f.coeff e / g.coeff e := by
    have he := congr_arg (MvPolynomial.coeff e) hfg
    rw [MvPolynomial.coeff_C_mul] at he
    field_simp [hge]; linear_combination -he
  rw [← hc_eq]; exact hfg

lemma inOrbitSpan_dominance_support {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n)
    {f : SymmetricPolynomial n} (hf : InOrbitSpan n lam f) :
    ∀ e ∈ f.support, sortToShape e = lam ∨ StrictDom (sortToShape e) lam := by
  obtain ⟨c, rfl⟩ := hf
  intro e he
  obtain ⟨η, hη, hηe⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  have hFe : e ∈ (F_coeff n η).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hηe
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hηe)
  have hsupp := (cherednikEigen_support_and_leading (F_coeff_isCherednikEigen n η) (F_coeff_ne_zero n η)).1 e hFe
  have hη_sh : sortToShape (compFinsupp η) = lam := (mem_orbit_iff hlam).mp hη
  rcases hsupp with rfl | hlt
  · exact Or.inl hη_sh
  · rcases hlt with hdom | ⟨heq, _⟩
    · rw [compFinsupp_eta, hη_sh] at hdom; exact Or.inr hdom
    · rw [compFinsupp_eta, hη_sh] at heq; exact Or.inl heq

/-- Eigenvalue of `cherednikProd n u` on the Jack polynomial `J_λ`. -/
def eigJack (n : ℕ) (lam : YoungDiagram) (u : Coefficient) : Coefficient :=
  ∏ i : Fin n, (u + ((n - 1 - i.val : ℕ) : Coefficient) + RatFunc.X * (lam.rowLen i.val : Coefficient))

lemma prod_barLam_eq_eigJack {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n)
    {η : Fin n → ℕ} (hη : η ∈ orbit n lam) (u : Coefficient) :
    ∏ i : Fin n, (u + ((n - 1 : ℕ) : Coefficient) + barLam n η i) = eigJack n lam u := by
  have hlt_n : ∀ i : Fin n, kPrime n η i + kDoublePrime n η i < n := fun i => by
    unfold kPrime kDoublePrime
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j < i ∧ η i ≤ η j))
        (Finset.univ.filter (fun j : Fin n => i < j ∧ η i < η j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : (Finset.univ.filter (fun j : Fin n => j < i ∧ η i ≤ η j)) ∪
        (Finset.univ.filter (fun j : Fin n => i < j ∧ η i < η j)) ⊆ Finset.univ.erase i := by
      intro j hj; rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ j⟩
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact ne_of_lt (Finset.mem_filter.mp h1).2.1
      · exact ne_of_gt (Finset.mem_filter.mp h2).2.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    have := i.isLt; omega
  let πf : Fin n → Fin n := fun i => ⟨kPrime n η i + kDoublePrime n η i, hlt_n i⟩
  have hπ_lt : ∀ a b : Fin n, η a < η b → πf b < πf a := by
    intro a b hab
    rw [Fin.lt_def]; dsimp only [πf]; unfold kPrime kDoublePrime
    have hda : Disjoint (Finset.univ.filter (fun j : Fin n => j < a ∧ η a ≤ η j))
        (Finset.univ.filter (fun j : Fin n => a < j ∧ η a < η j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hdb : Disjoint (Finset.univ.filter (fun j : Fin n => j < b ∧ η b ≤ η j))
        (Finset.univ.filter (fun j : Fin n => b < j ∧ η b < η j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hda, ← Finset.card_union_of_disjoint hdb]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, ?_, ?_⟩
      · rcases lt_trichotomy b a with hba | rfl | hab'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, hab.le⟩)
        · exact absurd hab (lt_irrefl _)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab', hab⟩)
      · intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
        · exact lt_irrefl b (Finset.mem_filter.mp h1).2.1
        · exact lt_irrefl b (Finset.mem_filter.mp h2).2.1
    · intro j hj
      have hjgt : η a < η j := by
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact lt_of_lt_of_le hab (Finset.mem_filter.mp h1).2.2
        · exact lt_trans hab (Finset.mem_filter.mp h2).2.2
      rcases lt_trichotomy j a with hja | rfl | haj
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja, hjgt.le⟩)
      · exact absurd hjgt (lt_irrefl _)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, hjgt⟩)
  have hπ_eq_lt : ∀ a b : Fin n, η a = η b → a < b → πf a < πf b := by
    intro a b hab hlt
    rw [Fin.lt_def]; dsimp only [πf]; unfold kPrime kDoublePrime
    have hda : Disjoint (Finset.univ.filter (fun j : Fin n => j < a ∧ η a ≤ η j))
        (Finset.univ.filter (fun j : Fin n => a < j ∧ η a < η j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hdb : Disjoint (Finset.univ.filter (fun j : Fin n => j < b ∧ η b ≤ η j))
        (Finset.univ.filter (fun j : Fin n => b < j ∧ η b < η j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hda, ← Finset.card_union_of_disjoint hdb]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hab.symm.le⟩), ?_⟩
      intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
      · exact lt_irrefl a (Finset.mem_filter.mp h1).2.1
      · exact lt_irrefl a (Finset.mem_filter.mp h2).2.1
    · intro j hj; rcases Finset.mem_union.mp hj with h1 | h2
      · obtain ⟨hja, hle⟩ := (Finset.mem_filter.mp h1).2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hja hlt, hab ▸ hle⟩)
      · obtain ⟨haj, hgt⟩ := (Finset.mem_filter.mp h2).2
        rcases lt_trichotomy j b with hjb | rfl | hbj
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb, (hab ▸ hgt).le⟩)
        · exact absurd (hab ▸ hgt) (lt_irrefl _)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj, hab ▸ hgt⟩)
  have hπ_inj : Function.Injective πf := by
    intro a b h
    rcases lt_trichotomy (η a) (η b) with h1 | h1 | h1
    · exact absurd h (ne_of_gt (hπ_lt a b h1))
    · rcases lt_trichotomy a b with h2 | h2 | h2
      · exact absurd h (ne_of_lt (hπ_eq_lt a b h1 h2))
      · exact h2
      · exact absurd h (ne_of_gt (hπ_eq_lt b a h1.symm h2))
    · exact absurd h (ne_of_lt (hπ_lt b a h1))
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective πf (Finite.injective_iff_bijective.mp hπ_inj)
  have hanti : Antitone (fun r : Fin n => η (π.symm r)) := by
    intro r₁ r₂ hr
    by_contra hgt
    have hlt : η (π.symm r₁) < η (π.symm r₂) := Nat.lt_of_not_le hgt
    have hπlt := hπ_lt (π.symm r₁) (π.symm r₂) hlt
    change π (π.symm r₂) < π (π.symm r₁) at hπlt
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hπlt
    exact not_lt.mpr hr hπlt
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hη
  have hfun_eq : (fun r : Fin n => η (π.symm r)) = (fun r : Fin n => lam.rowLen r.val) :=
    antitone_eq_of_perm hanti (fun _ _ h => lam.rowLen_anti _ _ h) (π.symm.trans σ)
      (fun r => by simp [← hσ])
  have hη_eq : ∀ i : Fin n, η i = lam.rowLen (π i).val := fun i => by
    have := congr_fun hfun_eq (π i); simpa using this
  unfold eigJack
  rw [← Equiv.prod_comp π (fun r : Fin n => u + ((n - 1 - r.val : ℕ) : Coefficient) + RatFunc.X * (lam.rowLen r.val : Coefficient))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [barLam_eq, hη_eq i]
  have hpi_val : (π i).val = kPrime n η i + kDoublePrime n η i := rfl
  have hpi_le : (π i).val ≤ n - 1 := by have := (π i).isLt; omega
  have hcast : ((n - 1 - (π i).val : ℕ) : Coefficient) = ((n - 1 : ℕ) : Coefficient) - ((π i).val : Coefficient) := by
    have : (n - 1 - (π i).val) + (π i).val = n - 1 := Nat.sub_add_cancel hpi_le
    have hq : ((n - 1 - (π i).val : ℕ) : Coefficient) + ((π i).val : Coefficient) = ((n - 1 : ℕ) : Coefficient) := by
      exact_mod_cast this
    linear_combination hq
  rw [hcast, hpi_val, Nat.cast_add]; ring

lemma cherednikProd_add (n : ℕ) (u : Coefficient) (f g : SymmetricPolynomial n) :
    cherednikProd n u (f + g) = cherednikProd n u f + cherednikProd n u g := by
  suffices h : ∀ L : List (Fin n),
      cherednikProdAux n u L (f + g) = cherednikProdAux n u L f + cherednikProdAux n u L g from h _
  intro L; induction L with
  | nil => rfl
  | cons i rest ih => simp only [cherednikProdAux, ih, mul_add, cherednik_add]; ring

lemma cherednikProd_C_mul (n : ℕ) (u : Coefficient) (c : Coefficient) (f : SymmetricPolynomial n) :
    cherednikProd n u (MvPolynomial.C c * f) = MvPolynomial.C c * cherednikProd n u f := by
  suffices h : ∀ L : List (Fin n),
      cherednikProdAux n u L (MvPolynomial.C c * f) = MvPolynomial.C c * cherednikProdAux n u L f from h _
  intro L; induction L with
  | nil => rfl
  | cons i rest ih => simp only [cherednikProdAux, ih, cherednik_C_mul]; ring

lemma cherednikProd_zero (n : ℕ) (u : Coefficient) : cherednikProd n u 0 = 0 := by
  have := cherednikProd_C_mul n u 0 0; simpa using this

lemma inOrbitSpan_cherednikProd_eigen {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n)
    {f : SymmetricPolynomial n} (hf : InOrbitSpan n lam f) (u : Coefficient) :
    cherednikProd n u f = MvPolynomial.C (eigJack n lam u) * f := by
  have hF : ∀ η ∈ orbit n lam, cherednikProd n u (F_coeff n η) = MvPolynomial.C (eigJack n lam u) * F_coeff n η := by
    intro η hη
    have hL : ∀ L : List (Fin n),
        cherednikProdAux n u L (F_coeff n η) =
          MvPolynomial.C (L.map (fun i => u + ((n - 1 : ℕ) : Coefficient) + barLam n η i)).prod * F_coeff n η := by
      intro L; induction L with
      | nil => simp [cherednikProdAux]
      | cons i rest ih =>
        simp only [cherednikProdAux, ih, cherednik_C_mul, F_coeff_isCherednikEigen n η i, List.map_cons, List.prod_cons,
          map_mul, map_add]
        ring
    unfold cherednikProd
    rw [hL, ← prod_barLam_eq_eigJack hlam hη u]
    rfl
  obtain ⟨c, rfl⟩ := hf
  have hsum : ∀ (S : Finset (Fin n → ℕ)), (∀ η ∈ S, η ∈ orbit n lam) →
      cherednikProd n u (∑ η ∈ S, MvPolynomial.C (c η) * F_coeff n η) =
        MvPolynomial.C (eigJack n lam u) * ∑ η ∈ S, MvPolynomial.C (c η) * F_coeff n η := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [cherednikProd_zero]
    | insert η T hηT ih =>
      rw [Finset.sum_insert hηT, cherednikProd_add, cherednikProd_C_mul,
          hF η (hS η (Finset.mem_insert_self _ _)), ih (fun ζ hζ => hS ζ (Finset.mem_insert_of_mem hζ))]
      ring
  exact hsum (orbit n lam) fun _ h => h

/-! ### `Sym1` and `CoeffS` -/

def lamZero (n : ℕ) (lam : YoungDiagram) : Fin n → ℕ :=
  fun i => if i.val < lam.rowLens.length then lam.rowLen (lam.rowLens.length - 1 - i.val) - 1 else 0

def lamMinus (n : ℕ) (lam : YoungDiagram) : Fin n → ℕ :=
  fun i => if n - lam.rowLens.length ≤ i.val then lam.rowLen (n - 1 - i.val) else 0

lemma lamMinus_mem_orbit {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    lamMinus n lam ∈ orbit n lam := by
  rw [mem_orbit_iff hlam, ks_sortToShape_eq_iff hlam]
  refine ⟨⟨fun i => ⟨n - 1 - i.val, by omega⟩, fun i => ⟨n - 1 - i.val, by omega⟩,
      fun i => Fin.ext (by have := i.isLt; simp; omega),
      fun i => Fin.ext (by have := i.isLt; simp; omega)⟩, fun i => ?_⟩
  simp only [compFinsupp_apply, lamMinus, Equiv.coe_fn_mk]
  by_cases hi : n - lam.rowLens.length ≤ i.val
  · rw [if_pos hi]
  · rw [if_neg hi]; symm
    exact rowLen_eq_zero_of_ge (by have := i.isLt; omega)

lemma lamMinus_invCount_max {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n)
    {η : Fin n → ℕ} (hη : η ∈ orbit n lam) :
    η = lamMinus n lam ∨ invCount η < invCount (lamMinus n lam) := by
  have hmono : Monotone (lamMinus n lam) := by
    intro a b hab
    simp only [lamMinus]
    by_cases ha : n - lam.rowLens.length ≤ a.val
    · have hb : n - lam.rowLens.length ≤ b.val := le_trans ha hab
      rw [if_pos ha, if_pos hb]
      exact lam.rowLen_anti (n - 1 - b.val) (n - 1 - a.val) (by have := b.isLt; omega)
    · rw [if_neg ha]; exact Nat.zero_le _
  by_cases heq : η = lamMinus n lam
  · exact Or.inl heq
  · right
    -- Compare `invCount` to the total number of distinct-value pairs `{p.1 < p.2 ∧ f p.1 ≠ f p.2}`!
    have hne_pairs : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ η p.1 ≠ η p.2)).card =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ lamMinus n lam p.1 ≠ lamMinus n lam p.2)).card := by
      have h2 : ∀ f : Fin n → ℕ,
          2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 ≠ f p.2)).card =
            (Finset.univ.filter (fun p : Fin n × Fin n => f p.1 ≠ f p.2)).card := fun f => by
        have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 ≠ f p.2))
            (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ f p.1 ≠ f p.2)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
        have hunion : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 ≠ f p.2) ∪
            Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ f p.1 ≠ f p.2) =
            Finset.univ.filter (fun p : Fin n × Fin n => f p.1 ≠ f p.2) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h; rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
            · exact Or.inl ⟨h1, h⟩
            · exact absurd (congr_arg f h1) h
            · exact Or.inr ⟨h1, h⟩
        have hsym : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ f p.1 ≠ f p.2)).card =
            (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 ≠ f p.2)).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, Ne.symm h2⟩
          · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
          · intro p hp; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, Ne.symm h2⟩, rfl⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hsym]; omega
      obtain ⟨σ1, _, hσ1⟩ := Finset.mem_image.mp hη
      obtain ⟨σ2, _, hσ2⟩ := Finset.mem_image.mp (lamMinus_mem_orbit hlam)
      let τ : Equiv.Perm (Fin n) := σ1.trans σ2.symm
      have hη_eq : ∀ i, η i = lamMinus n lam (τ i) := fun i => by
        rw [← hσ1, ← hσ2]; simp [τ]
      have hfull : (Finset.univ.filter (fun p : Fin n × Fin n => η p.1 ≠ η p.2)).card =
          (Finset.univ.filter (fun p : Fin n × Fin n => lamMinus n lam p.1 ≠ lamMinus n lam p.2)).card := by
        refine Finset.card_bij (fun p _ => (τ p.1, τ p.2)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rwa [← hη_eq p.1, ← hη_eq p.2]
        · intro a _ b _ h; exact Prod.ext (τ.injective (Prod.mk.inj h).1) (τ.injective (Prod.mk.inj h).2)
        · intro p hp; refine ⟨(τ.symm p.1, τ.symm p.2), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rwa [hη_eq, hη_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have := h2 η; have := h2 (lamMinus n lam); omega
    have hlam_inv : invCount (lamMinus n lam) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ lamMinus n lam p.1 ≠ lamMinus n lam p.2)).card := by
      unfold invCount; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun ⟨h1, h2⟩ => ⟨h1, ne_of_lt h2⟩
      · exact fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_ne (hmono h1.le) h2⟩
    rw [hlam_inv, ← hne_pairs]
    unfold invCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · -- Since `η ≠ lamMinus n lam` and they are permutations of each other, `η` cannot be monotone!
      have hnot_mono : ¬ Monotone η := by
        intro hη_mono
        apply heq
        have hanti1 : Antitone (fun i : Fin n => η ⟨n - 1 - i.val, by omega⟩) := fun a b hab =>
          hη_mono (Fin.le_def.mpr (by have := b.isLt; simp only; omega))
        have hanti2 : Antitone (fun i : Fin n => lamMinus n lam ⟨n - 1 - i.val, by omega⟩) := fun a b hab =>
          hmono (Fin.le_def.mpr (by have := b.isLt; simp only; omega))
        obtain ⟨σ1, _, hσ1⟩ := Finset.mem_image.mp hη
        obtain ⟨σ2, _, hσ2⟩ := Finset.mem_image.mp (lamMinus_mem_orbit hlam)
        let rev : Equiv.Perm (Fin n) := ⟨fun i => ⟨n - 1 - i.val, by omega⟩, fun i => ⟨n - 1 - i.val, by omega⟩,
          fun i => Fin.ext (by have := i.isLt; simp; omega), fun i => Fin.ext (by have := i.isLt; simp; omega)⟩
        have hrev_inv : ∀ i : Fin n, rev (rev i) = i := fun i => Fin.ext (by have := i.isLt; simp [rev]; omega)
        have hfun := antitone_eq_of_perm hanti1 hanti2 (rev.trans (σ1.trans (σ2.symm.trans rev)))
          (fun i => by
            simp only [Equiv.trans_apply, ← hσ1, ← hσ2]
            change lam.rowLen (σ1 (rev i)).val = lam.rowLen (σ2 (rev (rev (σ2.symm (σ1 (rev i)))))).val
            rw [hrev_inv, Equiv.apply_symm_apply])
        funext i
        have := congr_fun hfun (rev i)
        change η (rev (rev i)) = lamMinus n lam (rev (rev i)) at this
        rwa [hrev_inv] at this
      simp only [Monotone, not_forall, not_le] at hnot_mono
      obtain ⟨a, b, hab, hba⟩ := hnot_mono
      have hab_lt : a < b := lt_of_le_of_ne hab (fun h => by subst h; exact lt_irrefl _ hba)
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_lt, ne_of_gt hba⟩,
        by simp [not_lt.mpr hba.le]⟩
    · intro p hp; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ne_of_lt h2⟩

/-- Explicit formula for `k` iterations of `PhiPoly lastN`. -/
lemma PhiIter_explicit {n : ℕ} (hpos : 0 < n) {k : ℕ} (hk : k ≤ n) (f : SymmetricPolynomial n) :
    (PhiPoly (⟨n - 1, by omega⟩ : Fin n))^[k] f =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val), MvPolynomial.X j) *
        MvPolynomial.rename ((cycPerm (⟨n - 1, by omega⟩ : Fin n)) ^ k) f := by
  let lastN : Fin n := ⟨n - 1, by omega⟩
  let τ : Equiv.Perm (Fin n) := cycPerm lastN
  have hτ_succ : ∀ (t : Fin n) (ht : t.val + 1 < n), τ ⟨t.val + 1, ht⟩ = t := fun t ht => by
    simp only [τ, cycPerm, Equiv.coe_fn_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hle : t.val + 1 ≤ lastN.val := by dsimp [lastN]; omega
    simp only [hle, ↓reduceIte]; exact Fin.ext (by simp)
  induction k with
  | zero =>
    have hemp : Finset.univ.filter (fun j : Fin n => n ≤ j.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _; have := j.isLt; omega
    simp [hemp]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega) hτ_succ]
    change MvPolynomial.X lastN * MvPolynomial.rename τ
      ((∏ j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val), MvPolynomial.X j) *
        MvPolynomial.rename (τ ^ k) f) = _
    rw [map_mul, map_prod, MvPolynomial.rename_rename]
    have hpow : (τ : Fin n → Fin n) ∘ ⇑(τ ^ k) = ⇑(τ ^ (k + 1)) := by
      funext j; rw [pow_succ']; rfl
    rw [hpow, ← mul_assoc]
    congr 1
    have hfilt : Finset.univ.filter (fun j : Fin n => n - (k + 1) ≤ j.val) =
        insert lastN ((Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)).image τ) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hj
        by_cases hjl : j = lastN
        · exact Or.inl hjl
        · right
          have hjlt : j.val + 1 < n := by have := j.isLt; have : j.val ≠ n - 1 := fun h => hjl (Fin.ext h); omega
          refine ⟨⟨j.val + 1, hjlt⟩, by simp only; omega, hτ_succ j hjlt⟩
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · dsimp [lastN]; omega
        · have ht0 : t.val ≠ 0 := by omega
          have htle : t.val ≤ lastN.val := by have := t.isLt; dsimp [lastN]; omega
          simp only [τ, cycPerm, Equiv.coe_fn_mk, ht0, ↓reduceIte, htle]; omega
    have hlast_not : lastN ∉ (Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)).image τ := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro t ht hτt
      have ht0 : t.val ≠ 0 := by omega
      have htle : t.val ≤ lastN.val := by have := t.isLt; dsimp [lastN]; omega
      have hval : (τ t).val = t.val - 1 := by simp [τ, cycPerm, ht0, show t ≤ lastN from Fin.le_def.mpr htle]
      have := congr_arg Fin.val hτt; rw [hval] at this; dsimp [lastN] at this; have := t.isLt; omega
    rw [hfilt, Finset.prod_insert hlast_not, Finset.prod_image (fun _ _ _ _ h => τ.injective h)]
    congr 1
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.rename_X _ j

/-- One-step recursion when the last coordinate `n - 1` is positive. -/
lemma F_coeff_rec_last {n : ℕ} (hpos : 0 < n) (μ : Fin n → ℕ)
    (hlast : 0 < μ ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩) :
    ∃ d0 : Coefficient, d0 ≠ 0 ∧
      F_coeff n μ = MvPolynomial.C d0 *
        PhiPoly ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ (F_coeff n (lamStar μ ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩)) := by
  let lastN : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hne : ∃ i : Fin n, μ i ≠ 0 := ⟨lastN, ne_of_gt hlast⟩
  have hm₀ : lastNonzero μ hne = lastN := by
    apply le_antisymm
    · exact Fin.le_def.mpr (by have := (lastNonzero μ hne).isLt; dsimp [lastN]; omega)
    · unfold lastNonzero
      have hne_last : μ lastN ≠ 0 := ne_of_gt hlast
      exact Finset.le_max' _ lastN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_last⟩)
  have hrec := F_coeff_rec hne
  rw [hm₀] at hrec
  have hemp : Finset.univ.filter (fun j : Fin n => lastN < j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j _; simp only [not_lt, Fin.le_def, lastN]; have := j.isLt; omega
  rw [hemp, Finset.sum_empty, add_zero] at hrec
  let d0 : Coefficient := barLam n μ lastN + ((lastN.val + 1 : ℕ) : Coefficient)
  have hd0_ne : d0 ≠ 0 := by
    have hd_eq : d0 = algebraMap (Polynomial ℚ) Coefficient (dBoxPoly n μ lastN 0) := by
      rw [dBoxPoly_zero_eq μ lastN hlast]
      have hemp2 : Finset.univ.filter (fun j : Fin n => lastN < j ∧ 0 < μ j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; rintro ⟨h1, _⟩
        have := j.isLt; have : lastN.val < j.val := h1; dsimp [lastN] at this; omega
      rw [hemp2, Finset.card_empty, add_zero, map_add, Polynomial.C_eq_natCast, map_natCast]
      rfl
    rw [hd_eq]
    intro h0
    exact dBoxPoly_ne_zero n μ lastN 0 (IsFractionRing.injective (Polynomial ℚ) Coefficient (by simpa using h0))
  exact ⟨d0, hd0_ne, hrec⟩

/-- `PhiIter m (F_coeff n (lamZero n lam))` is a nonzero multiple of `F_coeff n (lamMinus n lam)`. -/
lemma PhiIter_F_coeff_prop {n : ℕ} (hpos : 0 < n) {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    let m := lam.rowLens.length
    let F' := (PhiPoly (⟨n - 1, by omega⟩ : Fin n))^[m] (F_coeff n (lamZero n lam))
    ∃ c : Coefficient, c ≠ 0 ∧ F' = MvPolynomial.C c * F_coeff n (lamMinus n lam) ∧
      F'.coeff (compFinsupp (lamMinus n lam)) = D_coeff n (lamZero n lam) := by
  let m := lam.rowLens.length
  have hm_le : m ≤ n := (ks_rowLens_length_le_card lam).trans hlam
  let lastN : Fin n := ⟨n - 1, by omega⟩
  -- Intermediate compositions `step k` (`0 ≤ k ≤ m`):
  let step : ℕ → (Fin n → ℕ) := fun k i =>
    if i.val < m - k then lam.rowLen (m - k - 1 - i.val) - 1
    else if n - k ≤ i.val then lam.rowLen (m - k + (n - 1 - i.val))
    else 0
  have hstep0 : step 0 = lamZero n lam := by
    funext i; simp only [step, Nat.sub_zero, lamZero]
    by_cases hi : i.val < m
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, if_neg (by have := i.isLt; omega)]
  have hstepm : step m = lamMinus n lam := by
    funext i; simp only [step, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, zero_add, lamMinus, m]
  have hstep_ind : ∀ k : ℕ, k ≤ m →
      ∃ c : Coefficient, c ≠ 0 ∧
        (PhiPoly lastN)^[k] (F_coeff n (lamZero n lam)) = MvPolynomial.C c * F_coeff n (step k) ∧
        ((PhiPoly lastN)^[k] (F_coeff n (lamZero n lam))).coeff (compFinsupp (step k)) = D_coeff n (lamZero n lam) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, one_ne_zero, by simp [hstep0], by simp [hstep0, F_coeff_coeff_self]⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hcne, hFeq, hcoeff⟩ := ih (by omega)
      have hlast_pos : 0 < step (k + 1) lastN := by
        simp only [step, lastN]
        have h1 : ¬ n - 1 < m - (k + 1) := by omega
        have h2 : n - (k + 1) ≤ n - 1 := by omega
        rw [if_neg h1, if_pos h2, show n - 1 - (n - 1) = 0 by omega, add_zero]
        have hlt : m - (k + 1) < lam.rowLens.length := by dsimp [m]; omega
        rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen] at hlt
        exact hlt
      have hls : lamStar (step (k + 1)) lastN = step k := by
        funext j; simp only [lamStar, step, lastN]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]
          have h1 : ¬ n - 1 < m - (k + 1) := by omega
          have h2 : n - (k + 1) ≤ n - 1 := by omega
          have h3 : j.val < m - k := by omega
          rw [if_neg h1, if_pos h2, if_pos h3, hj0]
          congr 1; congr 1; omega
        · rw [if_neg hj0]
          have hjle : j.val ≤ n - 1 := by have := j.isLt; omega
          rw [if_pos hjle]
          by_cases hjm : j.val < m - k
          · rw [if_pos hjm, if_pos (by omega)]; congr 1; congr 1; omega
          · rw [if_neg hjm, if_neg (by omega)]
            by_cases hjn : n - k ≤ j.val
            · rw [if_pos hjn, if_pos (by omega)]; congr 1; omega
            · rw [if_neg hjn, if_neg (by omega)]
      obtain ⟨d0, hd0_ne, hrec⟩ := F_coeff_rec_last hpos (step (k + 1)) hlast_pos
      change F_coeff n (step (k + 1)) = MvPolynomial.C d0 * PhiPoly lastN (F_coeff n (lamStar (step (k + 1)) lastN)) at hrec
      rw [hls] at hrec
      refine ⟨c / d0, div_ne_zero hcne hd0_ne, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hFeq, PhiPoly_C_mul, hrec, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hd0_ne]
      · rw [Function.iterate_succ_apply', PhiPoly_coeff, compFinsupp_apply, if_neg (ne_of_gt hlast_pos)]
        have hexp : (fun j : Fin n => if j.val = 0 then step (k + 1) lastN - 1 else step (k + 1) (cycPerm lastN j)) = step k := by
          rw [← hls]; funext j; unfold lamStar
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · have hjle : j.val ≤ lastN.val := by have := j.isLt; dsimp [lastN]; omega
            simp [hj0, hjle, cycPerm, show j ≤ lastN from Fin.le_def.mpr hjle]
        simp only [compFinsupp_apply]
        rw [hexp]; exact hcoeff
  have hres := hstep_ind m le_rfl
  rwa [hstepm] at hres

/-- Stabilizer cardinality of any function `f : Fin n → ℕ`. -/
lemma perm_stab_card {n : ℕ} (f : Fin n → ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => f ∘ σ = f)).card =
      ∏ v ∈ Finset.univ.image f, ((Finset.univ.filter (fun i : Fin n => f i = v)).card).factorial := by
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => f ∘ σ = f)
  let e : {σ : Equiv.Perm (Fin n) // f ∘ σ = f} ≃
      ∀ v : (Finset.univ.image f), Equiv.Perm {i : Fin n // f i = v.1} :=
    { toFun := fun ⟨σ, hσ⟩ v =>
        { toFun := fun ⟨i, hi⟩ => ⟨σ i, by have h := congr_fun hσ i; simp only [Function.comp_apply] at h; rw [h]; exact hi⟩
          invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by have h := congr_fun hσ (σ.symm i); simp only [Function.comp_apply, Equiv.apply_symm_apply] at h; rw [← h]; exact hi⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (Equiv.symm_apply_apply σ i)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (Equiv.apply_symm_apply σ i) }
      invFun := fun π =>
        ⟨{ toFun := fun i => (π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ⟨i, rfl⟩).1
           invFun := fun i => ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).symm ⟨i, rfl⟩).1
           left_inv := fun i => by
             dsimp only
             have hf : f (π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ⟨i, rfl⟩).1 = f i :=
               (π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ⟨i, rfl⟩).2
             have hsub : (⟨f (π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ⟨i, rfl⟩).1,
                 Finset.mem_image_of_mem f (Finset.mem_univ _)⟩ : Finset.univ.image f) =
                 ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ := Subtype.ext hf
             have hdep : ∀ (v : Finset.univ.image f) (hv : v = ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
                 (x : {j : Fin n // f j = v.1}),
                 ((π v).symm x).1 = ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).symm ⟨x.1, hv ▸ x.2⟩).1 := by
               rintro _ rfl _; rfl
             rw [hdep _ hsub]
             simpa using congr_arg Subtype.val ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).symm_apply_apply ⟨i, rfl⟩)
           right_inv := fun i => by
             dsimp only
             have hf : f ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).symm ⟨i, rfl⟩).1 = f i :=
               ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).symm ⟨i, rfl⟩).2
             have hsub : (⟨f ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).symm ⟨i, rfl⟩).1,
                 Finset.mem_image_of_mem f (Finset.mem_univ _)⟩ : Finset.univ.image f) =
                 ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ := Subtype.ext hf
             have hdep : ∀ (v : Finset.univ.image f) (hv : v = ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
                 (x : {j : Fin n // f j = v.1}),
                 (π v x).1 = (π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ⟨x.1, hv ▸ x.2⟩).1 := by
               rintro _ rfl _; rfl
             rw [hdep _ hsub]
             simpa using congr_arg Subtype.val ((π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).apply_symm_apply ⟨i, rfl⟩) },
          by funext i; exact (π ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext i; rfl
      right_inv := fun π => by
        funext v; apply Equiv.ext; rintro ⟨i, hi⟩; apply Subtype.ext
        have hv : (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : Finset.univ.image f) = v := Subtype.ext hi
        have hdep : ∀ (w : Finset.univ.image f) (hw : w = v) (x : {j : Fin n // f j = w.1}),
            (π w x).1 = (π v ⟨x.1, hw ▸ x.2⟩).1 := by rintro _ rfl _; rfl
        exact hdep _ hv ⟨i, rfl⟩ }
  have hcard1 : S.card = Fintype.card {σ : Equiv.Perm (Fin n) // f ∘ σ = f} := by
    exact (Fintype.card_subtype _).symm
  rw [hcard1, Fintype.card_congr e, Fintype.card_pi]
  rw [Finset.prod_coe_sort (Finset.univ.image f) (fun v => Fintype.card (Equiv.Perm {i : Fin n // f i = v}))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.card_perm, Fintype.card_subtype]

/-- Exact hook product identity `u_λ * D_coeff n (lamZero n lam) = hookProduct lam (fun _ => false)`. -/
lemma u_mul_D_lamZero_eq_hookProduct {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    ((∏ v ∈ (Finset.range (lam.card + 1)).erase 0, (lam.rowLens.count v).factorial : ℕ) : Coefficient) *
      D_coeff n (lamZero n lam) = hookProduct lam (fun _ => false) := by
  let m := lam.rowLens.length
  have hm_le : m ≤ n := (ks_rowLens_length_le_card lam).trans hlam
  have hrow_pos : ∀ r : Fin m, 0 < lam.rowLen r.val := fun r => by
    have hr : r.val < lam.rowLens.length := r.isLt
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen] at hr
    exact hr
  -- Explicit bijection `w : Fin m → Fin m` reversing row-length blocks while preserving order within each block!
  let wf : Fin m → ℕ := fun r =>
    (Finset.univ.filter (fun r' : Fin m => lam.rowLen r'.val < lam.rowLen r.val)).card +
    (Finset.univ.filter (fun r' : Fin m => r' < r ∧ lam.rowLen r'.val = lam.rowLen r.val)).card
  have hwf_lt : ∀ r : Fin m, wf r < m := fun r => by
    dsimp only [wf]
    have hdisj : Disjoint (Finset.univ.filter (fun r' : Fin m => lam.rowLen r'.val < lam.rowLen r.val))
        (Finset.univ.filter (fun r' : Fin m => r' < r ∧ lam.rowLen r'.val = lam.rowLen r.val)) := by
      rw [Finset.disjoint_left]; intro r' h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : Finset.univ.filter (fun r' : Fin m => lam.rowLen r'.val < lam.rowLen r.val) ∪
        Finset.univ.filter (fun r' : Fin m => r' < r ∧ lam.rowLen r'.val = lam.rowLen r.val) ⊆ Finset.univ.erase r := by
      intro r' hr'; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hr' with h1 | h2
      · intro h; subst h; exact lt_irrefl _ (Finset.mem_filter.mp h1).2
      · exact ne_of_lt (Finset.mem_filter.mp h2).2.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin] at hle
    have := r.isLt; omega
  let w : Fin m → Fin m := fun r => ⟨wf r, hwf_lt r⟩
  have hw_lt : ∀ a b : Fin m, lam.rowLen a.val < lam.rowLen b.val → w a < w b := by
    intro a b hab
    rw [Fin.lt_def]; dsimp only [w, wf]
    have hda : Disjoint (Finset.univ.filter (fun r' : Fin m => lam.rowLen r'.val < lam.rowLen a.val))
        (Finset.univ.filter (fun r' : Fin m => r' < a ∧ lam.rowLen r'.val = lam.rowLen a.val)) := by
      rw [Finset.disjoint_left]; intro r' h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← Finset.card_union_of_disjoint hda]
    have hsub : Finset.univ.filter (fun r' : Fin m => lam.rowLen r'.val < lam.rowLen a.val) ∪
        Finset.univ.filter (fun r' : Fin m => r' < a ∧ lam.rowLen r'.val = lam.rowLen a.val) ⊂
        Finset.univ.filter (fun r' : Fin m => lam.rowLen r'.val < lam.rowLen b.val) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
        intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
        · exact lt_irrefl _ (Finset.mem_filter.mp h1).2
        · exact lt_irrefl a (Finset.mem_filter.mp h2).2.1
      · intro r' hr'; rcases Finset.mem_union.mp hr' with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp h1).2 hab⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.2.symm ▸ hab⟩
    have := Finset.card_lt_card hsub; omega
  have hw_eq_lt : ∀ a b : Fin m, lam.rowLen a.val = lam.rowLen b.val → a < b → w a < w b := by
    intro a b hab hlt
    rw [Fin.lt_def]; dsimp only [w, wf]
    rw [hab]
    have hsub : Finset.univ.filter (fun r' : Fin m => r' < a ∧ lam.rowLen r'.val = lam.rowLen b.val) ⊂
        Finset.univ.filter (fun r' : Fin m => r' < b ∧ lam.rowLen r'.val = lam.rowLen b.val) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hab⟩, by simp⟩
      · intro r' hr'; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h1 hlt, h2⟩
    have := Finset.card_lt_card hsub; omega
  have hw_inj : Function.Injective w := by
    intro a b h
    rcases lt_trichotomy (lam.rowLen a.val) (lam.rowLen b.val) with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hw_lt a b h1))
    · rcases lt_trichotomy a b with h2 | h2 | h2
      · exact absurd h (ne_of_lt (hw_eq_lt a b h1 h2))
      · exact h2
      · exact absurd h (ne_of_gt (hw_eq_lt b a h1.symm h2))
    · exact absurd h (ne_of_gt (hw_lt b a h1))
  let wEquiv : Equiv.Perm (Fin m) := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hw_inj)
  -- `lamZero n lam (w r) = lam.rowLen r - 1`!
  have hw_val : ∀ r : Fin m, lamZero n lam ⟨(wEquiv r).val, lt_of_lt_of_le (wEquiv r).isLt hm_le⟩ = lam.rowLen r.val - 1 := by
    have hmono : Monotone (fun i : Fin m => lam.rowLen (wEquiv.symm i).val) := by
      intro a b hab
      by_contra hgt
      have hlt : lam.rowLen (wEquiv.symm b).val < lam.rowLen (wEquiv.symm a).val := Nat.lt_of_not_le hgt
      have hwlt := hw_lt (wEquiv.symm b) (wEquiv.symm a) hlt
      change wEquiv (wEquiv.symm b) < wEquiv (wEquiv.symm a) at hwlt
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hwlt
      exact not_lt.mpr hab hwlt
    let rev : Equiv.Perm (Fin m) := ⟨fun i => ⟨m - 1 - i.val, by omega⟩, fun i => ⟨m - 1 - i.val, by omega⟩,
      fun i => Fin.ext (by have := i.isLt; simp; omega), fun i => Fin.ext (by have := i.isLt; simp; omega)⟩
    have hanti1 : Antitone (fun i : Fin m => lam.rowLen (wEquiv.symm (rev i)).val) := fun a b hab =>
      hmono (Fin.le_def.mpr (by have := b.isLt; dsimp [rev]; omega))
    have hfun := antitone_eq_of_perm hanti1 (fun _ _ h => lam.rowLen_anti _ _ h) (rev.trans wEquiv.symm)
      (fun _ => rfl)
    intro r
    have h1 := congr_fun hfun (rev (wEquiv r))
    simp only [rev, Equiv.coe_fn_mk] at h1
    have h2 : (⟨m - 1 - (m - 1 - (wEquiv r).val), by have := (wEquiv r).isLt; omega⟩ : Fin m) = wEquiv r :=
      Fin.ext (by have := (wEquiv r).isLt; simp; omega)
    rw [h2, Equiv.symm_apply_apply] at h1
    simp only [lamZero]
    rw [if_pos (wEquiv r).isLt, h1]
  -- Box-for-box match: for `r : Fin m` and `j < lam.rowLen r - 1`, `dBoxPoly n (lamZero n lam) (w r) j = hook lam (r, j) false`!
  have hd_eq_hook : ∀ (r : Fin m) (j : ℕ), j < lam.rowLen r.val - 1 →
      algebraMap (Polynomial ℚ) Coefficient (dBoxPoly n (lamZero n lam) ⟨(wEquiv r).val, lt_of_lt_of_le (wEquiv r).isLt hm_le⟩ j) =
        hook lam (r.val, j) false := by
    intro r j hj
    let wr : Fin n := ⟨(wEquiv r).val, lt_of_lt_of_le (wEquiv r).isLt hm_le⟩
    have hwr_val : lamZero n lam wr = lam.rowLen r.val - 1 := hw_val r
    have harm : armComp (lamZero n lam) wr j + 1 = arm lam (r.val, j) := by
      unfold armComp arm; dsimp only; rw [hwr_val]; omega
    have hlp : legPrime n (lamZero n lam) wr j =
        (Finset.univ.filter (fun r' : Fin m => r < r' ∧ j < lam.rowLen r'.val ∧ lam.rowLen r'.val < lam.rowLen r.val)).card := by
      unfold legPrime
      refine (Finset.card_bij (fun r' _ => ⟨(wEquiv r').val, lt_of_lt_of_le (wEquiv r').isLt hm_le⟩) ?_ ?_ ?_).symm
      · intro r' hr'
        obtain ⟨_, hjr', hlt⟩ := (Finset.mem_filter.mp hr').2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw_val r', hwr_val]
        exact ⟨Fin.lt_def.mpr (hw_lt r' r hlt), by omega, by omega⟩
      · intro a _ b _ h; exact wEquiv.injective (Fin.ext (by simpa using congr_arg Fin.val h))
      · intro k hk
        obtain ⟨hkwr, hjk, hkl⟩ := (Finset.mem_filter.mp hk).2
        have hkm : k.val < m := lt_trans hkwr (wEquiv r).isLt
        let r' := wEquiv.symm ⟨k.val, hkm⟩
        have hkeq : (⟨(wEquiv r').val, lt_of_lt_of_le (wEquiv r').isLt hm_le⟩ : Fin n) = k := by
          apply Fin.ext; simp only [r', Equiv.apply_symm_apply]
        have hlk : lamZero n lam k = lam.rowLen r'.val - 1 := by rw [← hkeq]; exact hw_val r'
        rw [hlk] at hjk hkl; rw [hwr_val] at hkl
        have hlt_row : lam.rowLen r'.val < lam.rowLen r.val := by have := hrow_pos r; omega
        have hrr' : r < r' := by
          by_contra hle; have := lam.rowLen_anti r'.val r.val (Nat.le_of_not_lt hle); omega
        have := hrow_pos r'
        exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrr', by omega, hlt_row⟩, hkeq⟩
    have hldp : legDoublePrime n (lamZero n lam) wr j =
        (Finset.univ.filter (fun r' : Fin m => r < r' ∧ lam.rowLen r'.val = lam.rowLen r.val)).card := by
      unfold legDoublePrime
      refine (Finset.card_bij (fun r' _ => ⟨(wEquiv r').val, lt_of_lt_of_le (wEquiv r').isLt hm_le⟩) ?_ ?_ ?_).symm
      · intro r' hr'
        obtain ⟨hrr', heq⟩ := (Finset.mem_filter.mp hr').2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw_val r', hwr_val]
        exact ⟨Fin.lt_def.mpr (hw_eq_lt r r' heq.symm hrr'), by omega, by omega⟩
      · intro a _ b _ h; exact wEquiv.injective (Fin.ext (by simpa using congr_arg Fin.val h))
      · intro k hk
        obtain ⟨hwrk, hjk, hkl⟩ := (Finset.mem_filter.mp hk).2
        have hkm : k.val < m := by
          by_contra hge
          have hge' : ¬ k.val < lam.rowLens.length := hge
          have : lamZero n lam k = 0 := by simp only [lamZero, if_neg hge']
          omega
        let r' := wEquiv.symm ⟨k.val, hkm⟩
        have hkeq : (⟨(wEquiv r').val, lt_of_lt_of_le (wEquiv r').isLt hm_le⟩ : Fin n) = k := by
          apply Fin.ext; simp only [r', Equiv.apply_symm_apply]
        have hlk : lamZero n lam k = lam.rowLen r'.val - 1 := by rw [← hkeq]; exact hw_val r'
        rw [hlk] at hjk hkl; rw [hwr_val] at hkl
        have hle_row : lam.rowLen r'.val ≤ lam.rowLen r.val := by have := hrow_pos r'; omega
        have hge_row : lam.rowLen r.val ≤ lam.rowLen r'.val := by
          by_contra hlt_row
          have hltw := hw_lt r' r (Nat.lt_of_not_le hlt_row)
          have hwrk' : wEquiv r < wEquiv r' := Fin.lt_def.mpr (by rw [← hkeq] at hwrk; exact hwrk)
          exact lt_asymm hltw hwrk'
        have heq_row : lam.rowLen r'.val = lam.rowLen r.val := le_antisymm hle_row hge_row
        have hrr' : r < r' := by
          by_contra hle
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with h1 | h1
          · have : r' = r := Fin.ext h1; subst this; rw [← hkeq] at hwrk; exact lt_irrefl _ hwrk
          · have hltw := hw_eq_lt r' r heq_row (Fin.lt_def.mpr h1)
            have hwrk' : wEquiv r < wEquiv r' := Fin.lt_def.mpr (by rw [← hkeq] at hwrk; exact hwrk)
            exact lt_asymm hltw hwrk'
        exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrr', heq_row⟩, hkeq⟩
    have hleg : legComp n (lamZero n lam) wr j = leg lam (r.val, j) := by
      unfold legComp leg
      rw [hlp, hldp]
      have hdisj : Disjoint (Finset.univ.filter (fun r' : Fin m => r < r' ∧ j < lam.rowLen r'.val ∧ lam.rowLen r'.val < lam.rowLen r.val))
          (Finset.univ.filter (fun r' : Fin m => r < r' ∧ lam.rowLen r'.val = lam.rowLen r.val)) := by
        rw [Finset.disjoint_left]; intro r' h1 h2
        have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : Finset.univ.filter (fun r' : Fin m => r < r' ∧ j < lam.rowLen r'.val ∧ lam.rowLen r'.val < lam.rowLen r.val) ∪
          Finset.univ.filter (fun r' : Fin m => r < r' ∧ lam.rowLen r'.val = lam.rowLen r.val) =
          Finset.univ.filter (fun r' : Fin m => r < r' ∧ j < lam.rowLen r'.val) := by
        ext r'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2⟩
          · exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          have hle : lam.rowLen r'.val ≤ lam.rowLen r.val := lam.rowLen_anti r.val r'.val h1.le
          rcases eq_or_lt_of_le hle with h | h
          · exact Or.inr ⟨h1, h⟩
          · exact Or.inl ⟨h1, h2, h⟩
      rw [hunion]
      -- `{r' : Fin m | r < r' ∧ j < lam.rowLen r'}` has cardinality `lam.colLen j - (r.val + 1)`!
      have hbij : (Finset.univ.filter (fun r' : Fin m => r < r' ∧ j < lam.rowLen r'.val)).card =
          (Finset.Ico (r.val + 1) (lam.colLen j)).card := by
        refine Finset.card_bij (fun r' _ => r'.val) ?_ ?_ ?_
        · intro r' hr'; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr').2
          rw [Finset.mem_Ico]
          exact ⟨by have : r.val < r'.val := h1; omega,
            YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2)⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk; rw [Finset.mem_Ico] at hk
          have hmem : (k, j) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hk.2
          have hkm : k < m := by
            dsimp only [m]
            rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
            exact lam.up_left_mem le_rfl (Nat.zero_le j) hmem
          exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp only; omega),
            YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    unfold dBoxPoly hook
    change algebraMap (Polynomial ℚ) Coefficient
        (Polynomial.X * Polynomial.C ((armComp (lamZero n lam) wr j + 1 : ℕ) : ℚ) +
          Polynomial.C ((legComp n (lamZero n lam) wr j + 1 : ℕ) : ℚ)) = _
    rw [harm, hleg, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, map_one, RatFunc.algebraMap_X,
      map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  -- Now split `hookProduct lam false` into last boxes `(r, lam.rowLen r - 1)` and interior boxes `(r, j)` (`j < lam.rowLen r - 1`)!
  have hD_eq : D_coeff n (lamZero n lam) =
      ∏ r : Fin m, ∏ j ∈ Finset.range (lam.rowLen r.val - 1), hook lam (r.val, j) false := by
    unfold D_coeff D_poly
    rw [map_prod]
    have hgt : ∀ i : Fin n, m ≤ i.val →
        algebraMap (Polynomial ℚ) Coefficient (∏ j ∈ Finset.range (lamZero n lam i), dBoxPoly n (lamZero n lam) i j) = 1 := by
      intro i hi; simp only [lamZero, if_neg (show ¬ i.val < lam.rowLens.length by dsimp [m] at hi; omega), Finset.range_zero, Finset.prod_empty, map_one]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin n => i.val < m)))
          (fun i _ hi => hgt i (Nat.le_of_not_lt (by simpa using hi)))]
    refine (Finset.prod_bij (fun r _ => ⟨(wEquiv r).val, lt_of_lt_of_le (wEquiv r).isLt hm_le⟩) ?_ ?_ ?_ ?_).symm
    · intro r _; simp [(wEquiv r).isLt]
    · intro a _ b _ h; exact wEquiv.injective (Fin.ext (by simpa using congr_arg Fin.val h))
    · intro i hi; have him : i.val < m := (Finset.mem_filter.mp hi).2
      exact ⟨wEquiv.symm ⟨i.val, him⟩, Finset.mem_univ _, Fin.ext (by simp)⟩
    · intro r _
      rw [hw_val r, map_prod]
      exact Finset.prod_congr rfl fun j hj => (hd_eq_hook r j (Finset.mem_range.mp hj)).symm
  -- Last boxes give `∏ v > 0, (lam.rowLens.count v)!`
  have hlast_eq : ((∏ v ∈ (Finset.range (lam.card + 1)).erase 0, (lam.rowLens.count v).factorial : ℕ) : Coefficient) =
      ∏ r : Fin m, hook lam (r.val, lam.rowLen r.val - 1) false := by
    have hhook_last : ∀ r : Fin m, hook lam (r.val, lam.rowLen r.val - 1) false =
        (((Finset.univ.filter (fun r' : Fin m => r ≤ r' ∧ lam.rowLen r'.val = lam.rowLen r.val)).card : ℕ) : Coefficient) := by
      intro r
      have harm0 : arm lam (r.val, lam.rowLen r.val - 1) = 0 := by unfold arm; dsimp only; have := hrow_pos r; omega
      have hleg_eq : leg lam (r.val, lam.rowLen r.val - 1) + 1 =
          (Finset.univ.filter (fun r' : Fin m => r ≤ r' ∧ lam.rowLen r'.val = lam.rowLen r.val)).card := by
        unfold leg
        have hbij : (Finset.univ.filter (fun r' : Fin m => r ≤ r' ∧ lam.rowLen r'.val = lam.rowLen r.val)).card =
            (Finset.Ico r.val (lam.colLen (lam.rowLen r.val - 1))).card := by
          refine Finset.card_bij (fun r' _ => r'.val) ?_ ?_ ?_
          · intro r' hr'; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr').2
            rw [Finset.mem_Ico]
            refine ⟨h1, YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr ?_)⟩
            have := hrow_pos r; omega
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk; rw [Finset.mem_Ico] at hk
            have hmem : (k, lam.rowLen r.val - 1) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hk.2
            have hkm : k < m := by
              dsimp only [m]
              rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
              exact lam.up_left_mem le_rfl (Nat.zero_le _) hmem
            have hge : lam.rowLen r.val ≤ lam.rowLen k := by
              have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; have := hrow_pos r; omega
            have hle : lam.rowLen k ≤ lam.rowLen r.val := lam.rowLen_anti r.val k hk.1
            exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hk.1, le_antisymm hle hge⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
        have hcol_gt : r.val < lam.colLen (lam.rowLen r.val - 1) :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by have := hrow_pos r; omega))
        dsimp only; omega
      unfold hook; simp only [Bool.false_eq_true, ↓reduceIte, harm0, Nat.cast_zero, mul_zero, zero_add]
      rw [← hleg_eq, Nat.cast_add, Nat.cast_one]
    rw [Finset.prod_congr rfl fun r _ => hhook_last r, ← Nat.cast_prod]
    congr 1
    -- Group `r : Fin m` by `v = lam.rowLen r.val`!
    have hmap : ∀ r ∈ (Finset.univ : Finset (Fin m)), lam.rowLen r.val ∈ (Finset.range (lam.card + 1)).erase 0 := by
      intro r _
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨ne_of_gt (hrow_pos r), Nat.lt_succ_of_le ?_⟩
      rw [card_eq_sum_rowLen_range le_rfl]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr r.isLt)
    rw [← Finset.prod_fiberwise_of_maps_to hmap]
    refine Finset.prod_congr rfl fun v _ => ?_
    let Fv := Finset.univ.filter (fun r : Fin m => lam.rowLen r.val = v)
    have hcount : lam.rowLens.count v = Fv.card := by
      have hlist : lam.rowLens = List.ofFn (fun r : Fin m => lam.rowLen r.val) := by
        apply List.ext_getElem (by simp [m])
        intro i hi _; simp [YoungDiagram.get_rowLens]
      rw [hlist, List.count_eq_length_filter]
      have hgen_cnt : ∀ (k : ℕ) (g : Fin k → ℕ),
          ((List.ofFn g).filter (fun x => x == v)).length = (Finset.univ.filter (fun r : Fin k => g r = v)).card := by
        intro k
        induction k with
        | zero => intro g; simp
        | succ k ih =>
          intro g
          rw [List.ofFn_succ, List.filter_cons]
          have hcard_s : (Finset.univ.filter (fun r : Fin (k + 1) => g r = v)).card =
              (if g 0 = v then 1 else 0) + (Finset.univ.filter (fun r : Fin k => g r.succ = v)).card := by
            have hbi : (Finset.univ.filter (fun r : Fin (k + 1) => g r = v)) =
                (if g 0 = v then {0} else ∅) ∪ (Finset.univ.filter (fun r : Fin k => g r.succ = v)).image Fin.succ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
              refine Fin.cases ?_ ?_ r
              · split_ifs with h <;> simp [h]
              · intro j; split_ifs with h <;> simp [Fin.succ_ne_zero]
            have hd : Disjoint (if g 0 = v then ({0} : Finset (Fin (k + 1))) else ∅)
                ((Finset.univ.filter (fun r : Fin k => g r.succ = v)).image Fin.succ) := by
              split_ifs <;> simp [Fin.succ_ne_zero]
            rw [hbi, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (Fin.succ_injective k)]
            split_ifs <;> simp
          rw [hcard_s, ← ih (fun r => g r.succ)]
          by_cases h0 : g 0 = v <;> simp [h0]; omega
      simpa using hgen_cnt m (fun r : Fin m => lam.rowLen r.val)
    rw [hcount]
    -- In `Fv`, `r ↦ #{r' ∈ Fv | r ≤ r'}` is a bijection `Fv ≃ {1, ..., Fv.card}`!
    have hrank : ∀ r ∈ Fv, (Finset.univ.filter (fun r' : Fin m => r ≤ r' ∧ lam.rowLen r'.val = lam.rowLen r.val)).card =
        (Fv.filter (fun r' => r ≤ r')).card := fun r hr => by
      congr 1; ext r'; simp only [Fv, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv : lam.rowLen r.val = v := (Finset.mem_filter.mp hr).2
      rw [hv]; tauto
    rw [Finset.prod_congr rfl hrank]
    -- General lemma: for any `T : Finset (Fin m)`, `∏ r ∈ T, (T.filter (r ≤ ·)).card = T.card.factorial`!
    suffices hfact : ∀ T : Finset (Fin m), T.card.factorial = ∏ r ∈ T, (T.filter (fun r' => r ≤ r')).card from
      hfact Fv
    intro T
    induction hTc : T.card generalizing T with
    | zero => rw [Finset.card_eq_zero.mp hTc]; simp
    | succ k ih =>
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      let r0 := T.min' hTne
      have hr0T : r0 ∈ T := Finset.min'_mem T hTne
      rw [← Finset.mul_prod_erase T _ hr0T]
      have hfirst : (T.filter (fun r' => r0 ≤ r')).card = k + 1 := by
        have heq : T.filter (fun r' => r0 ≤ r') = T := Finset.filter_true_of_mem fun r' hr' => Finset.min'_le T r' hr'
        rw [heq, hTc]
      have hrest : ∀ r ∈ T.erase r0, (T.filter (fun r' => r ≤ r')).card = ((T.erase r0).filter (fun r' => r ≤ r')).card := by
        intro r hr
        congr 1; ext r'; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hr'T, hrr'⟩
          refine ⟨⟨?_, hr'T⟩, hrr'⟩
          intro h; subst h
          have hle : r0 ≤ r := Finset.min'_le T r (Finset.mem_of_mem_erase hr)
          exact (Finset.mem_erase.mp hr).1 (le_antisymm hrr' hle)
        · rintro ⟨⟨_, hr'T⟩, hrr'⟩; exact ⟨hr'T, hrr'⟩
      rw [hfirst, Finset.prod_congr rfl hrest, ← ih (T.erase r0) (by rw [Finset.card_erase_of_mem hr0T, hTc]; omega),
          Nat.factorial_succ]
  -- Combine `hlast_eq` and `hD_eq` to reconstruct `hookProduct lam false`!
  rw [hlast_eq, hD_eq, ← Finset.prod_mul_distrib]
  unfold hookProduct
  rw [Finset.prod_coe_sort lam.cells (fun b => hook lam b false)]
  have hcells : lam.cells = (Finset.univ : Finset (Fin m)).biUnion (fun r => (Finset.range (lam.rowLen r.val)).image (fun j => (r.val, j))) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hij
      have him : i < m := by
        dsimp only [m]
        rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
        exact lam.up_left_mem le_rfl (Nat.zero_le j) hij
      exact ⟨⟨i, him⟩, j, YoungDiagram.mem_iff_lt_rowLen.mp hij, rfl⟩
    · rintro ⟨r, j', hj', heq⟩
      cases heq; exact YoungDiagram.mem_iff_lt_rowLen.mpr hj'
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun r => (Finset.range (lam.rowLen r.val)).image (fun j => (r.val, j))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p ha hb
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb
    exact hab (Fin.ext (Prod.mk.inj h).1.symm)
  rw [hcells, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  conv_rhs => rw [show lam.rowLen r.val = (lam.rowLen r.val - 1) + 1 by have := hrow_pos r; omega,
      Finset.prod_range_succ, mul_comm]

/-- Knop–Sahi `Sym1` definition of the integral symmetric Jack polynomial `J_λ`. -/
def J_Sym1 (n : ℕ) (lam : YoungDiagram) : SymmetricPolynomial n :=
  if h0 : n = 0 then 1
  else
    MvPolynomial.C ((((n - lam.rowLens.length).factorial : ℕ) : Coefficient)⁻¹) *
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.rename σ ((PhiPoly (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩ : Fin n))^[lam.rowLens.length]
          (F_coeff n (lamZero n lam)))

lemma J_Sym1_isSymmetric (n : ℕ) (lam : YoungDiagram) : MvPolynomial.IsSymmetric (J_Sym1 n lam) := by
  intro τ; unfold J_Sym1
  by_cases h0 : n = 0
  · simp [h0]
  · rw [dif_neg h0, map_mul, MvPolynomial.rename_C, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) =>
        MvPolynomial.rename σ ((PhiPoly (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩ : Fin n))^[lam.rowLens.length]
          (F_coeff n (lamZero n lam))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change MvPolynomial.rename τ (MvPolynomial.rename σ _) = MvPolynomial.rename (⇑τ ∘ ⇑σ) _
    rw [MvPolynomial.rename_rename]

lemma J_Sym1_inOrbitSpan {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    InOrbitSpan n lam (J_Sym1 n lam) := by
  unfold J_Sym1
  by_cases h0 : n = 0
  · subst h0
    rw [dif_pos rfl]
    have h1 : F_coeff 0 (fun i : Fin 0 => lam.rowLen i.val) = 1 := by
      simp [F_coeff, F_poly_zero (fun i : Fin 0 => i.elim0)]
    rw [← h1]
    exact inOrbitSpan_F_coeff shapeRow_mem_orbit
  · rw [dif_neg h0]
    obtain ⟨c, _, hFeq, _⟩ := PhiIter_F_coeff_prop (Nat.pos_of_ne_zero h0) hlam
    refine inOrbitSpan_C_mul _ (inOrbitSpan_sum _ _ fun σ _ => ?_)
    rw [hFeq]
    exact inOrbitSpan_rename (inOrbitSpan_C_mul c (inOrbitSpan_F_coeff (lamMinus_mem_orbit hlam))) σ

/-- `Sym1`: leading coefficient `[x^λ] J_Sym1 n λ = hookProduct λ false`. -/
lemma J_Sym1_coeff_lead {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    (J_Sym1 n lam).coeff (shapeToFinsupp n lam) = hookProduct lam (fun _ => false) := by
  by_cases h0 : n = 0
  · subst h0
    have hcard0 : lam.card = 0 := Nat.eq_zero_of_le_zero hlam
    have hcells0 : lam.cells = ∅ := Finset.card_eq_zero.mp hcard0
    have hsh0 : shapeToFinsupp 0 lam = 0 := by ext i; exact i.elim0
    rw [J_Sym1, dif_pos rfl, hsh0, MvPolynomial.coeff_one, if_pos rfl, hookProduct,
        Finset.prod_coe_sort lam.cells (fun b => hook lam b false), hcells0, Finset.prod_empty]
  · have hpos : 0 < n := Nat.pos_of_ne_zero h0
    let m := lam.rowLens.length
    have hm_le : m ≤ n := (ks_rowLens_length_le_card lam).trans hlam
    -- By symmetry of `J_Sym1`, `.coeff (shapeToFinsupp n lam) = .coeff (compFinsupp (lamMinus n lam))`
    have hcoeff_symm : (J_Sym1 n lam).coeff (shapeToFinsupp n lam) =
        (J_Sym1 n lam).coeff (compFinsupp (lamMinus n lam)) := by
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp (lamMinus_mem_orbit hlam)
      have hmd : Finsupp.mapDomain σ (compFinsupp (lamMinus n lam)) = shapeToFinsupp n lam := by
        ext i; conv_lhs => rw [show i = σ (σ.symm i) from (Equiv.apply_symm_apply σ i).symm]
        rw [Finsupp.mapDomain_apply σ.injective, compFinsupp_apply, ← hσ]; dsimp only
        rw [Equiv.apply_symm_apply]; rfl
      have hs := congr_arg (MvPolynomial.coeff (shapeToFinsupp n lam)) (J_Sym1_isSymmetric n lam σ)
      rw [← hmd, MvPolynomial.coeff_rename_mapDomain _ σ.injective] at hs
      rw [← hmd, ← hs]
    rw [hcoeff_symm]
    unfold J_Sym1; rw [dif_neg h0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    obtain ⟨c, hcne, hFeq, hFcoeff⟩ := PhiIter_F_coeff_prop hpos hlam
    let F' := (PhiPoly (⟨n - 1, by omega⟩ : Fin n))^[m] (F_coeff n (lamZero n lam))
    -- For each `σ : Equiv.Perm (Fin n)`, `(rename σ F').coeff lamMinus = if lamMinus ∘ σ = lamMinus then D_coeff lamZero else 0`!
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (MvPolynomial.rename σ F').coeff (compFinsupp (lamMinus n lam)) =
          if lamMinus n lam ∘ σ = lamMinus n lam then D_coeff n (lamZero n lam) else 0 := by
      intro σ
      have hmd : Finsupp.mapDomain σ (compFinsupp (lamMinus n lam ∘ σ)) = compFinsupp (lamMinus n lam) := by
        ext i; conv_lhs => rw [show i = σ (σ.symm i) from (Equiv.apply_symm_apply σ i).symm]
        rw [Finsupp.mapDomain_apply σ.injective]; simp
      rw [← hmd, MvPolynomial.coeff_rename_mapDomain _ σ.injective]
      by_cases hfix : lamMinus n lam ∘ σ = lamMinus n lam
      · rw [if_pos hfix, hfix]; exact hFcoeff
      · rw [if_neg hfix]
        by_contra hnz
        have hmem : compFinsupp (lamMinus n lam ∘ σ) ∈ (F_coeff n (lamMinus n lam)).support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0'; apply hnz; rw [show F' = MvPolynomial.C c * F_coeff n (lamMinus n lam) from hFeq,
            MvPolynomial.coeff_C_mul, h0', mul_zero]
        have hsupp := (cherednikEigen_support_and_leading (F_coeff_isCherednikEigen n (lamMinus n lam))
            (F_coeff_ne_zero n (lamMinus n lam))).1 _ hmem
        have horb : (lamMinus n lam ∘ σ) ∈ orbit n lam := orbit_comp_perm (lamMinus_mem_orbit hlam) σ
        rcases lamMinus_invCount_max hlam horb with heq | hinv_lt
        · exact hfix heq
        · rcases hsupp with heq | hks
          · exact hfix (by funext l; exact congr_fun (congr_arg DFunLike.coe heq) l)
          · rcases hks with hdom | ⟨_, hinv_gt⟩
            · rw [compFinsupp_eta, (mem_orbit_iff hlam).mp horb, (mem_orbit_iff hlam).mp (lamMinus_mem_orbit hlam)] at hdom
              exact hdom.irrefl
            · exact lt_asymm hinv_lt hinv_gt
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, perm_stab_card]
    -- Compute `∏ v ∈ univ.image (lamMinus n lam), (fiber v).card! = (n - m)! * ∏ v ∈ (range (card + 1)).erase 0, (count v)!`
    have hstab : ∏ v ∈ Finset.univ.image (lamMinus n lam),
          ((Finset.univ.filter (fun i : Fin n => lamMinus n lam i = v)).card).factorial =
        (n - m).factorial * ∏ v ∈ (Finset.range (lam.card + 1)).erase 0, (lam.rowLens.count v).factorial := by
      have hfib_pos : ∀ v : ℕ, 0 < v →
          (Finset.univ.filter (fun i : Fin n => lamMinus n lam i = v)).card = lam.rowLens.count v := by
        intro v hv
        have hlist : lam.rowLens = List.ofFn (fun r : Fin m => lam.rowLen r.val) := by
          apply List.ext_getElem (by simp [m]); intro i hi _; simp [YoungDiagram.get_rowLens]
        have hcnt_eq : lam.rowLens.count v = (Finset.univ.filter (fun r : Fin m => lam.rowLen r.val = v)).card := by
          rw [hlist, List.count_eq_length_filter]
          have hgen_cnt : ∀ (k : ℕ) (g : Fin k → ℕ),
              ((List.ofFn g).filter (fun x => x == v)).length = (Finset.univ.filter (fun r : Fin k => g r = v)).card := by
            intro k; induction k with
            | zero => intro g; simp
            | succ k ih =>
              intro g; rw [List.ofFn_succ, List.filter_cons]
              have hcard_s : (Finset.univ.filter (fun r : Fin (k + 1) => g r = v)).card =
                  (if g 0 = v then 1 else 0) + (Finset.univ.filter (fun r : Fin k => g r.succ = v)).card := by
                have hbi : (Finset.univ.filter (fun r : Fin (k + 1) => g r = v)) =
                    (if g 0 = v then {0} else ∅) ∪ (Finset.univ.filter (fun r : Fin k => g r.succ = v)).image Fin.succ := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
                  refine Fin.cases ?_ ?_ r
                  · split_ifs with h <;> simp [h]
                  · intro j; split_ifs with h <;> simp [Fin.succ_ne_zero]
                have hd : Disjoint (if g 0 = v then ({0} : Finset (Fin (k + 1))) else ∅)
                    ((Finset.univ.filter (fun r : Fin k => g r.succ = v)).image Fin.succ) := by
                  split_ifs <;> simp [Fin.succ_ne_zero]
                rw [hbi, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (Fin.succ_injective k)]
                split_ifs <;> simp
              rw [hcard_s, ← ih (fun r => g r.succ)]
              by_cases h0 : g 0 = v <;> simp [h0]; omega
          simpa using hgen_cnt m (fun r : Fin m => lam.rowLen r.val)
        rw [hcnt_eq]
        refine Finset.card_bij (fun i hi => ⟨n - 1 - i.val, by
            have hge : n - m ≤ i.val := by
              by_contra hlt; have hge' : ¬ n - lam.rowLens.length ≤ i.val := hlt
              have := (Finset.mem_filter.mp hi).2; simp only [lamMinus, if_neg hge'] at this; omega
            have := i.isLt; omega⟩) ?_ ?_ ?_
        · intro i hi
          have hge : n - m ≤ i.val := by
            by_contra hlt; have hge' : ¬ n - lam.rowLens.length ≤ i.val := hlt
            have := (Finset.mem_filter.mp hi).2; simp only [lamMinus, if_neg hge'] at this; omega
          have hge' : n - lam.rowLens.length ≤ i.val := hge
          have heq := (Finset.mem_filter.mp hi).2; simp only [lamMinus, if_pos hge'] at heq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; have := a.isLt; have := b.isLt; omega)
        · intro r hr
          have heq : lam.rowLen r.val = v := (Finset.mem_filter.mp hr).2
          refine ⟨⟨n - 1 - r.val, by have := r.isLt; omega⟩, ?_, Fin.ext (by have := r.isLt; simp; omega)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [lamMinus, if_pos (show n - lam.rowLens.length ≤ n - 1 - r.val by have := r.isLt; dsimp [m] at *; omega)]
          rw [show n - 1 - (n - 1 - r.val) = r.val by have := r.isLt; omega]
          exact heq
      have hfib0 : (Finset.univ.filter (fun i : Fin n => lamMinus n lam i = 0)).card = n - m := by
        have heq : Finset.univ.filter (fun i : Fin n => lamMinus n lam i = 0) =
            Finset.univ.filter (fun i : Fin n => i.val < n - m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hge : n - m ≤ i.val
          · have hge' : n - lam.rowLens.length ≤ i.val := hge
            have hval : lamMinus n lam i = lam.rowLen (n - 1 - i.val) := by simp only [lamMinus, if_pos hge']
            rw [hval]
            have hlt : n - 1 - i.val < lam.rowLens.length := by have := i.isLt; dsimp [m] at hge; omega
            rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen] at hlt
            constructor <;> intro h <;> omega
          · have hge' : ¬ n - lam.rowLens.length ≤ i.val := hge
            have hval : lamMinus n lam i = 0 := by simp only [lamMinus, if_neg hge']
            rw [hval]; constructor <;> intro _ <;> omega
        rw [heq]
        have hbij : Finset.univ.filter (fun i : Fin n => i.val < n - m) =
            (Finset.range (n - m)).attach.image (fun r => ⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) (Nat.sub_le n m)⟩) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Finset.mem_range, Subtype.exists]
          exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
        rw [hbij, Finset.card_image_of_injective]; · simp
        · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
      have himg_sub : (Finset.univ.image (lamMinus n lam)).erase 0 ⊆ (Finset.range (lam.card + 1)).erase 0 := by
        intro v hv
        obtain ⟨hv0, hv_img⟩ := Finset.mem_erase.mp hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv_img
        rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨hv0, Nat.lt_succ_of_le ?_⟩
        by_cases hge : n - m ≤ i.val
        · have hge' : n - lam.rowLens.length ≤ i.val := hge
          have hval : lamMinus n lam i = lam.rowLen (n - 1 - i.val) := by simp only [lamMinus, if_pos hge']
          rw [hval, card_eq_sum_rowLen_range le_rfl]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by have := i.isLt; dsimp [m] at hge; omega))
        · have hge' : ¬ n - lam.rowLens.length ≤ i.val := hge
          have hval : lamMinus n lam i = 0 := by simp only [lamMinus, if_neg hge']
          rw [hval] at hv0; exact absurd rfl hv0
      have hpos_prod : ∏ v ∈ (Finset.univ.image (lamMinus n lam)).erase 0,
            ((Finset.univ.filter (fun i : Fin n => lamMinus n lam i = v)).card).factorial =
          ∏ v ∈ (Finset.range (lam.card + 1)).erase 0, (lam.rowLens.count v).factorial := by
        rw [Finset.prod_subset himg_sub]
        · refine Finset.prod_congr rfl fun v hv => by rw [hfib_pos v (Nat.pos_of_ne_zero (Finset.mem_erase.mp hv).1)]
        · intro v hv hnot
          have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
          have hzero : (Finset.univ.filter (fun i : Fin n => lamMinus n lam i = v)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hi
            exact hnot (Finset.mem_erase.mpr ⟨hv0, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩⟩)
          rw [hzero, Nat.factorial_zero]
      by_cases h0_mem : (0 : ℕ) ∈ Finset.univ.image (lamMinus n lam)
      · rw [← Finset.mul_prod_erase _ _ h0_mem, hfib0, hpos_prod]
      · have hnm0 : n - m = 0 := by
          by_contra hne
          apply h0_mem
          refine Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, ?_⟩
          simp only [lamMinus, if_neg (show ¬ n - lam.rowLens.length ≤ 0 by dsimp [m] at hne; omega)]
        rw [hnm0, Nat.factorial_zero, one_mul, ← hpos_prod]
        congr 1; exact (Finset.erase_eq_of_notMem h0_mem).symm
    rw [hstab, Nat.cast_mul, ← mul_assoc, ← mul_assoc]
    have hfac_ne : (((n - m).factorial : ℕ) : Coefficient) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [inv_mul_cancel₀ hfac_ne, one_mul]
    exact u_mul_D_lamZero_eq_hookProduct hlam

/-- Counting helper: permutations sending the last `m` positions into `{0, ..., d - 1}`. -/
lemma card_perm_tail_lt (n m d : ℕ) (hm_le : m ≤ d) (hd_le : d ≤ n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ j : Fin n, n - m ≤ j.val → (σ j).val < d)).card * (d - m).factorial =
    (n - m).factorial * d.factorial := by
  induction m with
  | zero =>
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ j : Fin n, n - 0 ≤ j.val → (σ j).val < d) = Finset.univ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, iff_true]
      intro j hj; exact absurd hj (not_le.mpr j.isLt)
    rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.sub_zero, Nat.sub_zero]
  | succ k ih =>
    let Sk := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin n, n - k ≤ j.val → (σ j).val < d)
    let Sk1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin n, n - (k + 1) ≤ j.val → (σ j).val < d)
    let j₀ : Fin n := ⟨n - (k + 1), by omega⟩
    let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)
    have htail_card : tail.card = k := by
      have hbij : tail = (Finset.range k).attach.image (fun r => ⟨n - k + r.1, by have := Finset.mem_range.mp r.2; omega⟩) := by
        ext j; simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_range, Subtype.exists]
        exact ⟨fun hj => ⟨j.val - (n - k), by have := j.isLt; omega, Fin.ext (by simp; omega)⟩,
          fun ⟨r, hr, hreq⟩ => by have hval := congr_arg Fin.val hreq; dsimp at hval; omega⟩
      rw [hbij, Finset.card_image_of_injective]; · simp
      · intro a b h; exact Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    have hj₀_not : j₀ ∉ tail := by simp [tail, j₀]; omega
    -- Double count `P1 := {(σ, a) | σ ∈ Sk ∧ a < d ∧ a ∉ tail.image σ}` vs `P2 := {(τ, b) | τ ∈ Sk1 ∧ b ∉ tail.image τ}`!
    let P1 : Finset (Equiv.Perm (Fin n) × Fin n) :=
      Sk.biUnion fun σ => (Finset.univ.filter (fun a : Fin n => a.val < d ∧ a ∉ tail.image σ)).image (fun a => (σ, a))
    let P2 : Finset (Equiv.Perm (Fin n) × Fin n) :=
      Sk1.biUnion fun τ => (Finset.univ.filter (fun b : Fin n => b ∉ tail.image τ)).image (fun b => (τ, b))
    have hcard_P1 : P1.card = Sk.card * (d - k) := by
      rw [Finset.card_biUnion]
      · trans ∑ _σ ∈ Sk, (d - k)
        · refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          have hsub : tail.image σ ⊆ Finset.univ.filter (fun a : Fin n => a.val < d) := by
            intro a ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2 j (Finset.mem_filter.mp hj).2⟩
          have heq : Finset.univ.filter (fun a : Fin n => a.val < d ∧ a ∉ tail.image σ) =
              Finset.univ.filter (fun a : Fin n => a.val < d) \ tail.image σ := by
            ext a; simp [Finset.mem_sdiff]
          have hd_card : (Finset.univ.filter (fun a : Fin n => a.val < d)).card = d := by
            have hbij : Finset.univ.filter (fun a : Fin n => a.val < d) =
                (Finset.range d).attach.image (fun r => ⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) hd_le⟩) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Finset.mem_range, Subtype.exists]
              exact ⟨fun ha => ⟨a.val, ha, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
            rw [hbij, Finset.card_image_of_injective]; · simp
            · intro x y h; exact Subtype.ext (congr_arg Fin.val h)
          rw [heq, Finset.card_sdiff_of_subset hsub, hd_card, Finset.card_image_of_injective _ σ.injective, htail_card]
        · simp
      · intro σ₁ _ σ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj h).1.symm
    have hcard_P2 : P2.card = Sk1.card * (n - k) := by
      rw [Finset.card_biUnion]
      · trans ∑ _τ ∈ Sk1, (n - k)
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          have heq : Finset.univ.filter (fun b : Fin n => b ∉ tail.image τ) = Finset.univ \ tail.image τ := by
            ext b; simp [Finset.mem_sdiff]
          rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_image_of_injective _ τ.injective, htail_card]
        · simp
      · intro τ₁ _ τ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj h).1.symm
    have hbij_P : P1.card = P2.card := by
      refine Finset.card_bij (fun p _ => (Equiv.swap (p.1 j₀) p.2 * p.1, p.1 j₀)) ?_ ?_ ?_
      · rintro ⟨σ, a⟩ hp
        obtain ⟨σ', hσ', ha_img⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp ha_img
        cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2
        obtain ⟨ha_lt, ha_not⟩ := (Finset.mem_filter.mp ha').2
        have htail_eq : ∀ j ∈ tail, (Equiv.swap (σ j₀) a * σ) j = σ j := fun j hj => by
          have h1 : σ j ≠ σ j₀ := fun h => hj₀_not (σ.injective h ▸ hj)
          have h2 : σ j ≠ a := fun h => ha_not (Finset.mem_image.mpr ⟨j, hj, h⟩)
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have himg_eq : tail.image (Equiv.swap (σ j₀) a * σ) = tail.image σ :=
          Finset.image_congr htail_eq
        refine Finset.mem_biUnion.mpr ⟨Equiv.swap (σ j₀) a * σ, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
          by_cases hjk : n - k ≤ j.val
          · have hjT : j ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
            rw [htail_eq j hjT]; exact (Finset.mem_filter.mp hσ').2 j hjk
          · have hjj₀ : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
            subst hjj₀; simpa [Equiv.Perm.mul_apply] using ha_lt
        · refine Finset.mem_image.mpr ⟨σ j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [himg_eq]; intro hmem; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          exact hj₀_not (σ.injective hjeq ▸ hj)
      · rintro ⟨σ₁, a₁⟩ _ ⟨σ₂, a₂⟩ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have ha_eq : a₁ = a₂ := by
          have := congr_arg (fun f : Equiv.Perm (Fin n) => f j₀) h1
          simpa [Equiv.Perm.mul_apply] using this
        subst ha_eq
        have hσ_eq : σ₁ = σ₂ := by
          rw [h2] at h1
          exact mul_left_cancel h1
        exact Prod.ext hσ_eq rfl
      · rintro ⟨τ, b⟩ hp
        obtain ⟨τ', hτ', hb_img⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hb_img
        cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2
        have hb_not : b ∉ tail.image τ := (Finset.mem_filter.mp hb').2
        let σ : Equiv.Perm (Fin n) := Equiv.swap b (τ j₀) * τ
        have htail_eq : ∀ j ∈ tail, σ j = τ j := fun j hj => by
          have h1 : τ j ≠ b := fun h => hb_not (Finset.mem_image.mpr ⟨j, hj, h⟩)
          have h2 : τ j ≠ τ j₀ := fun h => hj₀_not (τ.injective h ▸ hj)
          simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have himg_eq : tail.image σ = tail.image τ := Finset.image_congr htail_eq
        have hσj₀ : σ j₀ = b := by simp [σ, Equiv.Perm.mul_apply]
        refine ⟨(σ, τ j₀), ?_, ?_⟩
        · refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
          · have hjT : j ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [htail_eq j hjT]; exact (Finset.mem_filter.mp hτ').2 j (by omega)
          · refine Finset.mem_image.mpr ⟨τ j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · exact (Finset.mem_filter.mp hτ').2 j₀ (by simp [j₀])
            · rw [himg_eq]; intro hmem; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
              exact hj₀_not (τ.injective hjeq ▸ hj)
        · refine Prod.ext ?_ hσj₀
          rw [hσj₀]; dsimp only [σ]; rw [← mul_assoc]
          have hsq : Equiv.swap b (τ j₀) * Equiv.swap b (τ j₀) = 1 := Equiv.swap_mul_self _ _
          rw [hsq, one_mul]
    rw [hcard_P1, hcard_P2] at hbij_P
    have hih := ih (by omega)
    have hfac_d : (d - k) * (d - (k + 1)).factorial = (d - k).factorial := by
      rw [show d - k = (d - (k + 1)) + 1 by omega, Nat.factorial_succ]
    have hfac_n : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
    have hmul : (n - k) * (Sk1.card * (d - (k + 1)).factorial) =
        (n - k) * ((n - (k + 1)).factorial * d.factorial) := by
      calc (n - k) * (Sk1.card * (d - (k + 1)).factorial)
          = (Sk1.card * (n - k)) * (d - (k + 1)).factorial := by ring
        _ = (Sk.card * (d - k)) * (d - (k + 1)).factorial := by rw [← hbij_P]
        _ = Sk.card * ((d - k) * (d - (k + 1)).factorial) := by ring
        _ = Sk.card * (d - k).factorial := by rw [hfac_d]
        _ = (n - k).factorial * d.factorial := hih
        _ = (n - k) * ((n - (k + 1)).factorial * d.factorial) := by rw [← hfac_n]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - k) hmul

/-- `CoeffS`: `[x_0 ... x_{d-1}] J_Sym1 n λ = d!` for `d = |λ| ≤ n`. -/
lemma J_Sym1_coeff_sqf {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    (J_Sym1 n lam).coeff (compFinsupp (sqfExp n 0 lam.card)) = (lam.card.factorial : Coefficient) := by
  by_cases h0 : n = 0
  · subst h0
    have hcard0 : lam.card = 0 := Nat.eq_zero_of_le_zero hlam
    have hsq0 : compFinsupp (sqfExp 0 0 lam.card) = 0 := by ext i; exact i.elim0
    rw [hsq0, hcard0, J_Sym1, dif_pos rfl, MvPolynomial.coeff_one, if_pos rfl]; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero h0
    let m := lam.rowLens.length
    let d := lam.card
    have hm_le : m ≤ d := ks_rowLens_length_le_card lam
    have hd_le : d ≤ n := hlam
    have hsum_lz : ∑ i : Fin n, lamZero n lam i = d - m := by
      have hpart : ∑ i : Fin n, lamZero n lam i = ∑ r ∈ Finset.range m, (lam.rowLen r - 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin n => i.val < m)))
              (fun i _ hi => by simp only [lamZero, if_neg (show ¬ i.val < lam.rowLens.length by simpa [m] using hi)])]
        refine Finset.sum_bij (fun i _ => m - 1 - i.val) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range]; have : i.val < m := (Finset.mem_filter.mp hi).2; omega
        · intro a ha b hb h; have : a.val < m := (Finset.mem_filter.mp ha).2
          have : b.val < m := (Finset.mem_filter.mp hb).2; exact Fin.ext (by omega)
        · intro r hr; rw [Finset.mem_range] at hr
          refine ⟨⟨m - 1 - r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by simp; omega⟩
        · intro i hi; have him : i.val < lam.rowLens.length := (Finset.mem_filter.mp hi).2; simp only [lamZero, if_pos him]; rfl
      rw [hpart]
      have hrow_pos : ∀ r ∈ Finset.range m, 1 ≤ lam.rowLen r := fun r hr => by
        rw [Finset.mem_range] at hr; dsimp only [m] at hr
        rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen] at hr
        exact hr
      have hadd : (∑ r ∈ Finset.range m, (lam.rowLen r - 1)) + m = d := by
        have hm_sum : m = ∑ _ ∈ Finset.range m, 1 := by simp
        conv_lhs => arg 2; rw [hm_sum]
        rw [← Finset.sum_add_distrib]
        calc ∑ r ∈ Finset.range m, (lam.rowLen r - 1 + 1)
            = ∑ r ∈ Finset.range m, lam.rowLen r := Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hrow_pos r hr)
          _ = d := (card_eq_sum_rowLen_range le_rfl).symm
      omega
    have hlz_tail : ∀ i : Fin n, m ≤ i.val → lamZero n lam i = 0 := fun i hi => by
      simp only [lamZero, if_neg (show ¬ i.val < lam.rowLens.length by dsimp [m] at hi; omega)]
    let lastN : Fin n := ⟨n - 1, by omega⟩
    let τ : Equiv.Perm (Fin n) := cycPerm lastN
    have hτ_zero : ∀ x : Fin n, x.val = 0 → (τ x).val = n - 1 := fun x hx => by
      simp only [τ, cycPerm, Equiv.coe_fn_mk, if_pos hx, lastN]
    have hτ_pos : ∀ x : Fin n, x.val ≠ 0 → (τ x).val = x.val - 1 := fun x hx => by
      have hle : x.val ≤ lastN.val := by have := x.isLt; dsimp [lastN]; omega
      simp only [τ, cycPerm, Equiv.coe_fn_mk, if_neg hx, if_pos hle]
    -- Compute `τ^m` explicitly: `j < m ↦ j + (n - m)`, `j ≥ m ↦ j - m`!
    have hτ_pow : ∀ (k : ℕ), k ≤ n → ∀ j : Fin n,
        ((τ ^ k) j).val = if j.val < k then j.val + (n - k) else j.val - k := by
      intro k
      induction k with
      | zero => intro _ j; simp
      | succ k ih =>
        intro hk j
        have hstep : (τ ^ (k + 1)) j = τ ((τ ^ k) j) := by rw [pow_succ']; rfl
        rw [hstep]
        have hih := ih (by omega) j
        by_cases hj0 : ((τ ^ k) j).val = 0
        · rw [hτ_zero _ hj0]
          by_cases hjk : j.val < k
          · rw [if_pos hjk] at hih; omega
          · rw [if_neg hjk] at hih
            have hjk_eq : j.val = k := by omega
            rw [if_pos (by omega : j.val < k + 1)]; omega
        · rw [hτ_pos _ hj0, hih]
          by_cases hjk : j.val < k
          · rw [if_pos hjk, if_pos (by omega : j.val < k + 1)]; omega
          · rw [if_neg hjk] at hih ⊢
            have hgt : k < j.val := by omega
            rw [if_neg (by omega : ¬ j.val < k + 1)]; omega
    unfold J_Sym1; rw [dif_neg h0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    have hF'_eq := PhiIter_explicit hpos (le_trans hm_le hd_le) (F_coeff n (lamZero n lam))
    -- Compute `(rename σ F').coeff (sqfExp n 0 d)` for every `σ : Equiv.Perm (Fin n)`
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (MvPolynomial.rename σ ((PhiPoly lastN)^[m] (F_coeff n (lamZero n lam)))).coeff (compFinsupp (sqfExp n 0 d)) =
          if ∀ j : Fin n, n - m ≤ j.val → (σ j).val < d then (((d - m).factorial : ℕ) : Coefficient) else 0 := by
      intro σ
      have hmd : Finsupp.mapDomain σ (compFinsupp (sqfExp n 0 d ∘ σ)) = compFinsupp (sqfExp n 0 d) := by
        ext i; conv_lhs => rw [show i = σ (σ.symm i) from (Equiv.apply_symm_apply σ i).symm]
        rw [Finsupp.mapDomain_apply σ.injective]; simp
      rw [← hmd, MvPolynomial.coeff_rename_mapDomain _ σ.injective, hF'_eq]
      -- Pull off the monomial `∏_{j ≥ n - m} X j`
      let eTail : Fin n →₀ ℕ := compFinsupp (fun j : Fin n => if n - m ≤ j.val then 1 else 0)
      have hprod_mon : (∏ j ∈ Finset.univ.filter (fun j : Fin n => n - m ≤ j.val), (MvPolynomial.X j : SymmetricPolynomial n)) =
          MvPolynomial.monomial eTail 1 := by
        have hgen : ∀ S : Finset (Fin n),
            (∏ j ∈ S, (MvPolynomial.X j : SymmetricPolynomial n)) =
              MvPolynomial.monomial (compFinsupp (fun j : Fin n => if j ∈ S then 1 else 0)) 1 := by
          intro S; induction S using Finset.induction_on with
          | empty =>
            have h0' : compFinsupp (fun _ : Fin n => (0 : ℕ)) = 0 := by ext i; rfl
            simpa [h0'] using (MvPolynomial.monomial_zero' (R := Coefficient) (σ := Fin n)).symm
          | insert a T ha ih =>
            rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            apply congr_arg (fun d' => MvPolynomial.monomial d' (1 : Coefficient))
            ext j; simp only [Finsupp.add_apply, compFinsupp_apply, Finset.mem_insert]
            by_cases hja : j = a
            · subst j; simp [ha]
            · simp [hja, Finsupp.single_eq_of_ne hja]
        rw [hgen]; apply congr_arg (fun d' => MvPolynomial.monomial d' (1 : Coefficient)); ext j; simp [eTail]
      rw [hprod_mon]
      by_cases hcond : ∀ j : Fin n, n - m ≤ j.val → (σ j).val < d
      · rw [if_pos hcond]
        -- Build `b : Fin n → ℕ` with `eTail + compFinsupp (b ∘ (τ^m).symm) = compFinsupp (sqfExp n 0 d ∘ σ)`
        let b : Fin n → ℕ := fun j => if j.val < m then 0 else sqfExp n 0 d (σ ((τ ^ m) j))
        have hadd_eq : eTail + Finsupp.mapDomain (τ ^ m) (compFinsupp b) = compFinsupp (sqfExp n 0 d ∘ σ) := by
          ext j; rw [Finsupp.add_apply]
          have hmd2 : Finsupp.mapDomain (τ ^ m) (compFinsupp b) j = b ((τ ^ m).symm j) := by
            conv_lhs => rw [show j = (τ ^ m) ((τ ^ m).symm j) from (Equiv.apply_symm_apply _ _).symm]
            rw [Finsupp.mapDomain_apply (τ ^ m).injective, compFinsupp_apply]
          rw [hmd2]
          simp only [eTail, b, compFinsupp_apply, Function.comp_apply, Equiv.apply_symm_apply]
          by_cases hge : n - m ≤ j.val
          · have hlt_symm : ((τ ^ m).symm j).val < m := by
              have hval := hτ_pow m (le_trans hm_le hd_le) ((τ ^ m).symm j)
              rw [Equiv.apply_symm_apply] at hval
              by_contra hnot; rw [if_neg hnot] at hval; have := ((τ ^ m).symm j).isLt; omega
            rw [if_pos hge, if_pos hlt_symm, add_zero]
            simp [sqfExp, hcond j hge]
          · have hge_symm : ¬ ((τ ^ m).symm j).val < m := by
              have hval := hτ_pow m (le_trans hm_le hd_le) ((τ ^ m).symm j)
              rw [Equiv.apply_symm_apply] at hval
              intro hlt; rw [if_pos hlt] at hval; omega
            rw [if_neg hge, if_neg hge_symm, zero_add]
        rw [← hadd_eq, MvPolynomial.coeff_monomial_mul', if_pos le_self_add, one_mul, add_tsub_cancel_left]
        change (MvPolynomial.rename (τ ^ m) (F_coeff n (lamZero n lam))).coeff (Finsupp.mapDomain (τ ^ m) (compFinsupp b)) = _
        rw [MvPolynomial.coeff_rename_mapDomain _ (τ ^ m).injective]
        -- Now `b` is 0 on `< m`, 0-1 on `≥ m`, with exactly `d - m` ones on `≥ m`!
        -- Map `{j | b j = 1}` to `{j | m ≤ j < d}` by a permutation `ρ` fixing `< m`!
        let B1 := Finset.univ.filter (fun j : Fin n => b j = 1)
        let C1 := Finset.univ.filter (fun j : Fin n => m ≤ j.val ∧ j.val < d)
        have hB1_sub : ∀ j ∈ B1, m ≤ j.val := fun j hj => by
          have hb1 : b j = 1 := (Finset.mem_filter.mp hj).2
          by_contra hlt; simp [b, Nat.lt_of_not_le hlt] at hb1
        have hB1_card : B1.card = d - m := by
          -- Bijection between `B1` and `{i : Fin n | i.val < d} \ {σ j | n - m ≤ j}` via `j ↦ σ ((τ^m) j)`!
          have hdisj : Disjoint ((Finset.univ.filter (fun j : Fin n => n - m ≤ j.val)).image σ)
              (B1.image (fun j => σ ((τ ^ m) j))) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp h2
            have hj1' : n - m ≤ j1.val := (Finset.mem_filter.mp hj1).2
            have hj2' : m ≤ j2.val := hB1_sub j2 hj2
            have hjeq : (τ ^ m) j2 = j1 := σ.injective heq
            have hval := hτ_pow m (le_trans hm_le hd_le) j2
            rw [if_neg (not_lt.mpr hj2'), hjeq] at hval; have := j2.isLt; omega
          have hunion : (Finset.univ.filter (fun j : Fin n => n - m ≤ j.val)).image σ ∪
              B1.image (fun j => σ ((τ ^ m) j)) = Finset.univ.filter (fun i : Fin n => i.val < d) := by
            ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
              · exact hcond j hj
              · have hge := hB1_sub j hj
                have hj1 : b j = 1 := (Finset.mem_filter.mp hj).2
                simp only [b, not_lt.mpr hge, ↓reduceIte, sqfExp, Nat.zero_le, true_and, zero_add] at hj1
                by_contra hnot; rw [if_neg hnot] at hj1; omega
            · intro hi
              let j := σ.symm i
              by_cases hge : n - m ≤ j.val
              · exact Or.inl ⟨j, hge, Equiv.apply_symm_apply σ i⟩
              · right; refine ⟨(τ ^ m).symm j, ?_, by simp [j]⟩
                have hge_symm : m ≤ ((τ ^ m).symm j).val := by
                  have hval := hτ_pow m (le_trans hm_le hd_le) ((τ ^ m).symm j)
                  rw [Equiv.apply_symm_apply] at hval
                  by_contra hlt; rw [if_pos (Nat.lt_of_not_le hlt)] at hval; omega
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [b, not_lt.mpr hge_symm, ↓reduceIte, Equiv.apply_symm_apply, j, sqfExp, Nat.zero_le, true_and, zero_add, if_pos hi]
          have hcard_u := congr_arg Finset.card hunion
          have hinj2 : Function.Injective (fun j : Fin n => σ ((τ ^ m) j)) := fun x y h => (τ ^ m).injective (σ.injective h)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.injective,
              Finset.card_image_of_injective _ hinj2] at hcard_u
          have hc1 : (Finset.univ.filter (fun j : Fin n => n - m ≤ j.val)).card = m := by
            have hbij : Finset.univ.filter (fun j : Fin n => n - m ≤ j.val) =
                (Finset.range m).attach.image (fun r => ⟨n - m + r.1, by have := Finset.mem_range.mp r.2; omega⟩) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
                Finset.mem_range, Subtype.exists]
              exact ⟨fun hj => ⟨j.val - (n - m), by have := j.isLt; omega, Fin.ext (by simp; omega)⟩,
                fun ⟨r, hr, hreq⟩ => by subst hreq; simp⟩
            rw [hbij, Finset.card_image_of_injective]; · simp
            · intro x y h; exact Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
          have hc2 : (Finset.univ.filter (fun i : Fin n => i.val < d)).card = d := by
            have hbij : Finset.univ.filter (fun i : Fin n => i.val < d) =
                (Finset.range d).attach.image (fun r => ⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) hd_le⟩) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
                Finset.mem_range, Subtype.exists]
              exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨r, hr, hreq⟩ => hreq ▸ hr⟩
            rw [hbij, Finset.card_image_of_injective]; · simp
            · intro x y h; exact Subtype.ext (congr_arg Fin.val h)
          omega
        have hC1_card : C1.card = d - m := by
          refine (Finset.card_bij (fun (j : Fin n) _ => j.val - m) ?_ ?_ ?_).trans (Finset.card_range (d - m))
          · intro j hj; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h; obtain ⟨ha1, _⟩ := (Finset.mem_filter.mp ha).2; obtain ⟨hb1, _⟩ := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨⟨m + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        -- Build `ρ : Equiv.Perm (Fin n)` fixing `< m` and mapping `B1` onto `C1`!
        let T := Finset.univ.filter (fun j : Fin n => m ≤ j.val)
        have hB1T : B1 ⊆ T := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1_sub j hj⟩
        have hC1T : C1 ⊆ T := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
        have hcomp_card : (T \ B1).card = (T \ C1).card := by
          rw [Finset.card_sdiff_of_subset hB1T, Finset.card_sdiff_of_subset hC1T, hB1_card, hC1_card]
        have e1 : ↥B1 ≃ ↥C1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hB1_card, hC1_card])
        have e2 : ↥(T \ B1) ≃ ↥(T \ C1) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card])
        let ρ : Equiv.Perm (Fin n) :=
          { toFun := fun j =>
              if h1 : j ∈ B1 then (e1 ⟨j, h1⟩).1
              else if h2 : j ∈ T \ B1 then (e2 ⟨j, h2⟩).1
              else j
            invFun := fun j =>
              if h1 : j ∈ C1 then (e1.symm ⟨j, h1⟩).1
              else if h2 : j ∈ T \ C1 then (e2.symm ⟨j, h2⟩).1
              else j
            left_inv := fun j => by
              dsimp only
              by_cases h1 : j ∈ B1
              · rw [dif_pos h1, dif_pos (e1 ⟨j, h1⟩).2]
                exact congr_arg Subtype.val (e1.symm_apply_apply ⟨j, h1⟩)
              · by_cases h2 : j ∈ T \ B1
                · have hnotC : (e2 ⟨j, h2⟩).1 ∉ C1 := (Finset.mem_sdiff.mp (e2 ⟨j, h2⟩).2).2
                  rw [dif_neg h1, dif_pos h2, dif_neg hnotC, dif_pos (e2 ⟨j, h2⟩).2]
                  exact congr_arg Subtype.val (e2.symm_apply_apply ⟨j, h2⟩)
                · have hnotT : j ∉ T := fun hjT => h2 (Finset.mem_sdiff.mpr ⟨hjT, h1⟩)
                  have hnotC : j ∉ C1 := fun hjC => hnotT (hC1T hjC)
                  have hnotTC : j ∉ T \ C1 := fun h => hnotT (Finset.mem_sdiff.mp h).1
                  rw [dif_neg h1, dif_neg h2, dif_neg hnotC, dif_neg hnotTC]
            right_inv := fun j => by
              dsimp only
              by_cases h1 : j ∈ C1
              · rw [dif_pos h1, dif_pos (e1.symm ⟨j, h1⟩).2]
                exact congr_arg Subtype.val (e1.apply_symm_apply ⟨j, h1⟩)
              · by_cases h2 : j ∈ T \ C1
                · have hnotB : (e2.symm ⟨j, h2⟩).1 ∉ B1 := (Finset.mem_sdiff.mp (e2.symm ⟨j, h2⟩).2).2
                  rw [dif_neg h1, dif_pos h2, dif_neg hnotB, dif_pos (e2.symm ⟨j, h2⟩).2]
                  exact congr_arg Subtype.val (e2.apply_symm_apply ⟨j, h2⟩)
                · have hnotT : j ∉ T := fun hjT => h2 (Finset.mem_sdiff.mpr ⟨hjT, h1⟩)
                  have hnotB : j ∉ B1 := fun hjB => hnotT (hB1T hjB)
                  have hnotTB : j ∉ T \ B1 := fun h => hnotT (Finset.mem_sdiff.mp h).1
                  rw [dif_neg h1, dif_neg h2, dif_neg hnotB, dif_neg hnotTB] }
        have hρ_fix : ∀ j : Fin n, j.val < m → ρ j = j := fun j hj => by
          have hnotT : j ∉ T := by simp [T, not_le.mpr hj]
          have hnotB : j ∉ B1 := fun h => hnotT (hB1T h)
          have hnotTB : j ∉ T \ B1 := fun h => hnotT (Finset.mem_sdiff.mp h).1
          change (if h1 : j ∈ B1 then _ else if h2 : j ∈ T \ B1 then _ else j) = j
          rw [dif_neg hnotB, dif_neg hnotTB]
        have hρ_md : Finsupp.mapDomain ρ (compFinsupp b) = compFinsupp (sqfExp n m (d - m)) := by
          ext j
          conv_lhs => rw [show j = ρ (ρ.symm j) from (Equiv.apply_symm_apply ρ j).symm]
          rw [Finsupp.mapDomain_apply ρ.injective, compFinsupp_apply, compFinsupp_apply]
          simp only [sqfExp, show m + (d - m) = d by omega]
          by_cases hjC : j ∈ C1
          · have hmemB : ρ.symm j ∈ B1 := by simp only [ρ, Equiv.coe_fn_symm_mk, dif_pos hjC]; exact (e1.symm ⟨j, hjC⟩).2
            rw [(Finset.mem_filter.mp hmemB).2, if_pos (Finset.mem_filter.mp hjC).2]
          · rw [if_neg (by simpa [C1] using hjC)]
            have hnotB : ρ.symm j ∉ B1 := fun hB => by
              have hC : ρ (ρ.symm j) ∈ C1 := by simp only [ρ, Equiv.coe_fn_mk, dif_pos hB]; exact (e1 ⟨_, hB⟩).2
              rw [Equiv.apply_symm_apply] at hC; exact hjC hC
            have hb01 : b (ρ.symm j) = 0 ∨ b (ρ.symm j) = 1 := by
              dsimp only [b, sqfExp]; split_ifs <;> simp
            rcases hb01 with h | h
            · exact h
            · have hmemB : ρ.symm j ∈ B1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              exact absurd hmemB hnotB
        have hren := congr_arg (MvPolynomial.coeff (compFinsupp (sqfExp n m (d - m))))
            (F_coeff_rename_of_zero_tail hlz_tail ρ hρ_fix)
        rw [← hρ_md, MvPolynomial.coeff_rename_mapDomain _ ρ.injective] at hren
        rw [hren, hρ_md]
        unfold F_coeff polyToCoeff
        rw [MvPolynomial.coeff_map, show d - m = ∑ i : Fin n, lamZero n lam i from hsum_lz.symm,
            F_poly_coeff_sqf n (lamZero n lam) m hlz_tail (by omega), hsum_lz]
        simp
      · rw [if_neg hcond]
        push Not at hcond
        obtain ⟨j₀, hj₀_ge, hj₀_big⟩ := hcond
        rw [MvPolynomial.coeff_monomial_mul', if_neg]
        intro hle
        have hj0 := hle j₀
        have hlt_not : ¬ (σ j₀).val < 0 + d := by omega
        simp only [eTail, compFinsupp_apply, Function.comp_apply, hj₀_ge, ↓reduceIte,
          sqfExp, Nat.zero_le, true_and, hlt_not] at hj0
        omega
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    -- Count `S := {σ : Equiv.Perm (Fin n) | ∀ j ≥ n - m, (σ j).val < d}`: `S.card * (d - m)! = (n - m)! * d!`!
    have hS_count : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          ∀ j : Fin n, n - m ≤ j.val → (σ j).val < d)).card * (d - m).factorial =
        (n - m).factorial * d.factorial := card_perm_tail_lt n m d hm_le hd_le
    have hfac_ne : (((n - m).factorial : ℕ) : Coefficient) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hS_coeff : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          ∀ j : Fin n, n - m ≤ j.val → (σ j).val < d)).card : Coefficient) * (((d - m).factorial : ℕ) : Coefficient) =
        (((n - m).factorial : ℕ) : Coefficient) * (d.factorial : Coefficient) := by
      exact_mod_cast hS_count
    rw [hS_coeff, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

/-! ### `evalFirstMZero`, `J_poly`, and `Sym2` -/

def evalFirstMZero {R : Type*} [CommRing R] (m n : ℕ) :
    MvPolynomial (Fin (m + n)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i : Fin (m + n) =>
    if h : m ≤ i.val then MvPolynomial.X ⟨i.val - m, by have := i.isLt; omega⟩ else 0)

def J_poly (n : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin n) (Polynomial ℚ) :=
  evalFirstMZero lam.rowLens.length n
    (F_poly (lam.rowLens.length + n) (fun i => if i.val < lam.rowLens.length then lam.rowLen i.val else 0))

def J_coeff (n : ℕ) (lam : YoungDiagram) : SymmetricPolynomial n :=
  polyToCoeff n (J_poly n lam)

lemma polyToCoeff_evalFirstMZero (m n : ℕ) (f : MvPolynomial (Fin (m + n)) (Polynomial ℚ)) :
    polyToCoeff n (evalFirstMZero m n f) = evalFirstMZero m n (polyToCoeff (m + n) f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c =>
    simp only [polyToCoeff, evalFirstMZero, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
      map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp

lemma evalFirstMZero_coeff_sqf {R : Type*} [CommRing R] (m n d : ℕ) (hd : d ≤ n)
    (f : MvPolynomial (Fin (m + n)) R) :
    (evalFirstMZero m n f).coeff (compFinsupp (sqfExp n 0 d)) =
      f.coeff (compFinsupp (sqfExp (m + n) m d)) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial e c =>
    rw [evalFirstMZero, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial]
    by_cases h0 : ∀ i : Fin (m + n), i.val < m → e i = 0
    · let e' : Fin n →₀ ℕ := compFinsupp (fun j : Fin n => e ⟨m + j.val, by have := j.isLt; omega⟩)
      have hprod : (e.prod fun i k => (if h : m ≤ i.val then (MvPolynomial.X ⟨i.val - m, by have := i.isLt; omega⟩ : MvPolynomial (Fin n) R) else 0) ^ k) =
          MvPolynomial.monomial e' 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hdrop : ∀ i : Fin (m + n), i.val < m →
            (if h : m ≤ i.val then (MvPolynomial.X ⟨i.val - m, by have := i.isLt; omega⟩ : MvPolynomial (Fin n) R) else 0) ^ e i = 1 := fun i hi => by
          rw [h0 i hi, pow_zero]
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin (m + n) => m ≤ i.val)))
              (fun i _ hi => hdrop i (Nat.lt_of_not_le (by simpa using hi)))]
        have hbij : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + n) => m ≤ i.val),
              (if h : m ≤ i.val then (MvPolynomial.X ⟨i.val - m, by have := i.isLt; omega⟩ : MvPolynomial (Fin n) R) else 0) ^ e i =
            ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (e' j) := by
          refine (Finset.prod_bij (fun j _ => ⟨m + j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_).symm
          · intro j _; simp
          · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)
          · intro i hi; have hmi : m ≤ i.val := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val - m, by have := i.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
          · intro j _
            rw [dif_pos (by simp only; omega)]
            congr 1; exact congr_arg MvPolynomial.X (Fin.ext (by simp))
        rw [hbij, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hprod, MvPolynomial.coeff_monomial]
      have hiff : e' = compFinsupp (sqfExp n 0 d) ↔ e = compFinsupp (sqfExp (m + n) m d) := by
        constructor
        · intro he; ext i; simp only [compFinsupp_apply, sqfExp]
          by_cases him : i.val < m
          · rw [h0 i him, if_neg (by omega)]
          · have hge : m ≤ i.val := Nat.le_of_not_lt him
            have hj := congr_fun (congr_arg DFunLike.coe he) ⟨i.val - m, by have := i.isLt; omega⟩
            simp only [e', compFinsupp_apply, sqfExp, Nat.zero_le, true_and] at hj
            have hieq : (⟨m + (i.val - m), by have := i.isLt; omega⟩ : Fin (m + n)) = i := Fin.ext (by simp; omega)
            rw [hieq] at hj; rw [hj]; split_ifs <;> omega
        · intro he; ext j; simp only [e', compFinsupp_apply, sqfExp, Nat.zero_le, true_and]
          have hi := congr_fun (congr_arg DFunLike.coe he) ⟨m + j.val, by have := j.isLt; omega⟩
          simp only [compFinsupp_apply, sqfExp] at hi
          rw [hi]; split_ifs <;> omega
      by_cases h : e = compFinsupp (sqfExp (m + n) m d)
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    · push Not at h0
      obtain ⟨i₀, hi₀, he0⟩ := h0
      have hprod0 : (e.prod fun i k => (if h : m ≤ i.val then (MvPolynomial.X ⟨i.val - m, by have := i.isLt; omega⟩ : MvPolynomial (Fin n) R) else 0) ^ k) = 0 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [dif_neg (not_le.mpr hi₀), zero_pow he0])
      have hne : e ≠ compFinsupp (sqfExp (m + n) m d) := fun heq => by
        have := congr_fun (congr_arg DFunLike.coe heq) i₀
        simp [sqfExp, not_le.mpr hi₀] at this; exact he0 this
      rw [hprod0, MvPolynomial.coeff_zero, mul_zero, if_neg hne]

/-- Iterated `evalLastZero` setting the last `m` variables to 0. -/
def evalLastMZero {R : Type*} [CommRing R] (n m : ℕ) :
    MvPolynomial (Fin (n + m)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i : Fin (n + m) =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 0)

lemma evalLastMZero_F_poly (n m : ℕ) (ζ : Fin (n + m) → ℕ) :
    evalLastMZero n m (F_poly (n + m) ζ) =
      if ∀ i : Fin (n + m), n ≤ i.val → ζ i = 0 then
        F_poly n (fun i : Fin n => ζ ⟨i.val, by have := i.isLt; omega⟩)
      else 0 := by
  induction m with
  | zero =>
    have hcond : ∀ i : Fin (n + 0), n ≤ i.val → ζ i = 0 := fun i hi => by have := i.isLt; omega
    rw [if_pos hcond]
    have h1 : evalLastMZero n 0 = AlgHom.id (Polynomial ℚ) (MvPolynomial (Fin n) (Polynomial ℚ)) := by
      apply MvPolynomial.algHom_ext; intro i; simp [evalLastMZero, i.isLt]
    exact by simpa [h1] using rfl
  | succ m ih =>
    -- Factor `evalLastMZero n (m + 1) = (evalLastMZero n m).comp evalLastZero`!
    have hfac : evalLastMZero n (m + 1) =
        (evalLastMZero n m (R := Polynomial ℚ)).comp (evalLastZero (N := n + m)) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, evalLastMZero, evalLastZero, MvPolynomial.aeval_X]
      by_cases hi : i.val < n + m
      · rw [dif_pos hi, MvPolynomial.aeval_X]
      · rw [dif_neg hi, map_zero, dif_neg (by omega)]
    rw [hfac, AlgHom.comp_apply]
    have hstep_ev := F_poly_eval_last_zero (n + m) ζ
    change evalLastMZero n m (evalLastZero (F_poly (n + m + 1) ζ)) = _
    rw [hstep_ev]
    by_cases hlast : ζ (Fin.last (n + m)) = 0
    · rw [if_pos hlast, ih]
      have hiff : (∀ i : Fin (n + m), n ≤ i.val → ζ i.castSucc = 0) ↔
          (∀ i : Fin (n + (m + 1)), n ≤ i.val → ζ i = 0) := by
        constructor
        · intro h i hi
          by_cases hil : i = Fin.last (n + m)
          · exact hil ▸ hlast
          · have hilt : i.val < n + m := by
              have := i.isLt; exact lt_of_le_of_ne (Nat.le_of_lt_succ this) (fun he => hil (Fin.ext he))
            exact h ⟨i.val, hilt⟩ hi
        · intro h i hi; exact h i.castSucc hi
      by_cases h : ∀ i : Fin (n + (m + 1)), n ≤ i.val → ζ i = 0
      · rw [if_pos (hiff.mpr h), if_pos h]; rfl
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · rw [if_neg hlast, map_zero, if_neg]
      intro hall; exact hlast (hall (Fin.last (n + m)) (by simp [Fin.val_last]))

/-- Knop–Sahi `Sym2`: evaluating the first `m` variables to 0 in `F_poly (m + n) η`
(where `η` vanishes on `≥ m`) gives `J_Sym1 n (sortToShape η)`! -/
theorem evalFirstMZero_F_coeff_eq_J_Sym1 (m n : ℕ) (η : Fin (m + n) → ℕ)
    (hη_zero : ∀ i : Fin (m + n), m ≤ i.val → η i = 0)
    (hcard : (sortToShape (compFinsupp η)).card ≤ n) :
    polyToCoeff n (evalFirstMZero m n (F_poly (m + n) η)) =
      J_Sym1 n (sortToShape (compFinsupp η)) := by
  let lam := sortToShape (compFinsupp η)
  have hlam : lam.card ≤ n := hcard
  have hlam_mn : lam.card ≤ m + n := le_trans hlam (Nat.le_add_left n m)
  let f : SymmetricPolynomial n := polyToCoeff n (evalFirstMZero m n (F_poly (m + n) η))
  -- 1) `f` is symmetric in `Fin n` (since `F_poly (m + n) η` is symmetric in `{m, ..., m + n - 1}`)!
  have hf_sym : MvPolynomial.IsSymmetric f := by
    intro τ
    let σ : Equiv.Perm (Fin (m + n)) :=
      { toFun := fun i => if h : m ≤ i.val then ⟨m + (τ ⟨i.val - m, by have := i.isLt; omega⟩).val,
            by have := (τ ⟨i.val - m, by have := i.isLt; omega⟩).isLt; omega⟩ else i
        invFun := fun i => if h : m ≤ i.val then ⟨m + (τ.symm ⟨i.val - m, by have := i.isLt; omega⟩).val,
            by have := (τ.symm ⟨i.val - m, by have := i.isLt; omega⟩).isLt; omega⟩ else i
        left_inv := fun i => by
          by_cases h : m ≤ i.val
          · simp only [dif_pos h, Nat.le_add_right, ↓reduceDIte]
            have h2 : τ.symm ⟨m + (τ ⟨i.val - m, by have := i.isLt; omega⟩).val - m,
                by have := (τ ⟨i.val - m, by have := i.isLt; omega⟩).isLt; omega⟩ =
                ⟨i.val - m, by have := i.isLt; omega⟩ := by
              convert τ.symm_apply_apply ⟨i.val - m, by have := i.isLt; omega⟩
              exact Nat.add_sub_cancel_left m _
            apply Fin.ext; dsimp only; rw [h2]; simp; omega
          · simp [dif_neg h]
        right_inv := fun i => by
          by_cases h : m ≤ i.val
          · simp only [dif_pos h, Nat.le_add_right, ↓reduceDIte]
            have h2 : τ ⟨m + (τ.symm ⟨i.val - m, by have := i.isLt; omega⟩).val - m,
                by have := (τ.symm ⟨i.val - m, by have := i.isLt; omega⟩).isLt; omega⟩ =
                ⟨i.val - m, by have := i.isLt; omega⟩ := by
              convert τ.apply_symm_apply ⟨i.val - m, by have := i.isLt; omega⟩
              exact Nat.add_sub_cancel_left m _
            apply Fin.ext; dsimp only; rw [h2]; simp; omega
          · simp [dif_neg h] }
    have hσ_fix : ∀ i : Fin (m + n), i.val < m → σ i = i := fun i hi => by
      simp [σ, not_le.mpr hi]
    have hcomm : MvPolynomial.rename τ (evalFirstMZero m n (F_poly (m + n) η)) =
        evalFirstMZero m n (MvPolynomial.rename σ (F_poly (m + n) η)) := by
      have hcomp : (MvPolynomial.rename (R := Polynomial ℚ) τ).comp (evalFirstMZero m n) =
          (evalFirstMZero m n).comp (MvPolynomial.rename σ) := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, evalFirstMZero, MvPolynomial.aeval_X, MvPolynomial.rename_X]
        by_cases h : m ≤ i.val
        · simp only [dif_pos h, MvPolynomial.rename_X, σ, Equiv.coe_fn_mk, Nat.le_add_right, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp)
        · simp [dif_neg h, σ]
      exact AlgHom.congr_fun hcomp (F_poly (m + n) η)
    have hmap_ren : ∀ p : MvPolynomial (Fin n) (Polynomial ℚ),
        MvPolynomial.rename τ (polyToCoeff n p) = polyToCoeff n (MvPolynomial.rename τ p) := fun p => by
      induction p using MvPolynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial e c => simp [polyToCoeff, MvPolynomial.rename_monomial, MvPolynomial.map_monomial]
    dsimp only [f]
    rw [hmap_ren, hcomm, F_poly_rename_of_zero_tail hη_zero σ hσ_fix]
  -- 2) `InOrbitSpan n lam f` via `inOrbitSpan_rename` + `evalLastMZero_F_poly`!
  have hf_span : InOrbitSpan n lam f := by
    let shiftEquiv : Fin (m + n) ≃ Fin (n + m) :=
      { toFun := fun i => if h : m ≤ i.val then ⟨i.val - m, by have := i.isLt; omega⟩ else ⟨n + i.val, by omega⟩
        invFun := fun i => if h : i.val < n then ⟨m + i.val, by omega⟩ else ⟨i.val - n, by have := i.isLt; omega⟩
        left_inv := fun i => by
          by_cases h : m ≤ i.val
          · simp only [dif_pos h, show i.val - m < n by have := i.isLt; omega, ↓reduceDIte]; exact Fin.ext (by simp; omega)
          · simp only [dif_neg h, show ¬ n + i.val < n by omega, ↓reduceDIte]; exact Fin.ext (by simp)
        right_inv := fun i => by
          by_cases h : i.val < n
          · simp only [dif_pos h, Nat.le_add_right, ↓reduceDIte]; exact Fin.ext (by simp)
          · simp only [dif_neg h, show ¬ m ≤ i.val - n by have := i.isLt; omega, ↓reduceDIte]; exact Fin.ext (by simp; omega) }
    have hfac : evalFirstMZero (R := Coefficient) m n =
        (evalLastMZero n m).comp (MvPolynomial.rename shiftEquiv) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, evalFirstMZero, evalLastMZero, MvPolynomial.aeval_X, MvPolynomial.rename_X,
        shiftEquiv, Equiv.coe_fn_mk]
      by_cases h : m ≤ i.val
      · simp [dif_pos h, show i.val - m < n by have := i.isLt; omega]
      · simp [dif_neg h, show ¬ n + i.val < n by omega]
    let hcast_eq : Fin (m + n) ≃ Fin (n + m) := finCongr (Nat.add_comm m n)
    let ρ : Equiv.Perm (Fin (n + m)) := hcast_eq.symm.trans shiftEquiv
    have hη_orb : (η ∘ hcast_eq.symm) ∈ orbit (n + m) lam := by
      rw [mem_orbit_iff (Nat.add_comm m n ▸ hlam_mn), ks_sortToShape_eq_iff (Nat.add_comm m n ▸ hlam_mn)]
      obtain ⟨σ, hσ⟩ := (ks_sortToShape_eq_iff hlam_mn).mp rfl
      refine ⟨hcast_eq.symm.trans (σ.trans hcast_eq), fun i => ?_⟩
      simpa [hcast_eq] using hσ (hcast_eq.symm i)
    -- Wait: simpler! Work directly in `Fin (n + m)` using `hcast_eq` to transport `F_coeff (m + n) η`!
    have hF_trans : MvPolynomial.rename shiftEquiv (F_coeff (m + n) η) =
        MvPolynomial.rename ρ (F_coeff (n + m) (η ∘ hcast_eq.symm)) := by
      have hmn : m + n = n + m := Nat.add_comm m n
      have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (a : Fin k₁ → ℕ),
          MvPolynomial.rename (finCongr hk) (F_coeff k₁ a) = F_coeff k₂ (a ∘ (finCongr hk).symm) := by
        rintro k _ rfl a; simp
      have h1 := congr_arg (MvPolynomial.rename ρ) (hgen (m + n) (n + m) hmn η)
      rw [MvPolynomial.rename_rename] at h1
      have hcomp : (ρ : Fin (n + m) → Fin (n + m)) ∘ hcast_eq = shiftEquiv := by
        funext i; simp [ρ, hcast_eq]
      rw [hcomp] at h1; exact h1
    have hren_span : InOrbitSpan (n + m) lam (MvPolynomial.rename ρ (F_coeff (n + m) (η ∘ hcast_eq.symm))) :=
      inOrbitSpan_rename (inOrbitSpan_F_coeff hη_orb) ρ
    obtain ⟨c, hc⟩ := hren_span
    have hf_eq : f = evalLastMZero n m (∑ ζ ∈ orbit (n + m) lam, MvPolynomial.C (c ζ) * F_coeff (n + m) ζ) := by
      dsimp only [f]; rw [polyToCoeff_evalFirstMZero, hfac, AlgHom.comp_apply]
      change evalLastMZero n m (MvPolynomial.rename shiftEquiv (F_coeff (m + n) η)) = _
      rw [hF_trans, hc]
    rw [hf_eq, map_sum]
    refine inOrbitSpan_sum _ _ fun ζ hζ => ?_
    rw [map_mul, evalLastMZero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    refine inOrbitSpan_C_mul (c ζ) ?_
    -- Commute `evalLastMZero` with `polyToCoeff` and apply `evalLastMZero_F_poly`!
    have hcomm_lm : ∀ p : MvPolynomial (Fin (n + m)) (Polynomial ℚ),
        evalLastMZero n m (polyToCoeff (n + m) p) = polyToCoeff n (evalLastMZero n m p) := fun p => by
      induction p using MvPolynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial e r =>
        simp only [polyToCoeff, evalLastMZero, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
          map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    change InOrbitSpan n lam (evalLastMZero n m (polyToCoeff (n + m) (F_poly (n + m) ζ)))
    rw [hcomm_lm, evalLastMZero_F_poly]
    split_ifs with htail
    · have hζ'_orb : (fun i : Fin n => ζ ⟨i.val, by have := i.isLt; omega⟩) ∈ orbit n lam := by
        rw [mem_orbit_iff hlam]
        have hζ_sh : sortToShape (compFinsupp ζ) = lam := (mem_orbit_iff (Nat.add_comm m n ▸ hlam_mn)).mp hζ
        obtain ⟨σ1, hσ1⟩ := perm_of_sortToShape (compFinsupp (fun i : Fin n => ζ ⟨i.val, by have := i.isLt; omega⟩))
        obtain ⟨σ2, hσ2⟩ := perm_of_sortToShape (compFinsupp ζ)
        have hsum_eq : (sortToShape (compFinsupp (fun i : Fin n => ζ ⟨i.val, by have := i.isLt; omega⟩))).card = lam.card := by
          rw [sortToShape_card, Finsupp.sum_fintype _ _ (fun _ => rfl), ← hζ_sh, sortToShape_card,
              Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp only [compFinsupp_apply]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin (n + m) => i.val < n)))
                (fun i _ hi => htail i (Nat.le_of_not_lt (by simpa using hi)))]
          refine (Finset.sum_bij (fun i _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_).symm
          · intro i _; simp [i.isLt]
          · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
        -- Compare positive row lengths via `antitone_eq_of_perm` in `Fin (n + m)` by zero-padding!
        let f1 : Fin (n + m) → ℕ := fun i => if h : i.val < n then (sortToShape (compFinsupp (fun j : Fin n => ζ ⟨j.val, by have := j.isLt; omega⟩))).rowLen i.val else 0
        let f2 : Fin (n + m) → ℕ := fun i => lam.rowLen i.val
        have hf1 : Antitone f1 := fun a b hab => by
          dsimp only [f1]; split_ifs with hb ha ha
          · exact (sortToShape _).rowLen_anti _ _ hab
          · exfalso; have : a.val ≤ b.val := hab; omega
          · exact Nat.zero_le _
          · exact le_rfl
        have hf2 : Antitone f2 := fun a b hab => lam.rowLen_anti _ _ hab
        let e1 : Equiv.Perm (Fin (n + m)) :=
          { toFun := fun i => if h : i.val < n then ⟨(σ1 ⟨i.val, h⟩).val, by have := (σ1 ⟨i.val, h⟩).isLt; omega⟩ else i
            invFun := fun i => if h : i.val < n then ⟨(σ1.symm ⟨i.val, h⟩).val, by have := (σ1.symm ⟨i.val, h⟩).isLt; omega⟩ else i
            left_inv := fun i => by
              dsimp only
              by_cases h : i.val < n
              · rw [dif_pos h, dif_pos (σ1 ⟨i.val, h⟩).isLt]
                exact Fin.ext (by simpa using congr_arg Fin.val (σ1.symm_apply_apply ⟨i.val, h⟩))
              · rw [dif_neg h, dif_neg h]
            right_inv := fun i => by
              dsimp only
              by_cases h : i.val < n
              · rw [dif_pos h, dif_pos (σ1.symm ⟨i.val, h⟩).isLt]
                exact Fin.ext (by simpa using congr_arg Fin.val (σ1.apply_symm_apply ⟨i.val, h⟩))
              · rw [dif_neg h, dif_neg h] }
        have hperm : ∀ i : Fin (n + m), f1 i = f2 (σ2.symm (e1 i)) := fun i => by
          have h2 := hσ2 (σ2.symm (e1 i))
          rw [Equiv.apply_symm_apply, hζ_sh] at h2
          simp only [f2, ← h2, compFinsupp_apply]
          by_cases h : i.val < n
          · simp only [f1, dif_pos h, e1, Equiv.coe_fn_mk]
            exact (hσ1 ⟨i.val, h⟩).symm
          · simp only [f1, dif_neg h, e1, Equiv.coe_fn_mk]
            exact (htail i (Nat.le_of_not_lt h)).symm
        have heq_f := antitone_eq_of_perm hf1 hf2 (e1.trans σ2.symm) hperm
        apply ks_ext_rowLen_fin (hsum_eq ▸ hlam) hlam
        intro i
        have := congr_fun heq_f ⟨i.val, by have := i.isLt; omega⟩
        simpa [f1, f2, i.isLt] using this
      exact inOrbitSpan_F_coeff hζ'_orb
    · rw [map_zero]; exact inOrbitSpan_zero n lam
  -- 3) Compare `[x_0 ... x_{d-1}]` on both sides (`d!`) and conclude by `inOrbitSpan_symm_unique`!
  have hsum_η : ∑ i : Fin (m + n), η i = lam.card := by
    have := sortToShape_card (compFinsupp η)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this; exact this.symm
  have hf_sqf : f.coeff (compFinsupp (sqfExp n 0 lam.card)) = (lam.card.factorial : Coefficient) := by
    dsimp only [f, polyToCoeff]
    rw [MvPolynomial.coeff_map, evalFirstMZero_coeff_sqf m n lam.card hlam, ← hsum_η,
        F_poly_coeff_sqf (m + n) η m hη_zero (by omega), hsum_η]
    simp [Polynomial.C_eq_natCast]
  have hJ_sqf : (J_Sym1 n lam).coeff (compFinsupp (sqfExp n 0 lam.card)) = (lam.card.factorial : Coefficient) :=
    J_Sym1_coeff_sqf hlam
  have hne_fac : (J_Sym1 n lam).coeff (compFinsupp (sqfExp n 0 lam.card)) ≠ 0 := by
    rw [hJ_sqf]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have huniq := inOrbitSpan_symm_unique hlam hf_span (J_Sym1_inOrbitSpan hlam) hf_sym (J_Sym1_isSymmetric n lam) hne_fac
  rw [hf_sqf, hJ_sqf, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_mul] at huniq
  exact huniq

lemma J_coeff_eq_J_Sym1 {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    J_coeff n lam = J_Sym1 n lam := by
  let m := lam.rowLens.length
  let η : Fin (m + n) → ℕ := fun i => if i.val < m then lam.rowLen i.val else 0
  have hη_zero : ∀ i : Fin (m + n), m ≤ i.val → η i = 0 := fun i hi => by
    simp [η, not_lt.mpr hi]
  have hη_sh : sortToShape (compFinsupp η) = lam := by
    rw [ks_sortToShape_eq_iff (le_trans hlam (Nat.le_add_left n m))]
    refine ⟨1, fun i => ?_⟩
    simp only [compFinsupp_apply, η, Equiv.Perm.coe_one, id_eq]
    by_cases hi : i.val < m
    · rw [if_pos hi]
    · rw [if_neg hi]; exact (rowLen_eq_zero_of_ge (Nat.le_of_not_lt hi)).symm
  have h := evalFirstMZero_F_coeff_eq_J_Sym1 m n η hη_zero (hη_sh ▸ hlam)
  rw [hη_sh] at h
  exact h

/-- `Sym2` in `ℚ[α][x_0, ..., x_{n-1}]` (for the 4-line pivot congruence in Section 5!). -/
lemma evalFirstMZero_F_poly_eq_J_poly (m n : ℕ) (η : Fin (m + n) → ℕ)
    (hη_zero : ∀ i : Fin (m + n), m ≤ i.val → η i = 0)
    (hcard : (sortToShape (compFinsupp η)).card ≤ n) :
    evalFirstMZero m n (F_poly (m + n) η) = J_poly n (sortToShape (compFinsupp η)) := by
  apply polyToCoeff_injective n
  rw [evalFirstMZero_F_coeff_eq_J_Sym1 m n η hη_zero hcard, ← J_coeff_eq_J_Sym1 hcard]; rfl


end Section3

/-!
## Section 4: Orthogonality, `IsJackTable`, Dual Cauchy Involution, and Exact Norm `jackNorm`
-/

section Section4

/-! ### 4.1 Nonvanishing of `hook`, `hookProduct`, `jackNorm` -/

lemma hook_ne_zero (shape : YoungDiagram) (b : ℕ × ℕ) (upper : Bool) :
    hook shape b upper ≠ 0 := by
  unfold hook
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpoly : (RatFunc.X : Coefficient) * (arm shape b : Coefficient) + (leg shape b : Coefficient) + 1 =
        algebraMap (Polynomial ℚ) Coefficient
          (Polynomial.X * Polynomial.C (arm shape b : ℚ) + Polynomial.C ((leg shape b + 1 : ℕ) : ℚ)) := by
      rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
      simp only [map_add, map_mul, map_one, RatFunc.algebraMap_X, map_natCast, Nat.cast_add, Nat.cast_one]
      ring
    rw [hpoly]
    intro h0
    have hp := IsFractionRing.injective (Polynomial ℚ) Coefficient (h0.trans (map_zero _).symm)
    have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 0) hp
    simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
      zero_add, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hc
  · simp only [↓reduceIte]
    have hpoly : (RatFunc.X : Coefficient) * ((arm shape b : Coefficient) + 1) + (leg shape b : Coefficient) =
        algebraMap (Polynomial ℚ) Coefficient
          (Polynomial.X * Polynomial.C ((arm shape b + 1 : ℕ) : ℚ) + Polynomial.C (leg shape b : ℚ)) := by
      rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
      simp only [map_add, map_mul, map_one, RatFunc.algebraMap_X, map_natCast, Nat.cast_add, Nat.cast_one]
    rw [hpoly]
    intro h0
    have hp := IsFractionRing.injective (Polynomial ℚ) Coefficient (h0.trans (map_zero _).symm)
    have hc := congr_arg (fun p : Polynomial ℚ => p.coeff 1) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero,
      Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] at hc
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hc

lemma hookProduct_ne_zero (shape : YoungDiagram) (h : HookChoice shape) :
    hookProduct shape h ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => hook_ne_zero shape b.val (h b)

lemma jackNorm_ne_zero (shape : YoungDiagram) : jackNorm shape ≠ 0 :=
  mul_ne_zero (hookProduct_ne_zero shape _) (hookProduct_ne_zero shape _)

/-! ### 4.2 Field Involution `tau : Coefficient →+* Coefficient` (`α ↦ α⁻¹`) & Transpose Hook Identity -/

lemma aeval_ratFunc_X_inv_ne_zero (p : Polynomial ℚ) (hp : p ≠ 0) :
    Polynomial.aeval (RatFunc.X⁻¹ : Coefficient) p ≠ 0 := by
  let d := p.natDegree
  let q : Polynomial ℚ := ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)
  have hmul : (RatFunc.X : Coefficient) ^ d * Polynomial.aeval (RatFunc.X⁻¹ : Coefficient) p =
      algebraMap (Polynomial ℚ) Coefficient q := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_X]
    have hpow : (RatFunc.X : Coefficient) ^ d * (RatFunc.X⁻¹ : Coefficient) ^ i = (RatFunc.X : Coefficient) ^ (d - i) := by
      conv_lhs => rw [← Nat.sub_add_cancel hid]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ratFunc_X_ne_zero, one_pow, mul_one]
    have hC : (algebraMap ℚ Coefficient) (p.coeff i) = (algebraMap (Polynomial ℚ) Coefficient) (Polynomial.C (p.coeff i)) := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [← hC]; linear_combination (algebraMap ℚ Coefficient (p.coeff i)) * hpow
  have hq0 : q.coeff 0 = p.leadingCoeff := by
    dsimp only [q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero]; rfl
    · intro i hi hne
      have hid : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hq_ne : q ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hq0
    exact Polynomial.leadingCoeff_ne_zero.mpr hp hq0.symm
  intro hzero
  rw [hzero, mul_zero] at hmul
  exact hq_ne (IsFractionRing.injective (Polynomial ℚ) Coefficient (hmul.symm.trans (map_zero _).symm))

def tau : Coefficient →+* Coefficient :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℚ))
    (g := ((Polynomial.aeval (RatFunc.X⁻¹ : Coefficient) : Polynomial ℚ →ₐ[ℚ] Coefficient) : Polynomial ℚ →+* Coefficient))
    (fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (aeval_ratFunc_X_inv_ne_zero p (mem_nonZeroDivisors_iff_ne_zero.mp hp)))

lemma tau_algebraMap_poly (p : Polynomial ℚ) :
    tau (algebraMap (Polynomial ℚ) Coefficient p) = Polynomial.aeval (RatFunc.X⁻¹ : Coefficient) p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial ℚ)) _ p

lemma tau_X : tau (RatFunc.X : Coefficient) = (RatFunc.X : Coefficient)⁻¹ := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [tau_algebraMap_poly, Polynomial.aeval_X]

lemma tau_algebraMap_rat (q : ℚ) : tau (algebraMap ℚ Coefficient q) = algebraMap ℚ Coefficient q := by
  conv_lhs => rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) Coefficient]
  rw [tau_algebraMap_poly, Polynomial.algebraMap_eq, Polynomial.aeval_C]

lemma tau_invol : ∀ x : Coefficient, tau (tau x) = x := by
  have hcomp : tau.comp tau = RingHom.id Coefficient := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    apply Polynomial.ringHom_ext'
    · ext q
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) Coefficient,
          tau_algebraMap_rat, tau_algebraMap_rat]
    · simp only [RingHom.comp_apply, RingHom.id_apply, RatFunc.algebraMap_X, tau_X, map_inv₀, inv_inv]
  intro x; exact RingHom.congr_fun hcomp x

lemma tau_hookProduct_transpose (lam : YoungDiagram) :
    (RatFunc.X : Coefficient) ^ lam.card * tau (hookProduct lam.transpose (fun _ => false)) =
      hookProduct lam (fun _ => true) := by
  unfold hookProduct
  rw [Finset.prod_coe_sort lam.transpose.cells (fun b => hook lam.transpose b false),
      Finset.prod_coe_sort lam.cells (fun b => hook lam b true), map_prod]
  have hpow : (RatFunc.X : Coefficient) ^ lam.card = ∏ _b ∈ lam.cells, (RatFunc.X : Coefficient) := by
    simp [YoungDiagram.card]
  rw [hpow]
  have hbij : ∏ b ∈ lam.transpose.cells, tau (hook lam.transpose b false) =
      ∏ b ∈ lam.cells, tau (hook lam.transpose (b.2, b.1) false) := by
    refine (Finset.prod_bij (fun b _ => (b.2, b.1)) ?_ ?_ ?_ ?_).symm
    · intro b hb; exact YoungDiagram.mem_transpose.mpr hb
    · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro b hb; exact ⟨(b.2, b.1), YoungDiagram.mem_transpose.mp hb, rfl⟩
    · intro _ _; rfl
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold hook
  simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, tau_X, map_natCast, map_one]
  have harm : arm lam.transpose (b.2, b.1) = leg lam b := by
    unfold arm leg; dsimp only; rw [YoungDiagram.rowLen_transpose]
  have hleg : leg lam.transpose (b.2, b.1) = arm lam b := by
    unfold arm leg; dsimp only; rw [YoungDiagram.colLen_transpose]
  rw [harm, hleg]
  rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ ratFunc_X_ne_zero, one_mul, mul_one]
  ring

/-! ### 4.3 Transpose Reverses Dominance (`DominatedBy_transpose`) -/

lemma sum_colLen_eq_sum_min (μ : YoungDiagram) (k m : ℕ) (hm : μ.rowLens.length ≤ m) :
    ∑ j ∈ Finset.range k, μ.colLen j = ∑ i ∈ Finset.range m, min (μ.rowLen i) k := by
  let S := μ.cells.filter (fun p : ℕ × ℕ => p.2 < k)
  have h1 : S.card = ∑ j ∈ Finset.range k, μ.colLen j := by
    have hbi : S = (Finset.range k).biUnion (fun j => μ.col j) := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
        YoungDiagram.mem_col_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨j, h2, h1, rfl⟩, fun ⟨_, hj, h1, heq⟩ => ⟨h1, heq ▸ hj⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) μ.col := by
      intro a _ b _ hab; change Disjoint (μ.col a) (μ.col b)
      rw [Finset.disjoint_left]; intro p ha hb
      rw [YoungDiagram.mem_col_iff] at ha hb; exact hab (ha.2.symm.trans hb.2)
    rw [hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun j _ => (YoungDiagram.colLen_eq_card μ).symm
  have h2 : S.card = ∑ i ∈ Finset.range m, min (μ.rowLen i) k := by
    have hbi : S = (Finset.range m).biUnion (fun i => (Finset.range (min (μ.rowLen i) k)).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, lt_min_iff]
      constructor
      · rintro ⟨hij, hjk⟩
        have him : i < m := by
          have hlt : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hij)
          rw [← YoungDiagram.length_rowLens] at hlt; exact lt_of_lt_of_le hlt hm
        exact ⟨i, him, j, ⟨YoungDiagram.mem_iff_lt_rowLen.mp hij, hjk⟩, rfl⟩
      · rintro ⟨i', _, j', ⟨hj1, hj2⟩, heq⟩
        cases heq; exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj1, hj2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ)
        (fun i => (Finset.range (min (μ.rowLen i) k)).image (fun j => (i, j))) := by
      intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb
      exact hab (Prod.mk.inj h).1.symm
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  rw [← h1, h2]

lemma sum_colLen_add_sum_rowLen_le (μ : YoungDiagram) (k r : ℕ) :
    (∑ j ∈ Finset.range k, μ.colLen j) + (∑ i ∈ Finset.range r, μ.rowLen i) ≤ r * k + μ.card := by
  let m := max r μ.rowLens.length
  have hrm : r ≤ m := le_max_left _ _
  have hmm : μ.rowLens.length ≤ m := le_max_right _ _
  rw [sum_colLen_eq_sum_min μ k m hmm, card_eq_sum_rowLen_range hmm]
  have hsplit1 : ∑ i ∈ Finset.range m, min (μ.rowLen i) k =
      (∑ i ∈ Finset.range r, min (μ.rowLen i) k) + ∑ i ∈ Finset.Ico r m, min (μ.rowLen i) k := by
    rw [← Finset.sum_range_add_sum_Ico _ hrm]
  have hsplit2 : ∑ i ∈ Finset.range m, μ.rowLen i =
      (∑ i ∈ Finset.range r, μ.rowLen i) + ∑ i ∈ Finset.Ico r m, μ.rowLen i := by
    rw [← Finset.sum_range_add_sum_Ico _ hrm]
  rw [hsplit1, hsplit2]
  have hle1 : ∑ i ∈ Finset.range r, min (μ.rowLen i) k ≤ r * k := by
    calc ∑ i ∈ Finset.range r, min (μ.rowLen i) k
        ≤ ∑ _i ∈ Finset.range r, k := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = r * k := by simp
  have hle2 : ∑ i ∈ Finset.Ico r m, min (μ.rowLen i) k ≤ ∑ i ∈ Finset.Ico r m, μ.rowLen i :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  omega

lemma sum_colLen_add_sum_rowLen_eq (μ : YoungDiagram) (k : ℕ) :
    (∑ j ∈ Finset.range k, μ.colLen j) + (∑ i ∈ Finset.range (μ.colLen k), μ.rowLen i) =
      μ.colLen k * k + μ.card := by
  let r := μ.colLen k
  let m := max r μ.rowLens.length
  have hrm : r ≤ m := le_max_left _ _
  have hmm : μ.rowLens.length ≤ m := le_max_right _ _
  rw [sum_colLen_eq_sum_min μ k m hmm, card_eq_sum_rowLen_range hmm,
      ← Finset.sum_range_add_sum_Ico _ hrm, ← Finset.sum_range_add_sum_Ico (fun i => μ.rowLen i) hrm]
  have heq1 : ∑ i ∈ Finset.range r, min (μ.rowLen i) k = r * k := by
    have h : ∀ i ∈ Finset.range r, min (μ.rowLen i) k = k := fun i hi => by
      have hir : i < μ.colLen k := Finset.mem_range.mp hi
      have hmem : (i, k) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hir
      exact min_eq_right (le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp hmem))
    rw [Finset.sum_congr rfl h]; simp
  have heq2 : ∑ i ∈ Finset.Ico r m, min (μ.rowLen i) k = ∑ i ∈ Finset.Ico r m, μ.rowLen i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hge : μ.colLen k ≤ i := (Finset.mem_Ico.mp hi).1
    have hnot : (i, k) ∉ μ := fun hm => not_lt.mpr hge (YoungDiagram.mem_iff_lt_colLen.mp hm)
    have hle : μ.rowLen i ≤ k := Nat.le_of_not_lt fun hlt => hnot (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    exact min_eq_left hle
  rw [heq1, heq2]; dsimp only [r]; omega

lemma DominatedBy_transpose {κ lam : YoungDiagram} (hcard : κ.card = lam.card)
    (hdom : DominatedBy κ lam) : DominatedBy lam.transpose κ.transpose := by
  intro k
  simp only [YoungDiagram.rowLen_transpose]
  let r := κ.colLen k
  have h1 := sum_colLen_add_sum_rowLen_le lam k r
  have h2 := sum_colLen_add_sum_rowLen_eq κ k
  have h3 := hdom r
  dsimp only [r] at h1 h3; omega

/-! ### 4.4 Dual Cauchy Kernel ODE (`dualProdQ` = `dualExpKernelQ` mod `t^{d+1}`) -/

abbrev RxyQ (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℚ

def dualProdQ (n : ℕ) : Polynomial (RxyQ n) :=
  ∏ i : Fin n, ∏ j : Fin n,
    (1 + Polynomial.C (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) * Polynomial.X)

def dualExpFactorQ (n d k : ℕ) : Polynomial (RxyQ n) :=
  ∑ m ∈ Finset.range (d + 1),
    Polynomial.C
      (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) ℚ k) *
         MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) ℚ k)) ^ m) *
      Polynomial.X ^ (k * m)

def dualExpKernelQ (n d : ℕ) : Polynomial (RxyQ n) :=
  ∏ k ∈ (Finset.range (d + 1)).erase 0, dualExpFactorQ n d k

def dualLogDerivQ (n d : ℕ) : Polynomial (RxyQ n) :=
  ∑ k ∈ (Finset.range (d + 1)).erase 0,
    Polynomial.C
      (MvPolynomial.C ((-1 : ℚ) ^ (k - 1)) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) ℚ k) *
         MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) ℚ k))) *
      Polynomial.X ^ k

lemma polynomial_derivative_prod {R ι : Type*} [CommRing R] (S : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative (∏ i ∈ S, f i) =
      ∑ i ∈ S, Polynomial.derivative (f i) * ∏ j ∈ S.erase i, f j := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

lemma ModEq_mul_deriv_prod {R ι : Type*} [CommRing R] {d : ℕ} (S : Finset ι)
    (f g : ι → Polynomial R) (h : ∀ i ∈ S, ModEq d (Polynomial.X * Polynomial.derivative (f i)) (f i * g i)) :
    ModEq d (Polynomial.X * Polynomial.derivative (∏ i ∈ S, f i)) ((∏ i ∈ S, f i) * ∑ i ∈ S, g i) := by
  rw [polynomial_derivative_prod, Finset.mul_sum, Finset.mul_sum]
  refine ModEq.sum S fun i hi => ?_
  rw [← mul_assoc]
  have h1 := ModEq.mul (h i hi) (ModEq.refl (∏ j ∈ S.erase i, f j))
  have h2 : f i * g i * ∏ j ∈ S.erase i, f j = (∏ j ∈ S, f j) * g i := by
    rw [← Finset.mul_prod_erase S f hi]; ring
  rwa [h2] at h1

lemma dualProdQ_ode (n d : ℕ) :
    ModEq d (Polynomial.X * Polynomial.derivative (dualProdQ n)) (dualProdQ n * dualLogDerivQ n d) := by
  -- Express `dualProdQ n` as product over `Fin n × Fin n`
  have hprod : dualProdQ n = ∏ p : Fin n × Fin n,
      (1 + Polynomial.C (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) * Polynomial.X) := by
    unfold dualProdQ; rw [← Fintype.prod_prod_type']
  rw [hprod]
  let g : Fin n × Fin n → Polynomial (RxyQ n) := fun p =>
    ∑ k ∈ (Finset.range (d + 1)).erase 0,
      Polynomial.C (MvPolynomial.C ((-1 : ℚ) ^ (k - 1)) *
        (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) ^ k) * Polynomial.X ^ k
  have hfactor : ∀ p : Fin n × Fin n,
      ModEq d (Polynomial.X * Polynomial.derivative
          (1 + Polynomial.C (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) * Polynomial.X))
        ((1 + Polynomial.C (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) * Polynomial.X) * g p) := by
    intro p
    let c : RxyQ n := MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)
    have hderiv : Polynomial.X * Polynomial.derivative (1 + Polynomial.C c * Polynomial.X) =
        Polynomial.C c * Polynomial.X := by
      rw [map_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_C_mul_X]; ring
    rw [hderiv]
    -- Compute `(1 + C c * X) * g p` explicitly: telescoping sum!
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Polynomial.coeff_C_mul_X, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, Polynomial.coeff_add, Polynomial.coeff_one_zero]
      have hg0 : (g p).coeff 0 = 0 := by
        dsimp only [g]; rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkpos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [hg0, mul_zero]; simp
    · have hgk : ∀ k : ℕ, 1 ≤ k → k ≤ d → (g p).coeff k = MvPolynomial.C ((-1 : ℚ) ^ (k - 1)) * c ^ k := by
        intro k hk1 hkd
        dsimp only [g]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        · intro j _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩) hnot
      have hg0 : (g p).coeff 0 = 0 := by
        dsimp only [g]; rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkpos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rcases r with _ | r'
      · exact absurd rfl hr0
      · rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul]
        by_cases hr'0 : r' = 0
        · subst hr'0
          rw [hgk 1 le_rfl (by omega), hg0, mul_zero, add_zero, pow_zero, pow_one, map_one, one_mul]
          simp [Polynomial.coeff_X]
        · rw [hgk (r' + 1) (by omega) hr, hgk r' (by omega) (by omega)]
          have hLHS : c * (Polynomial.X : Polynomial (RxyQ n)).coeff (r' + 1) = 0 := by
            rw [Polynomial.coeff_X, if_neg (by omega), mul_zero]
          rw [hLHS]
          have hsign : (-1 : ℚ) ^ r' + (-1 : ℚ) ^ (r' - 1) = 0 := by
            conv_lhs => arg 1; rw [show r' = (r' - 1) + 1 by omega, pow_succ]
            ring
          have hRHS : MvPolynomial.C ((-1 : ℚ) ^ r') * c ^ (r' + 1) + c * (MvPolynomial.C ((-1 : ℚ) ^ (r' - 1)) * c ^ r') =
              MvPolynomial.C ((-1 : ℚ) ^ r' + (-1 : ℚ) ^ (r' - 1)) * c ^ (r' + 1) := by
            rw [map_add, pow_succ']; ring
          rw [show r' + 1 - 1 = r' by omega]; exact (hRHS.trans (by rw [hsign, map_zero, zero_mul])).symm
  have hode := ModEq_mul_deriv_prod Finset.univ _ g (fun p _ => hfactor p)
  have hsum_g : ∑ p : Fin n × Fin n, g p = dualLogDerivQ n d := by
    dsimp only [g, dualLogDerivQ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
    congr 2; congr 1
    rw [Fintype.sum_prod_type]
    have hmul : ∀ i j : Fin n,
        (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) : RxyQ n) ^ k =
          MvPolynomial.X (Sum.inl i) ^ k * MvPolynomial.X (Sum.inr j) ^ k := fun i j => mul_pow _ _ k
    simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1 <;> simp [MvPolynomial.psum, map_sum, map_pow]
  rwa [hsum_g] at hode

lemma dualExpKernelQ_ode (n d : ℕ) :
    ModEq d (Polynomial.X * Polynomial.derivative (dualExpKernelQ n d))
      (dualExpKernelQ n d * dualLogDerivQ n d) := by
  unfold dualExpKernelQ dualLogDerivQ
  refine ModEq_mul_deriv_prod _ _ _ fun k hk => ?_
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
  let pk : RxyQ n := MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) ℚ k) *
      MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) ℚ k)
  let c : RxyQ n := MvPolynomial.C ((-1 : ℚ) ^ (k - 1)) * pk
  intro r hr
  -- Compute LHS = `(X * derivative (dualExpFactorQ n d k)).coeff r`
  have hLHS : (Polynomial.X * Polynomial.derivative (dualExpFactorQ n d k)).coeff r =
      ∑ m ∈ Finset.range (d + 1),
        if k * m = r then
          ((k * m : ℕ) : RxyQ n) * (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * pk ^ m)
        else 0 := by
    unfold dualExpFactorQ
    rw [map_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    generalize (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * pk ^ m) = am
    have h1 : Polynomial.X * (Polynomial.C (am * ((k * m : ℕ) : RxyQ n)) * Polynomial.X ^ (k * m - 1)) =
        Polynomial.C (((k * m : ℕ) : RxyQ n) * am) * (Polynomial.X * Polynomial.X ^ (k * m - 1)) := by
      rw [mul_comm am]; ring
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hkm_pos : 1 ≤ k * m := Nat.mul_pos hk_pos (Nat.pos_of_ne_zero hm0)
      have hpow : Polynomial.X * (Polynomial.X : Polynomial (RxyQ n)) ^ (k * m - 1) = Polynomial.X ^ (k * m) := by
        rw [← pow_succ', Nat.sub_add_cancel hkm_pos]
      rw [h1, hpow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases heq : k * m = r
      · rw [if_pos heq.symm, if_pos heq, mul_one]
      · rw [if_neg (Ne.symm heq), if_neg heq, mul_zero]
  -- Compute RHS = `(dualExpFactorQ n d k * (C c * X^k)).coeff r`
  have hRHS : (dualExpFactorQ n d k * (Polynomial.C c * Polynomial.X ^ k)).coeff r =
      ∑ m ∈ Finset.range (d + 1),
        if k * (m + 1) = r then
          (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * pk ^ m) * c
        else 0 := by
    unfold dualExpFactorQ
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    generalize (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * pk ^ m) = am
    have h1 : Polynomial.C am * Polynomial.X ^ (k * m) * (Polynomial.C c * Polynomial.X ^ k) =
        Polynomial.C (am * c) * Polynomial.X ^ (k * (m + 1)) := by
      conv_rhs => rw [map_mul, show k * (m + 1) = k * m + k by ring, pow_add]
      ring
    rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases heq : k * (m + 1) = r
    · rw [if_pos heq.symm, if_pos heq, mul_one]
    · rw [if_neg (Ne.symm heq), if_neg heq, mul_zero]
  rw [hLHS, hRHS]
  -- Shift `m` on LHS: `m = 0` term is `0`! And `m = d` term on RHS has `k * (d + 1) ≥ d + 1 > r` so `0`!
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0_l : ∀ x : RxyQ n, (if k * 0 = r then ((k * 0 : ℕ) : RxyQ n) * x else (0 : RxyQ n)) = 0 := fun _ => by
    split_ifs <;> simp
  have hd_r : ∀ x : RxyQ n, (if k * (d + 1) = r then x else (0 : RxyQ n)) = 0 := fun _ => by
    have : r < k * (d + 1) := by nlinarith
    exact if_neg (by omega)
  rw [h0_l, add_zero, hd_r, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hkm
  · have hnat : ((k * (m + 1) : ℕ) : RxyQ n) = MvPolynomial.C (((k * (m + 1) : ℕ) : ℚ)) := by simp
    rw [hnat]
    dsimp only [c]
    have hfac : ((k * (m + 1) : ℕ) : ℚ) * (((-1 : ℚ) ^ ((k - 1) * (m + 1))) / (((m + 1).factorial : ℚ) * (k : ℚ) ^ (m + 1))) =
        (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * ((-1 : ℚ) ^ (k - 1)) := by
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, pow_succ, show (k - 1) * (m + 1) = (k - 1) * m + (k - 1) by ring, pow_add]
      push_cast
      field_simp [hk0, hm1, hmf]
    calc MvPolynomial.C (((k * (m + 1) : ℕ) : ℚ)) *
            (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * (m + 1))) / (((m + 1).factorial : ℚ) * (k : ℚ) ^ (m + 1))) * pk ^ (m + 1))
        = MvPolynomial.C (((k * (m + 1) : ℕ) : ℚ) * (((-1 : ℚ) ^ ((k - 1) * (m + 1))) / (((m + 1).factorial : ℚ) * (k : ℚ) ^ (m + 1)))) * pk ^ (m + 1) := by
          rw [map_mul, mul_assoc]
      _ = MvPolynomial.C ((((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * ((-1 : ℚ) ^ (k - 1))) * (pk ^ m * pk) := by
          rw [hfac, pow_succ]
      _ = (MvPolynomial.C (((-1 : ℚ) ^ ((k - 1) * m)) / ((m.factorial : ℚ) * (k : ℚ) ^ m)) * pk ^ m) * (MvPolynomial.C ((-1 : ℚ) ^ (k - 1)) * pk) := by
          rw [map_mul]; ring
  · rfl

lemma dualProdQ_eq_dualExpKernelQ_modEq (n d : ℕ) :
    ModEq d (dualProdQ n) (dualExpKernelQ n d) := by
  have h1 := dualProdQ_ode n d
  have h2 := dualExpKernelQ_ode n d
  have h0_prod : (dualProdQ n).coeff 0 = 1 := by
    unfold dualProdQ
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j _ => by simp
  have h0_exp : (dualExpKernelQ n d).coeff 0 = 1 := by
    unfold dualExpKernelQ
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun k hk => ?_
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    unfold dualExpFactorQ
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.mul_ne_zero (ne_of_gt hk_pos) hm0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hnot
  have hA0 : (dualLogDerivQ n d).coeff 0 = 0 := by
    unfold dualLogDerivQ
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    rcases r with _ | r
    · rw [h0_prod, h0_exp]
    · have hL1 := h1 (r + 1) hr
      have hL2 := h2 (r + 1) hr
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hL1 hL2
      have hmul_eq : (dualProdQ n * dualLogDerivQ n d).coeff (r + 1) =
          (dualExpKernelQ n d * dualLogDerivQ n d).coeff (r + 1) := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases hb0 : ab.2 = 0
        · rw [hb0, hA0, mul_zero, mul_zero]
        · rw [ih ab.1 (by omega) (by omega)]
      have heq : (dualProdQ n).coeff (r + 1) * ((r + 1 : ℕ) : RxyQ n) =
          (dualExpKernelQ n d).coeff (r + 1) * ((r + 1 : ℕ) : RxyQ n) := by
        have := (hL1.trans hmul_eq).trans hL2.symm
        simpa [Nat.cast_add, Nat.cast_one] using this
      -- Cancel `(r + 1 : RxyQ n)` using `MvPolynomial.C (((r + 1 : ℕ) : ℚ)⁻¹)`!
      have hinv := congr_arg (fun p : RxyQ n => p * MvPolynomial.C (((r + 1 : ℕ) : ℚ)⁻¹)) heq
      have hcancel : ((r + 1 : ℕ) : RxyQ n) * MvPolynomial.C (((r + 1 : ℕ) : ℚ)⁻¹) = 1 := by
        have h1' : ((r + 1 : ℕ) : RxyQ n) = MvPolynomial.C ((r + 1 : ℕ) : ℚ) := by simp
        rw [h1', ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)), map_one]
      simpa only [mul_assoc, hcancel, mul_one] using hinv

/-! ### 4.5 0-1 Matrix (Gale–Ryser) Lemma on `(dualProdQ n).coeff d` -/

lemma coeff_dualProdQ_eq_card_zeroOne (n d : ℕ) (e₁ e₂ : Fin n →₀ ℕ) :
    ((dualProdQ n).coeff d).coeff (Finsupp.mapDomain Sum.inl e₁ + Finsupp.mapDomain Sum.inr e₂) =
      ((Finset.univ.filter (fun S : Finset (Fin n × Fin n) =>
        S.card = d ∧
        (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = e₁ i) ∧
        (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = e₂ j))).card : ℚ) := by
  have hprod : dualProdQ n = ∑ S : Finset (Fin n × Fin n),
      Polynomial.C (∏ p ∈ S, (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) : RxyQ n)) *
        Polynomial.X ^ S.card := by
    unfold dualProdQ
    rw [← Fintype.prod_prod_type']
    have hcomm : (∏ p : Fin n × Fin n,
          (1 + Polynomial.C (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) * Polynomial.X)) =
        ∏ p : Fin n × Fin n,
          (Polynomial.C (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)) * Polynomial.X + 1) :=
      Finset.prod_congr rfl fun p _ => add_comm (1 : Polynomial (RxyQ n)) _
    rw [hcomm, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
  rw [hprod, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  have hterm : ∀ S : Finset (Fin n × Fin n),
      ((Polynomial.C (∏ p ∈ S, (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) : RxyQ n)) *
        Polynomial.X ^ S.card).coeff d).coeff (Finsupp.mapDomain Sum.inl e₁ + Finsupp.mapDomain Sum.inr e₂) =
      if S.card = d ∧
          (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = e₁ i) ∧
          (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = e₂ j)
      then 1 else 0 := by
    intro S
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hcard : S.card = d
    · rw [if_pos hcard.symm, mul_one]
      let expS : (Fin n ⊕ Fin n) →₀ ℕ :=
        ∑ p ∈ S, (Finsupp.single (Sum.inl p.1) 1 + Finsupp.single (Sum.inr p.2) 1)
      have hmon : (∏ p ∈ S, (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) : RxyQ n)) =
          MvPolynomial.monomial expS 1 := by
        suffices h : ∀ T : Finset (Fin n × Fin n),
            (∏ p ∈ T, (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) : RxyQ n)) =
              MvPolynomial.monomial (∑ p ∈ T, (Finsupp.single (Sum.inl p.1) 1 + Finsupp.single (Sum.inr p.2) 1)) 1 from h S
        intro T; induction T using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, MvPolynomial.X,
              MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : expS = Finsupp.mapDomain Sum.inl e₁ + Finsupp.mapDomain Sum.inr e₂ ↔
          (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = e₁ i) ∧
          (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = e₂ j) := by
        constructor
        · intro heq
          constructor
          · intro i
            have hi := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inl i)) heq
            simp only [expS, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, Finsupp.mapDomain_apply Sum.inl_injective] at hi
            have hnr : Finsupp.mapDomain Sum.inr e₂ (Sum.inl i) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
            rw [hnr, add_zero] at hi
            rw [Finset.card_filter]; simpa only [eq_comm] using hi
          · intro j
            have hj := congr_arg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inr j)) heq
            simp only [expS, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add, Finsupp.mapDomain_apply Sum.inr_injective] at hj
            have hnl : Finsupp.mapDomain Sum.inl e₁ (Sum.inr j) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
            rw [hnl, zero_add] at hj
            rw [Finset.card_filter]; simpa only [eq_comm] using hj
        · rintro ⟨h1, h2⟩
          ext x; rcases x with i | j
          · simp only [expS, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, Finsupp.mapDomain_apply Sum.inl_injective]
            have hnr : Finsupp.mapDomain Sum.inr e₂ (Sum.inl i) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
            rw [hnr, add_zero, ← h1 i, Finset.card_filter]
          · simp only [expS, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add, Finsupp.mapDomain_apply Sum.inr_injective]
            have hnl : Finsupp.mapDomain Sum.inl e₁ (Sum.inr j) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
            rw [hnl, zero_add, ← h2 j, Finset.card_filter]
      by_cases hcond : (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = e₁ i) ∧
          (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = e₂ j)
      · rw [if_pos (hiff.mpr hcond), if_pos ⟨hcard, hcond⟩]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg (fun h => hcond h.2)]
    · rw [if_neg (Ne.symm hcard), mul_zero, MvPolynomial.coeff_zero, if_neg (fun h => hcard h.1)]
  rw [Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_boole]

lemma coeff_dualProdQ_galeRyser {n d : ℕ} (hd : d ≤ n) {κ μ : YoungDiagram}
    (hκ : κ.card = d) (hμ : μ.card = d) :
    (¬ DominatedBy μ κ.transpose →
      ((dualProdQ n).coeff d).coeff
        (Finsupp.mapDomain Sum.inl (shapeToFinsupp n κ) + Finsupp.mapDomain Sum.inr (shapeToFinsupp n μ)) = 0) ∧
    (μ = κ.transpose →
      ((dualProdQ n).coeff d).coeff
        (Finsupp.mapDomain Sum.inl (shapeToFinsupp n κ) + Finsupp.mapDomain Sum.inr (shapeToFinsupp n μ)) = 1) := by
  rw [coeff_dualProdQ_eq_card_zeroOne]
  have hκ_len : κ.rowLens.length ≤ n := by
    have : κ.rowLens.length ≤ κ.card := by
      rw [YoungDiagram.length_rowLens]
      have hsub : (Finset.range (κ.colLen 0)).image (fun i => (i, 0)) ⊆ κ.cells := by
        intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)
      calc κ.colLen 0 = ((Finset.range (κ.colLen 0)).image (fun i => (i, 0))).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
        _ ≤ κ.cells.card := Finset.card_le_card hsub
    omega
  have hμ_len : μ.rowLens.length ≤ n := by
    have : μ.rowLens.length ≤ μ.card := by
      rw [YoungDiagram.length_rowLens]
      have hsub : (Finset.range (μ.colLen 0)).image (fun i => (i, 0)) ⊆ μ.cells := by
        intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)
      calc μ.colLen 0 = ((Finset.range (μ.colLen 0)).image (fun i => (i, 0))).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
        _ ≤ μ.cells.card := Finset.card_le_card hsub
    omega
  have hbound : ∀ (S : Finset (Fin n × Fin n)),
      (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = κ.rowLen i.val) →
      (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = μ.rowLen j.val) →
      ∀ k : ℕ, ∑ j ∈ Finset.range k, μ.rowLen j ≤ ∑ j ∈ Finset.range k, κ.transpose.rowLen j := by
    intro S hrow hcol k
    simp only [YoungDiagram.rowLen_transpose]
    conv_rhs => rw [sum_colLen_eq_sum_min κ k n hκ_len, ← Fin.sum_univ_eq_sum_range]
    have hμ_sum : ∑ j ∈ Finset.range k, μ.rowLen j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), μ.rowLen j.val := by
      by_cases hkn : k ≤ n
      · symm
        refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hkn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
        · intro _ _; rfl
      · have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := j.isLt; omega
        rw [hfilt, Fin.sum_univ_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (le_of_not_ge hkn)]
        have hzero : ∑ j ∈ Finset.Ico n k, μ.rowLen j = 0 :=
          Finset.sum_eq_zero fun j hj => rowLen_eq_zero_of_ge (le_trans hμ_len (Finset.mem_Ico.mp hj).1)
        rw [hzero, add_zero]
    rw [hμ_sum]
    -- Double count `T := S.filter (fun p => p.2.val < k)` by columns and by rows!
    let T := S.filter (fun p : Fin n × Fin n => p.2.val < k)
    have hT_col : T.card = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), μ.rowLen j.val := by
      have hbi : T = (Finset.univ.filter (fun j : Fin n => j.val < k)).biUnion (fun j => S.filter (fun p => p.2 = j)) := by
        ext p; simp only [T, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hp, hjk⟩ => ⟨p.2, hjk, hp, rfl⟩, fun ⟨_, hj, hp, heq⟩ => ⟨hp, heq ▸ hj⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun j : Fin n => j.val < k) : Set (Fin n))
          (fun j => S.filter (fun p => p.2 = j)) := by
        intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
        exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      rw [hbi, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun j _ => hcol j
    have hT_row : T.card = ∑ i : Fin n, (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card := by
      have hbi : T = (Finset.univ : Finset (Fin n)).biUnion (fun i => S.filter (fun p => p.1 = i ∧ p.2.val < k)) := by
        ext p; simp only [T, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hp, hjk⟩ => ⟨p.1, hp, rfl, hjk⟩, fun ⟨_, hp, _, hjk⟩ => ⟨hp, hjk⟩⟩
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
          (fun i => S.filter (fun p => p.1 = i ∧ p.2.val < k)) := by
        intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
        exact hab ((Finset.mem_filter.mp ha).2.1.symm.trans (Finset.mem_filter.mp hb).2.1)
      rw [hbi, Finset.card_biUnion hdisj]
    rw [← hT_col, hT_row]
    refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
    · rw [← hrow i]
      exact Finset.card_le_card (fun p hp => by simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
    · calc (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card
          ≤ ((Finset.range k).image (fun j => j)).card := by
            have hinj : Set.InjOn (fun p : Fin n × Fin n => p.2.val) (S.filter (fun p => p.1 = i ∧ p.2.val < k)) := by
              intro a ha b hb h
              exact Prod.ext ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) (Fin.ext h)
            have hsub : (S.filter (fun p => p.1 = i ∧ p.2.val < k)).image (fun p => p.2.val) ⊆ Finset.range k := by
              intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2
            rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans (by simp)
        _ = k := by simp
  constructor
  · intro hnot
    have hemp : Finset.univ.filter (fun S : Finset (Fin n × Fin n) =>
          S.card = d ∧
          (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = shapeToFinsupp n κ i) ∧
          (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = shapeToFinsupp n μ j)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro S _ ⟨_, hrow, hcol⟩
      exact hnot (hbound S hrow hcol)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  · intro hμ_eq
    subst hμ_eq
    let S₀ : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < κ.rowLen p.1.val)
    have hS₀_mem : S₀ ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin n) =>
          S.card = d ∧
          (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = shapeToFinsupp n κ i) ∧
          (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = shapeToFinsupp n κ.transpose j)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · have hbi : S₀.card = κ.cells.card := by
          refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
          · intro p hp; exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hp).2
          · intro a _ b _ h; exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
          · intro p hp
            have hp1 : p.1 < n := by
              have hlt : p.1 < κ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp (κ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
              rw [← YoungDiagram.length_rowLens] at hlt; exact lt_of_lt_of_le hlt hκ_len
            have hp2 : p.2 < n := by
              have hlt : p.2 < κ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
              have hle : κ.rowLen p.1 ≤ κ.card := by
                rw [card_eq_sum_rowLen_range hκ_len]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hp1)
              omega
            exact ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, YoungDiagram.mem_iff_lt_rowLen.mp hp⟩, rfl⟩
        rw [hbi]; exact hκ
      · intro i
        change (S₀.filter (fun p => p.1 = i)).card = κ.rowLen i.val
        have hle : κ.rowLen i.val ≤ n := by
          rw [← hκ, card_eq_sum_rowLen_range hκ_len] at hd
          have := Finset.single_le_sum (f := κ.rowLen) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr i.isLt)
          omega
        refine (Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_).trans (Finset.card_range _)
        · intro p hp; exact Finset.mem_range.mpr (by
            have h1 := (Finset.mem_filter.mp hp).1; have h2 := (Finset.mem_filter.mp hp).2
            rw [← h2]; exact (Finset.mem_filter.mp h1).2)
        · intro a ha b hb h
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) (Fin.ext h)
        · intro c hc
          exact ⟨(i, ⟨c, lt_of_lt_of_le (Finset.mem_range.mp hc) hle⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hc⟩, rfl⟩, rfl⟩
      · intro j
        change (S₀.filter (fun p => p.2 = j)).card = κ.transpose.rowLen j.val
        rw [YoungDiagram.rowLen_transpose]
        have hle : κ.colLen j.val ≤ n := le_trans (κ.colLen_anti 0 j.val (Nat.zero_le j.val)) (by rwa [← YoungDiagram.length_rowLens])
        refine (Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_).trans (Finset.card_range _)
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).1; have h2 := (Finset.mem_filter.mp hp).2
          have hmem : (p.1.val, j.val) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [← h2]; exact (Finset.mem_filter.mp h1).2)
          exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hmem)
        · intro a ha b hb h
          exact Prod.ext (Fin.ext h) ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · intro r hr
          have hmem : (r, j.val) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hr)
          exact ⟨(⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hle⟩, j),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩, rfl⟩, rfl⟩
    have huniq : Finset.univ.filter (fun S : Finset (Fin n × Fin n) =>
          S.card = d ∧
          (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = shapeToFinsupp n κ i) ∧
          (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = shapeToFinsupp n κ.transpose j)) = {S₀} := by
      ext S; simp only [Finset.mem_singleton]
      constructor
      · intro hS
        obtain ⟨_, hrow, hcol⟩ := (Finset.mem_filter.mp hS).2
        -- For every `k` and every `i : Fin n`, `(S.filter (p.1 = i ∧ p.2 < k)).card = min (κ.rowLen i) k`!
        have heq_row : ∀ (k : ℕ) (i : Fin n),
            (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card = min (κ.rowLen i.val) k := by
          intro k
          have hle_each : ∀ i : Fin n, (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card ≤ min (κ.rowLen i.val) k := by
            intro i; apply le_min
            · have hrow' : (S.filter (fun p => p.1 = i)).card = κ.rowLen i.val := hrow i
              rw [← hrow']
              exact Finset.card_le_card (fun p hp => by simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
            · have hinj : Set.InjOn (fun p : Fin n × Fin n => p.2.val) (S.filter (fun p => p.1 = i ∧ p.2.val < k)) := by
                intro a ha b hb h
                exact Prod.ext ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) (Fin.ext h)
              have hsub : (S.filter (fun p => p.1 = i ∧ p.2.val < k)).image (fun p => p.2.val) ⊆ Finset.range k := by
                intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2
              rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans (by simp)
          have hsum_eq : ∑ i : Fin n, (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card =
              ∑ i : Fin n, min (κ.rowLen i.val) k := by
            conv_rhs => rw [Fin.sum_univ_eq_sum_range (fun i => min (κ.rowLen i) k) n, ← sum_colLen_eq_sum_min κ k n hκ_len]
            have hT_col : (S.filter (fun p : Fin n × Fin n => p.2.val < k)).card =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), κ.colLen j.val := by
              have hbi : S.filter (fun p : Fin n × Fin n => p.2.val < k) =
                  (Finset.univ.filter (fun j : Fin n => j.val < k)).biUnion (fun j => S.filter (fun p => p.2 = j)) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨fun ⟨hp, hjk⟩ => ⟨p.2, hjk, hp, rfl⟩, fun ⟨_, hj, hp, heq⟩ => ⟨hp, heq ▸ hj⟩⟩
              have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun j : Fin n => j.val < k) : Set (Fin n))
                  (fun j => S.filter (fun p => p.2 = j)) := by
                intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
                exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
              rw [hbi, Finset.card_biUnion hdisj]
              refine Finset.sum_congr rfl fun j _ => ?_
              have := hcol j; simpa [shapeToFinsupp, YoungDiagram.rowLen_transpose] using this
            have hT_row : (S.filter (fun p : Fin n × Fin n => p.2.val < k)).card =
                ∑ i : Fin n, (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card := by
              have hbi : S.filter (fun p : Fin n × Fin n => p.2.val < k) =
                  (Finset.univ : Finset (Fin n)).biUnion (fun i => S.filter (fun p => p.1 = i ∧ p.2.val < k)) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨fun ⟨hp, hjk⟩ => ⟨p.1, hp, rfl, hjk⟩, fun ⟨_, hp, _, hjk⟩ => ⟨hp, hjk⟩⟩
              have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
                  (fun i => S.filter (fun p => p.1 = i ∧ p.2.val < k)) := by
                intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p ha hb
                exact hab ((Finset.mem_filter.mp ha).2.1.symm.trans (Finset.mem_filter.mp hb).2.1)
              rw [hbi, Finset.card_biUnion hdisj]
            rw [← hT_row, hT_col]
            by_cases hkn : k ≤ n
            · refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro a _ b _ h; exact Fin.ext h
              · intro r hr; exact ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hkn⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
              · intro _ _; rfl
            · have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k) = Finset.univ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := j.isLt; omega
              rw [hfilt, Fin.sum_univ_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (le_of_not_ge hkn)]
              have hzero : ∑ j ∈ Finset.Ico n k, κ.colLen j = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnj : n ≤ j := (Finset.mem_Ico.mp hj).1
                by_contra hne
                have hmem : (0, j) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
                have hlt : j < κ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
                have hle : κ.rowLen 0 ≤ κ.card := by
                  rw [card_eq_sum_rowLen_range hκ_len]
                  have hpos_len : 0 < κ.rowLens.length := by
                    rw [YoungDiagram.length_rowLens]
                    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                omega
              rw [hzero, add_zero]
          intro i
          exact le_antisymm (hle_each i) (by
            by_contra hlt
            have hlt' : (S.filter (fun p => p.1 = i ∧ p.2.val < k)).card < min (κ.rowLen i.val) k :=
              Nat.lt_of_not_le hlt
            have hstrict := Finset.sum_lt_sum (fun x _ => hle_each x) ⟨i, Finset.mem_univ i, hlt'⟩
            omega)
        -- Subtract `k = j + 1` minus `k = j` to deduce `(i, j) ∈ S ↔ j < κ.rowLen i`!
        ext ⟨i, j⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := heq_row (j.val + 1) i
        have h0 := heq_row j.val i
        have hdiff : S.filter (fun p => p.1 = i ∧ p.2.val < j.val + 1) =
            (if (i, j) ∈ S then {(i, j)} else ∅) ∪ S.filter (fun p => p.1 = i ∧ p.2.val < j.val) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_union]
          by_cases hij : (i, j) ∈ S
          · simp only [if_pos hij, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hab, rfl, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact Or.inr ⟨hab, rfl, h⟩
              · exact Or.inl ⟨rfl, Fin.ext h⟩
            · rintro (⟨rfl, rfl⟩ | ⟨hab, rfl, hlt⟩)
              · exact ⟨hij, rfl, Nat.lt_succ_self _⟩
              · exact ⟨hab, rfl, Nat.lt_succ_of_lt hlt⟩
          · simp only [if_neg hij, Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨hab, rfl, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact ⟨hab, rfl, h⟩
              · have : b = j := Fin.ext h; subst this; exact absurd hab hij
            · rintro ⟨hab, rfl, hlt⟩; exact ⟨hab, rfl, Nat.lt_succ_of_lt hlt⟩
        have hdisj : Disjoint (if (i, j) ∈ S then ({(i, j)} : Finset (Fin n × Fin n)) else ∅)
            (S.filter (fun p => p.1 = i ∧ p.2.val < j.val)) := by
          split_ifs <;> simp
        have hcard_diff := congr_arg Finset.card hdiff
        rw [h1, Finset.card_union_of_disjoint hdisj, h0] at hcard_diff
        by_cases hij : (i, j) ∈ S
        · rw [if_pos hij, Finset.card_singleton] at hcard_diff
          exact iff_of_true hij (by omega)
        · rw [if_neg hij, Finset.card_empty, zero_add] at hcard_diff
          exact iff_of_false hij (by omega)
      · rintro rfl; exact hS₀_mem
    rw [huniq, Finset.card_singleton, Nat.cast_one]

/-! ### 4.6 Orthogonality of `J_coeff` and `IsJackTable` -/

lemma multiset_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Multiset.map f) := by
  intro s t h
  induction s using Multiset.induction_on generalizing t with
  | empty => simpa [eq_comm] using h
  | cons a s ih =>
    rw [Multiset.map_cons] at h
    have hmem : f a ∈ Multiset.map f t := h ▸ Multiset.mem_cons_self _ _
    obtain ⟨b, hbt, hfab⟩ := Multiset.mem_map.mp hmem
    have hab : b = a := hf hfab
    subst b
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hbt
    rw [Multiset.map_cons] at h
    exact congr_arg (a ::ₘ ·) (ih ((Multiset.cons_inj_right _).mp h))

lemma eigJack_ne_of_ne {n : ℕ} {a b : YoungDiagram} (ha : a.card ≤ n) (hb : b.card ≤ n)
    (hne : a ≠ b) : ∃ u : Coefficient, eigJack n a u ≠ eigJack n b u := by
  by_contra hall
  push Not at hall
  let P : YoungDiagram → Polynomial Coefficient := fun shape =>
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (-(((n - 1 - i.val : ℕ) : Coefficient) +
      RatFunc.X * (shape.rowLen i.val : Coefficient))))
  have heval : ∀ (shape : YoungDiagram) (u : Coefficient), (P shape).eval u = eigJack n shape u := fun shape u => by
    dsimp only [P, eigJack]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hPeq : P a = P b := Polynomial.funext fun u => by rw [heval, heval, hall u]
  have hroots : ∀ shape : YoungDiagram, (P shape).roots =
      (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n =>
        -(((n - 1 - i.val : ℕ) : Coefficient) + RatFunc.X * (shape.rowLen i.val : Coefficient))) := fun shape => by
    dsimp only [P]
    have hne0 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (-(((n - 1 - i.val : ℕ) : Coefficient) +
        RatFunc.X * (shape.rowLen i.val : Coefficient))))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hne0]
    trans (Finset.univ : Finset (Fin n)).val.bind (fun i : Fin n =>
      {-(((n - 1 - i.val : ℕ) : Coefficient) + RatFunc.X * (shape.rowLen i.val : Coefficient))})
    · congr 1; funext i; exact Polynomial.roots_X_sub_C _
    · rw [Multiset.bind_singleton]
  have hreq : (P a).roots = (P b).roots := congr_arg Polynomial.roots hPeq
  rw [hroots a, hroots b] at hreq
  let f : YoungDiagram → Fin n → Polynomial ℚ := fun shape i =>
    Polynomial.C ((n - 1 - i.val : ℕ) : ℚ) + Polynomial.X * Polynomial.C (shape.rowLen i.val : ℚ)
  let φ : Polynomial ℚ → Coefficient := fun p => -algebraMap (Polynomial ℚ) Coefficient p
  have hφ_inj : Function.Injective φ := neg_injective.comp (IsFractionRing.injective (Polynomial ℚ) Coefficient)
  have hmap_eq : ∀ shape : YoungDiagram,
      (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n =>
        -(((n - 1 - i.val : ℕ) : Coefficient) + RatFunc.X * (shape.rowLen i.val : Coefficient))) =
      ((Finset.univ : Finset (Fin n)).val.map (f shape)).map φ := fun shape => by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, φ, f, map_add, map_mul, RatFunc.algebraMap_X, map_natCast]
  rw [hmap_eq a, hmap_eq b] at hreq
  have hpoly_eq := multiset_map_injective hφ_inj hreq
  have hcoeff_eq := congr_arg (Multiset.map (fun p : Polynomial ℚ => p.coeff 1)) hpoly_eq
  rw [Multiset.map_map, Multiset.map_map] at hcoeff_eq
  have hval_eq : ∀ shape : YoungDiagram,
      (Finset.univ : Finset (Fin n)).val.map ((fun p : Polynomial ℚ => p.coeff 1) ∘ f shape) =
      ((Finset.univ : Finset (Fin n)).val.map (fun i : Fin n => shape.rowLen i.val)).map (Nat.cast : ℕ → ℚ) := fun shape => by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, f, Polynomial.coeff_add, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_X_mul]
  rw [hval_eq a, hval_eq b] at hcoeff_eq
  have hnat_eq := multiset_map_injective (Nat.cast_injective (R := ℚ)) hcoeff_eq
  have hlist_perm : (List.ofFn (fun i : Fin n => a.rowLen i.val)).Perm (List.ofFn (fun i : Fin n => b.rowLen i.val)) := by
    rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map]
    exact hnat_eq
  have hlist_eq : List.ofFn (fun i : Fin n => a.rowLen i.val) = List.ofFn (fun i : Fin n => b.rowLen i.val) :=
    hlist_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp only [List.getElem_ofFn]; exact a.rowLen_anti i j hij.le)
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp only [List.getElem_ofFn]; exact b.rowLen_anti i j hij.le)
  apply hne
  apply ext_rowLen_fin ha hb
  intro i
  have := congr_arg (fun l : List ℕ => l[i.val]?) hlist_eq
  simpa [i.isLt] using this

lemma J_coeff_isSymmetric {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    (J_coeff n lam).IsSymmetric := by
  rw [J_coeff_eq_J_Sym1 hlam]; exact J_Sym1_isSymmetric n lam

lemma J_coeff_isHomogeneous {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    (J_coeff n lam).IsHomogeneous lam.card := by
  rw [J_coeff_eq_J_Sym1 hlam]
  intro e he
  have hsupp := inOrbitSpan_dominance_support hlam (J_Sym1_inOrbitSpan hlam) e (MvPolynomial.mem_support_iff.mpr he)
  rw [finsupp_weight_one_eq_sum, ← sortToShape_card]
  rcases hsupp with h | h
  · rw [h]
  · exact h.1

lemma cherednikProd_isSymmetric {n : ℕ} (u : Coefficient) {f : SymmetricPolynomial n}
    (hf : f.IsSymmetric) : (cherednikProd n u f).IsSymmetric := by
  have hswap : ∀ (a b : Fin n), a ≠ b →
      MvPolynomial.rename (Equiv.swap a b) (cherednikProd n u f) = cherednikProd n u f := by
    intro a b hab
    let σ : Equiv.Perm (Fin n) := Equiv.swap a b
    have hV : MvPolynomial.rename σ (vandermondePoly n) = -vandermondePoly n := by
      unfold vandermondePoly
      rw [AlgHom.map_det]
      have hmat : (MvPolynomial.rename σ).toRingHom.mapMatrix (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : SymmetricPolynomial n))) =
          (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : SymmetricPolynomial n))).submatrix σ id := by
        ext i r; simp [Matrix.vandermonde_apply, MvPolynomial.rename_X]
      change ((MvPolynomial.rename σ).toRingHom.mapMatrix (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : SymmetricPolynomial n)))).det = _
      rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hab]; simp
    have hS : MvPolynomial.rename σ (sekiguchiNum n u f) = -sekiguchiNum n u f := by
      unfold sekiguchiNum
      rw [map_sum]
      have hcoeff_inv : ∀ e : Fin n →₀ ℕ, f.coeff (Finsupp.mapDomain σ e) = f.coeff e := fun e => by
        have h := congr_arg (MvPolynomial.coeff (Finsupp.mapDomain σ e)) (hf σ)
        rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h
        exact h.symm
      have hsupp_inv : ∀ e ∈ f.support, Finsupp.mapDomain σ e ∈ f.support := fun e he => by
        rw [MvPolynomial.mem_support_iff, hcoeff_inv]; exact MvPolynomial.mem_support_iff.mp he
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun e _ => Finsupp.mapDomain σ e) hsupp_inv ?_ ?_ ?_
      · intro e₁ _ e₂ _ h; exact Finsupp.mapDomain_injective σ.injective h
      · intro e he
        refine ⟨Finsupp.mapDomain σ e, hsupp_inv e he, ?_⟩
        rw [← Finsupp.mapDomain_comp]
        have hinv : (σ : Fin n → Fin n) ∘ σ = id := funext fun x => Equiv.swap_apply_self a b x
        rw [hinv, Finsupp.mapDomain_id]
      · intro e _
        rw [map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_monomial, hcoeff_inv e, AlgHom.map_det]
        have hmat : (MvPolynomial.rename σ).toRingHom.mapMatrix
              (Matrix.of fun i r : Fin n => MvPolynomial.X i ^ r.val *
                MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * (e i : Coefficient))) =
            (Matrix.of fun i r : Fin n => MvPolynomial.X i ^ r.val *
              MvPolynomial.C (u + (r.val : Coefficient) + RatFunc.X * ((Finsupp.mapDomain σ e) i : Coefficient))).submatrix σ id := by
          apply Matrix.ext; intro i r
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
            map_mul, map_pow, Finsupp.mapDomain_apply σ.injective]
          change (MvPolynomial.rename σ) (MvPolynomial.X i) ^ r.val *
              (MvPolynomial.rename σ) (MvPolynomial.C _) = _
          rw [MvPolynomial.rename_X, MvPolynomial.rename_C]
        change _ * ((MvPolynomial.rename σ).toRingHom.mapMatrix _).det = _
        rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hab]; simp
    have hid := congr_arg (MvPolynomial.rename σ) (vandermonde_mul_cherednikProd n u f hf)
    rw [map_mul, hV, hS, ← vandermonde_mul_cherednikProd n u f hf] at hid
    have hVne : -vandermondePoly n ≠ 0 := neg_ne_zero.mpr (vandermondePoly_ne_zero n)
    apply mul_left_cancel₀ hVne
    rw [hid]; ring
  intro τ
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul ρ a b hab ih =>
    change MvPolynomial.rename ((Equiv.swap a b : Fin n → Fin n) ∘ ρ) (cherednikProd n u f) = _
    rw [← MvPolynomial.rename_rename, ih, hswap a b hab]

lemma eulerPoly_isHomogeneous {n d : ℕ} (i : Fin n) {f : SymmetricPolynomial n}
    (hf : f.IsHomogeneous d) : (eulerPoly i f).IsHomogeneous d := by
  rw [f.as_sum]
  suffices h : ∀ (S : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → Coefficient),
      (∀ e ∈ S, e.sum (fun _ k => k) = d) →
      (eulerPoly i (∑ e ∈ S, MvPolynomial.monomial e (c e))).IsHomogeneous d by
    refine h f.support (fun e => f.coeff e) fun e he => ?_
    rw [← finsupp_weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp he)
  intro S c hS
  induction S using Finset.induction_on with
  | empty => simp [eulerPoly_zero, MvPolynomial.isHomogeneous_zero]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, eulerPoly_add, eulerPoly_monomial, MvPolynomial.smul_monomial]
    refine MvPolynomial.IsHomogeneous.add ?_ (ih fun e he => hS e (Finset.mem_insert_of_mem he))
    intro e he
    rw [MvPolynomial.coeff_monomial] at he
    split_ifs at he with h
    · rw [← h, finsupp_weight_one_eq_sum]; exact hS a (Finset.mem_insert_self _ _)
    · exact absurd rfl he

lemma Nij_monom_sum_eq {n d : ℕ} (i j : Fin n) {e : Fin n →₀ ℕ} (he : e.sum (fun _ k => k) = d)
    (hij : i ≠ j) {a b : ℕ} (hab : a + b + 1 = e i + e j) :
    (Finsupp.equivFunOnFinite.symm (Function.update (Function.update (fun l => e l) i a) j b)).sum (fun _ k => k) + 1 = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hsum_e : ∑ x : Fin n, e x = d := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
  simp only [equivFunOnFinite_symm_apply]
  have hpair : ∑ x : Fin n, Function.update (Function.update (fun l => e l) i a) j b x =
      b + a + ∑ x ∈ (Finset.univ.erase j).erase i, e x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hij' : i ∈ (Finset.univ : Finset (Fin n)).erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ hij', Function.update_of_ne hij, Function.update_self, ← add_assoc]
    congr 1; refine Finset.sum_congr rfl fun x hx => ?_
    have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
    have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [Function.update_of_ne hxj, Function.update_of_ne hxi]
  have hpair_e : ∑ x : Fin n, e x = e j + e i + ∑ x ∈ (Finset.univ.erase j).erase i, e x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hij' : i ∈ (Finset.univ : Finset (Fin n)).erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ hij', ← add_assoc]
  rw [hpair]; omega

lemma Nij_isHomogeneous {n d : ℕ} (i j : Fin n) {f : SymmetricPolynomial n}
    (hf : f.IsHomogeneous (d + 1)) : (Nij i j f).IsHomogeneous d := by
  have hmon : ∀ (e : Fin n →₀ ℕ) (c : Coefficient), e.sum (fun _ k => k) = d + 1 →
      (NijMonom i j e c).IsHomogeneous d := by
    intro e c he
    unfold NijMonom
    split_ifs with hij hlt hgt
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
      have hklt : k < e i - e j := Finset.mem_range.mp hk
      intro e' he'; rw [MvPolynomial.coeff_monomial] at he'
      split_ifs at he' with heq
      · rw [← heq, finsupp_weight_one_eq_sum]
        have := Nij_monom_sum_eq i j he hij (a := e i - 1 - k) (b := e j + k) (by omega)
        omega
      · exact absurd rfl he'
    · refine MvPolynomial.IsHomogeneous.neg (MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_)
      have hklt : k < e j - e i := Finset.mem_range.mp hk
      intro e' he'; rw [MvPolynomial.coeff_monomial] at he'
      split_ifs at he' with heq
      · rw [← heq, finsupp_weight_one_eq_sum]
        have := Nij_monom_sum_eq i j he hij (a := e i + k) (b := e j - 1 - k) (by omega)
        omega
      · exact absurd rfl he'
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  unfold Nij
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => hmon e (f.coeff e) ?_
  rw [← finsupp_weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp he)

lemma X_mul_Nij_isHomogeneous {n d : ℕ} (l i j : Fin n) {f : SymmetricPolynomial n}
    (hf : f.IsHomogeneous d) : (MvPolynomial.X l * Nij i j f).IsHomogeneous d := by
  cases d with
  | zero =>
    have h0 : Nij i j f = 0 := by
      unfold Nij
      refine Finset.sum_eq_zero fun e he => ?_
      have hsum0 : e.sum (fun _ k => k) = 0 := by
        rw [← finsupp_weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum0
      have hei : e i = 0 := Nat.eq_zero_of_le_zero (hsum0 ▸ Finset.single_le_sum (f := fun x => e x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hej : e j = 0 := Nat.eq_zero_of_le_zero (hsum0 ▸ Finset.single_le_sum (f := fun x => e x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      unfold NijMonom; rw [hei, hej]; split_ifs <;> simp
    rw [h0, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ d =>
    have h := (MvPolynomial.isHomogeneous_X Coefficient l).mul (Nij_isHomogeneous i j hf)
    rw [add_comm] at h; exact h

lemma cherednik_isHomogeneous {n d : ℕ} (i : Fin n) {f : SymmetricPolynomial n}
    (hf : f.IsHomogeneous d) : (cherednik n i f).IsHomogeneous d := by
  unfold cherednik
  have hC : ∀ (c : Coefficient) (g : SymmetricPolynomial n), g.IsHomogeneous d → (MvPolynomial.C c * g).IsHomogeneous d :=
    fun c g hg => by
      have h := (MvPolynomial.isHomogeneous_C (Fin n) c).mul hg
      rw [zero_add] at h; exact h
  refine MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_
  · exact hC _ _ (eulerPoly_isHomogeneous i hf)
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => Nij_isHomogeneous i j ?_
    have h := (MvPolynomial.isHomogeneous_X Coefficient j).mul hf
    rw [add_comm] at h; exact h
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => X_mul_Nij_isHomogeneous j i j hf

lemma cherednikProd_isHomogeneous {n d : ℕ} (u : Coefficient) {f : SymmetricPolynomial n}
    (hf : f.IsHomogeneous d) : (cherednikProd n u f).IsHomogeneous d := by
  suffices h : ∀ L : List (Fin n), (cherednikProdAux n u L f).IsHomogeneous d from h _
  intro L; induction L with
  | nil => exact hf
  | cons i rest ih =>
    dsimp only [cherednikProdAux]
    refine MvPolynomial.IsHomogeneous.add ?_ (cherednik_isHomogeneous i ih)
    have hmul := (MvPolynomial.isHomogeneous_C (Fin n) (u + ((n - 1 : ℕ) : Coefficient))).mul ih
    rw [zero_add] at hmul; exact hmul

lemma J_coeff_orthogonal {n : ℕ} {a b : YoungDiagram} (ha : a.card ≤ n) (hb : b.card ≤ n)
    (hne : a ≠ b) :
    powerPairing (pCoords n a.card (J_coeff n a)) (pCoords n b.card (J_coeff n b)) = 0 := by
  by_cases hcard : a.card = b.card
  · let d := a.card
    have hd : d ≤ n := ha
    have hbd : b.card = d := hcard.symm
    rw [hbd]
    obtain ⟨u, hu⟩ := eigJack_ne_of_ne ha hb hne
    have hself := sekiguchi_selfAdjoint_of_mul_vandermonde hd u (cherednikProd n u)
      (cherednikProd_add n u) (cherednikProd_C_mul n u)
      (fun f hf1 hf2 => ⟨cherednikProd_isSymmetric u hf1, cherednikProd_isHomogeneous u hf2⟩)
      (fun f hf1 _ => vandermonde_mul_cherednikProd n u f hf1)
      (J_coeff_isSymmetric ha) (J_coeff_isHomogeneous ha)
      (J_coeff_isSymmetric hb) (hbd ▸ J_coeff_isHomogeneous hb)
    have hea : cherednikProd n u (J_coeff n a) = MvPolynomial.C (eigJack n a u) * J_coeff n a := by
      rw [J_coeff_eq_J_Sym1 ha]; exact inOrbitSpan_cherednikProd_eigen ha (J_Sym1_inOrbitSpan ha) u
    have heb : cherednikProd n u (J_coeff n b) = MvPolynomial.C (eigJack n b u) * J_coeff n b := by
      rw [J_coeff_eq_J_Sym1 hb]; exact inOrbitSpan_cherednikProd_eigen hb (J_Sym1_inOrbitSpan hb) u
    rw [hea, heb, pCoords_C_mul, pCoords_C_mul, powerPairing_smul_left, powerPairing_smul_right] at hself
    have hsub : (eigJack n a u - eigJack n b u) *
        powerPairing (pCoords n d (J_coeff n a)) (pCoords n d (J_coeff n b)) = 0 := by
      linear_combination hself
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu)
  · unfold powerPairing
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμa : μ.card = a.card := pCoords_isHomogeneousOf n a.card (J_coeff n a) μ hμ
    have h0 : pCoords n b.card (J_coeff n b) μ = 0 := by
      by_contra hnz
      have hμb := pCoords_isHomogeneousOf n b.card (J_coeff n b) μ (Finsupp.mem_support_iff.mpr hnz)
      exact hcard (hμa.symm.trans hμb)
    rw [h0, mul_zero, zero_mul, zero_mul]

/-- The Jack table `T` constructed from Knop–Sahi's `J_coeff`. -/
def jackTable (n : ℕ) : JackTable n where
  monic := fun lam => MvPolynomial.C (hookProduct lam (fun _ => false))⁻¹ * J_coeff n lam
  powers := fun lam => pCoords n lam.card (MvPolynomial.C (hookProduct lam (fun _ => false))⁻¹ * J_coeff n lam)

lemma integralJack_jackTable (n : ℕ) (lam : YoungDiagram) :
    integralJack (jackTable n) lam = J_coeff n lam := by
  unfold integralJack jackTable
  dsimp only
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hookProduct_ne_zero lam _), map_one, one_mul]

lemma jackTable_monic_isSymmetric {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    ((jackTable n).monic lam).IsSymmetric := by
  intro σ; simp only [jackTable, map_mul, MvPolynomial.rename_C, J_coeff_isSymmetric hlam σ]

lemma jackTable_monic_isHomogeneous {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    ((jackTable n).monic lam).IsHomogeneous lam.card := by
  simpa [jackTable, zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin n) (hookProduct lam (fun _ => false))⁻¹).mul (J_coeff_isHomogeneous hlam)

lemma jackTable_monic_coeff_self {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    ((jackTable n).monic lam).coeff (shapeToFinsupp n lam) = 1 := by
  simp only [jackTable, MvPolynomial.coeff_C_mul, J_coeff_eq_J_Sym1 hlam, J_Sym1_coeff_lead hlam]
  exact inv_mul_cancel₀ (hookProduct_ne_zero lam _)

lemma jackTable_monic_coeff_ne_zero_imp {n : ℕ} {lam μ : YoungDiagram} (hlam : lam.card ≤ n)
    (hμ : μ.card = lam.card)
    (hne0 : ((jackTable n).monic lam).coeff (shapeToFinsupp n μ) ≠ 0) :
    μ = lam ∨ StrictDom μ lam := by
  simp only [jackTable, MvPolynomial.coeff_C_mul, J_coeff_eq_J_Sym1 hlam] at hne0
  have hmem : shapeToFinsupp n μ ∈ (J_Sym1 n lam).support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne0)
  have hsupp := inOrbitSpan_dominance_support hlam (J_Sym1_inOrbitSpan hlam) _ hmem
  have hsort : sortToShape (shapeToFinsupp n μ) = μ := by
    rw [sortToShape_eq_iff (hμ ▸ hlam)]
    exact ⟨1, fun i => rfl⟩
  rwa [hsort] at hsupp

theorem jackTable_isJackTable (n : ℕ) : IsJackTable (jackTable n) := by
  constructor
  · intro lam hlam
    refine ⟨pCoords_isHomogeneousOf n lam.card _,
        eq_sum_powerSymmetric_pCoords hlam (jackTable_monic_isSymmetric hlam) (jackTable_monic_isHomogeneous hlam), ?_⟩
    let lower : ShapeCoefficients :=
      ∑ μ ∈ (shapesOfCard lam.card).erase lam,
        Finsupp.single μ (((jackTable n).monic lam).coeff (shapeToFinsupp n μ))
    have hlower_apply : ∀ μ : YoungDiagram, lower μ =
        if μ ∈ (shapesOfCard lam.card).erase lam then ((jackTable n).monic lam).coeff (shapeToFinsupp n μ) else 0 := by
      intro μ; simp only [lower, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hμ : μ ∈ (shapesOfCard lam.card).erase lam
      · rw [if_pos hμ, Finset.sum_eq_single μ]
        · simp
        · intro x _ hx; simp [hx]
        · intro hnot; exact absurd hμ hnot
      · rw [if_neg hμ]
        refine Finset.sum_eq_zero fun x hx => ?_
        have : x ≠ μ := fun h => hμ (h ▸ hx)
        simp [this]
    refine ⟨lower, ?_, ?_⟩
    · intro μ hμ
      rw [Finsupp.mem_support_iff, hlower_apply] at hμ
      split_ifs at hμ with hmem
      · obtain ⟨hne, hcard⟩ := Finset.mem_erase.mp hmem
        have hμc : μ.card = lam.card := mem_shapesOfCard.mp hcard
        refine ⟨hμc, hne, ?_⟩
        rcases jackTable_monic_coeff_ne_zero_imp hlam hμc hμ with rfl | hsd
        · exact absurd rfl hne
        · exact hsd.2.1
      · exact absurd rfl hμ
    · have hexp := eq_sum_monomialSymmetricR hlam (jackTable_monic_isSymmetric hlam) (jackTable_monic_isHomogeneous hlam)
      rw [hexp]
      have hlam_mem : lam ∈ shapesOfCard lam.card := mem_shapesOfCard.mpr rfl
      rw [← Finset.add_sum_erase _ _ hlam_mem, monomialSymmetricR_eq, jackTable_monic_coeff_self hlam, map_one, one_mul]
      apply congr_arg (monomialSymmetric n lam + ·)
      have hsub : lower.support ⊆ (shapesOfCard lam.card).erase lam := by
        intro μ hμ; rw [Finsupp.mem_support_iff, hlower_apply] at hμ
        by_contra hnot; rw [if_neg hnot] at hμ; exact hμ rfl
      rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)]
      refine Finset.sum_congr rfl fun μ hμ => by rw [hlower_apply, if_pos hμ, monomialSymmetricR_eq]
  · intro a b ha hb hne
    simp only [jackTable, pCoords_C_mul, powerPairing_smul_left, powerPairing_smul_right]
    rw [J_coeff_orthogonal ha hb hne, mul_zero, mul_zero]

/-! ### 4.7 Dual Cauchy Expansion & Uniqueness of `ω_α(P_λ)` -/

lemma card_transpose_eq (shape : YoungDiagram) : shape.transpose.card = shape.card := by
  change shape.transpose.cells.card = shape.cells.card
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; exact YoungDiagram.mem_transpose.mp hp
  · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp; exact ⟨(p.2, p.1), YoungDiagram.mem_transpose.mpr hp, rfl⟩

lemma dominatedBy_antisymm {a b : YoungDiagram} (h1 : DominatedBy a b) (h2 : DominatedBy b a) : a = b := by
  apply ext_rowLen
  intro i
  have hs1 : ∑ r ∈ Finset.range (i + 1), a.rowLen r = ∑ r ∈ Finset.range (i + 1), b.rowLen r :=
    le_antisymm (h1 (i + 1)) (h2 (i + 1))
  have hs0 : ∑ r ∈ Finset.range i, a.rowLen r = ∑ r ∈ Finset.range i, b.rowLen r :=
    le_antisymm (h1 i) (h2 i)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hs1
  omega

lemma strictDom_transpose {a b : YoungDiagram} (h : StrictDom a b) : StrictDom b.transpose a.transpose := by
  refine ⟨by rw [card_transpose_eq, card_transpose_eq]; exact h.1.symm,
    DominatedBy_transpose h.1 h.2.1, fun heq => h.2.2 ?_⟩
  have := congr_arg YoungDiagram.transpose heq
  simpa [YoungDiagram.transpose_transpose] using this.symm

/-- Every `monomialSymmetric n μ` is a linear combination of `{f κ | κ ≤_{dom} μ}` for any dominance-monic family `f`. -/
lemma monomialSymmetric_in_span_of_domMonic {n d : ℕ} (hd : d ≤ n)
    (f : YoungDiagram → SymmetricPolynomial n)
    (hdom : ∀ κ ∈ shapesOfCard d,
      f κ = monomialSymmetric n κ +
        ∑ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν κ),
          MvPolynomial.C ((f κ).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν) :
    ∀ μ ∈ shapesOfCard d, ∃ c : YoungDiagram → Coefficient,
      monomialSymmetric n μ =
        ∑ κ ∈ (shapesOfCard d).filter (fun κ => κ = μ ∨ StrictDom κ μ), MvPolynomial.C (c κ) * f κ := by
  intro μ hμ
  -- Strong induction on the number of shapes strictly dominated by `μ`!
  suffices h : ∀ k : ℕ, ∀ μ ∈ shapesOfCard d,
      ((shapesOfCard d).filter (fun ν => StrictDom ν μ)).card = k →
      ∃ c : YoungDiagram → Coefficient,
        monomialSymmetric n μ =
          ∑ κ ∈ (shapesOfCard d).filter (fun κ => κ = μ ∨ StrictDom κ μ), MvPolynomial.C (c κ) * f κ from
    h _ μ hμ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro μ hμ hcard
    have hlt_card : ∀ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν μ),
        ((shapesOfCard d).filter (fun κ => StrictDom κ ν)).card < k := by
      intro ν hν
      obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
      rw [← hcard]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨ν, hν, fun h => (Finset.mem_filter.mp h).2.irrefl⟩
      · intro κ hκ; obtain ⟨hκd, hκν⟩ := Finset.mem_filter.mp hκ
        exact Finset.mem_filter.mpr ⟨hκd, hκν.trans hsd⟩
    have hsub_ih : ∀ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν μ),
        ∃ cν : YoungDiagram → Coefficient,
          monomialSymmetric n ν =
            ∑ κ ∈ (shapesOfCard d).filter (fun κ => κ = μ ∨ StrictDom κ μ), MvPolynomial.C (cν κ) * f κ := by
      intro ν hν
      obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
      obtain ⟨c0, hc0⟩ := ih _ (hlt_card ν hν) ν hνd rfl
      refine ⟨fun κ => if κ = ν ∨ StrictDom κ ν then c0 κ else 0, ?_⟩
      rw [hc0]
      have hsub : (shapesOfCard d).filter (fun κ => κ = ν ∨ StrictDom κ ν) ⊆
          (shapesOfCard d).filter (fun κ => κ = μ ∨ StrictDom κ μ) := by
        intro κ hκ; obtain ⟨hκd, h1 | h1⟩ := Finset.mem_filter.mp hκ
        · subst h1; exact Finset.mem_filter.mpr ⟨hκd, Or.inr hsd⟩
        · exact Finset.mem_filter.mpr ⟨hκd, Or.inr (h1.trans hsd)⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun κ hκ => by dsimp only; rw [if_pos (Finset.mem_filter.mp hκ).2]
      · intro κ hκ hnot
        have : ¬ (κ = ν ∨ StrictDom κ ν) := fun h => hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hκ).1, h⟩)
        dsimp only; rw [if_neg this, map_zero, zero_mul]
    choose cν hcν using hsub_ih
    let S := (shapesOfCard d).filter (fun κ => κ = μ ∨ StrictDom κ μ)
    let T := (shapesOfCard d).filter (fun ν => StrictDom ν μ)
    refine ⟨fun κ => (if κ = μ then 1 else 0) - ∑ ν ∈ T.attach, ((f μ).coeff (shapeToFinsupp n ν.1)) * cν ν.1 ν.2 κ, ?_⟩
    have hm_eq : monomialSymmetric n μ = f μ - ∑ ν ∈ T, MvPolynomial.C ((f μ).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν := by
      have := hdom μ hμ; linear_combination -this
    rw [hm_eq, ← Finset.sum_attach T (fun ν => MvPolynomial.C ((f μ).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν)]
    have hrew : ∑ ν ∈ T.attach, MvPolynomial.C ((f μ).coeff (shapeToFinsupp n ν.1)) * monomialSymmetric n ν.1 =
        ∑ κ ∈ S, MvPolynomial.C (∑ ν ∈ T.attach, ((f μ).coeff (shapeToFinsupp n ν.1)) * cν ν.1 ν.2 κ) * f κ := by
      trans ∑ ν ∈ T.attach, ∑ κ ∈ S, MvPolynomial.C (((f μ).coeff (shapeToFinsupp n ν.1)) * cν ν.1 ν.2 κ) * f κ
      · refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hcν ν.1 ν.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ => by rw [map_mul, mul_assoc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => by rw [map_sum, Finset.sum_mul]
    rw [hrew]
    have hfμ : f μ = ∑ κ ∈ S, MvPolynomial.C (if κ = μ then (1 : Coefficient) else 0) * f κ := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro κ _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hμ, Or.inl rfl⟩) hnot
    conv_lhs => arg 1; rw [hfμ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun κ _ => by rw [map_sub, sub_mul]

lemma jackTable_monic_dom_exp {n d : ℕ} (hd : d ≤ n) {κ : YoungDiagram} (hκ : κ ∈ shapesOfCard d) :
    (jackTable n).monic κ = monomialSymmetric n κ +
      ∑ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν κ),
        MvPolynomial.C (((jackTable n).monic κ).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν := by
  have hκd : κ.card = d := mem_shapesOfCard.mp hκ
  have hκn : κ.card ≤ n := hκd ▸ hd
  have hexp := eq_sum_monomialSymmetricR hκn (jackTable_monic_isSymmetric hκn) (jackTable_monic_isHomogeneous hκn)
  rw [hκd] at hexp
  conv_lhs => rw [hexp, ← Finset.add_sum_erase _ _ hκ, monomialSymmetricR_eq, jackTable_monic_coeff_self hκn, map_one, one_mul]
  apply congr_arg (monomialSymmetric n κ + ·)
  have hsub : (shapesOfCard d).filter (fun ν => StrictDom ν κ) ⊆ (shapesOfCard d).erase κ := by
    intro ν hν; obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
    exact Finset.mem_erase.mpr ⟨hsd.2.2, hνd⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ν _ => by rw [monomialSymmetricR_eq]
  · intro ν hν hnot
    obtain ⟨hne, hνd⟩ := Finset.mem_erase.mp hν
    have h0 : ((jackTable n).monic κ).coeff (shapeToFinsupp n ν) = 0 := by
      by_contra hnz
      rcases jackTable_monic_coeff_ne_zero_imp hκn ((mem_shapesOfCard.mp hνd).trans hκd.symm) hnz with rfl | hsd
      · exact hne rfl
      · exact hnot (Finset.mem_filter.mpr ⟨hνd, hsd⟩)
    rw [h0, map_zero, zero_mul]

lemma jackTable_norm_ne_zero {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    powerPairing ((jackTable n).powers lam) ((jackTable n).powers lam) ≠ 0 := by
  let d := lam.card
  have hd : d ≤ n := hlam
  intro h0
  -- Every `a_κ := (jackTable n).powers κ` (`|κ| = d`) is orthogonal to `a_lam`!
  have horth_all : ∀ κ ∈ shapesOfCard d,
      powerPairing ((jackTable n).powers lam) ((jackTable n).powers κ) = 0 := by
    intro κ hκ
    by_cases hkl : κ = lam
    · subst hkl; exact h0
    · exact (jackTable_isJackTable n).2 lam κ hlam (mem_shapesOfCard.mp hκ ▸ hd) (Ne.symm hkl)
  -- Every `powerSymmetric n ν` (`|ν| = d`) is a linear combination of `{(jackTable n).monic κ | |κ| = d}`!
  have hspan_m : ∀ μ ∈ shapesOfCard d, ∃ c : YoungDiagram → Coefficient,
      monomialSymmetric n μ = ∑ κ ∈ shapesOfCard d, MvPolynomial.C (c κ) * (jackTable n).monic κ := by
    intro μ hμ
    obtain ⟨c0, hc0⟩ := monomialSymmetric_in_span_of_domMonic hd (jackTable n).monic
      (fun κ hκ => jackTable_monic_dom_exp hd hκ) μ hμ
    refine ⟨fun κ => if κ = μ ∨ StrictDom κ μ then c0 κ else 0, ?_⟩
    rw [hc0, ← Finset.sum_subset (Finset.filter_subset (fun κ => κ = μ ∨ StrictDom κ μ) (shapesOfCard d))]
    · refine Finset.sum_congr rfl fun κ hκ => by dsimp only; rw [if_pos (Finset.mem_filter.mp hκ).2]
    · intro κ hκ hnot
      have : ¬ (κ = μ ∨ StrictDom κ μ) := fun h => hnot (Finset.mem_filter.mpr ⟨hκ, h⟩)
      dsimp only; rw [if_neg this, map_zero, zero_mul]
  have hpair_p : ∀ ν ∈ shapesOfCard d,
      powerPairing ((jackTable n).powers lam) (pCoords n d (powerSymmetric n ν)) = 0 := by
    intro ν hν
    have hνd : ν.card = d := mem_shapesOfCard.mp hν
    have hp_m := powerSymmetricR_eq_sum_monomialSymmetricR (R := Coefficient) (h := hνd.le.trans hd)
    rw [powerSymmetricR_eq, hνd] at hp_m
    rw [hp_m]
    -- Use linearity of `pCoords` and `powerPairing`
    have hlin : ∀ (S : Finset YoungDiagram) (g : YoungDiagram → SymmetricPolynomial n),
        (∀ x ∈ S, powerPairing ((jackTable n).powers lam) (pCoords n d (g x)) = 0) →
        powerPairing ((jackTable n).powers lam) (pCoords n d (∑ x ∈ S, g x)) = 0 := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty =>
        have hp0 : pCoords n d (0 : SymmetricPolynomial n) = 0 := by ext x; simp [pCoords]
        simp [hp0, powerPairing_comm, powerPairing]
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, pCoords_add, powerPairing_add_right,
            hg a (Finset.mem_insert_self _ _), ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)), add_zero]
    refine hlin (shapesOfCard d) _ fun μ hμ => ?_
    rw [monomialSymmetricR_eq, pCoords_C_mul, powerPairing_smul_right]
    obtain ⟨c, hc⟩ := hspan_m μ hμ
    rw [hc, hlin (shapesOfCard d) _ (fun κ hκ => by
      rw [pCoords_C_mul, powerPairing_smul_right]
      have hκd : κ.card = d := mem_shapesOfCard.mp hκ
      have hpow_eq : pCoords n d ((jackTable n).monic κ) = (jackTable n).powers κ := by
        dsimp only [jackTable]; rw [hκd]
      rw [hpow_eq, horth_all κ hκ, mul_zero]), mul_zero]
  -- Hence every coordinate of `(jackTable n).powers lam` is `0`!
  have ha_zero : (jackTable n).powers lam = 0 := by
    ext ν
    by_cases hν : ν ∈ shapesOfCard d
    · have hp0 := hpair_p ν hν
      rw [pCoords_powerSymmetric hd (mem_shapesOfCard.mp hν), powerPairing_comm, powerPairing_single_left, one_mul] at hp0
      have hw : (centralizerSize ν : Coefficient) * (RatFunc.X : Coefficient) ^ ν.rowLens.length ≠ 0 :=
        mul_ne_zero (centralizerSize_ne_zero_coeff ν) (pow_ne_zero _ ratFunc_X_ne_zero)
      have hmul0 : ((jackTable n).powers lam ν) * ((centralizerSize ν : Coefficient) * (RatFunc.X : Coefficient) ^ ν.rowLens.length) = 0 := by
        linear_combination hp0
      exact (mul_eq_zero.mp hmul0).resolve_right hw
    · by_contra hnz
      exact hν (mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d _ ν (Finsupp.mem_support_iff.mpr hnz)))
  have hmon0 : (jackTable n).monic lam = 0 := by
    have h1 := ((jackTable_isJackTable n).1 lam hlam).2.1
    rw [ha_zero, Finsupp.sum_zero_index] at h1
    exact h1
  have hlead := jackTable_monic_coeff_self hlam
  rw [hmon0, MvPolynomial.coeff_zero] at hlead
  exact zero_ne_one hlead

/-- Orthogonal basis Cauchy-completeness via `Matrix.nonsing_inv_mul`! -/
lemma cauchy_matrix_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ι → Coefficient) (w N : ι → Coefficient)
    (hw : ∀ μ, w μ ≠ 0) (hN : ∀ lam, N lam ≠ 0)
    (horth : ∀ lam ρ, ∑ μ : ι, c lam μ * c ρ μ * w μ = if lam = ρ then N lam else 0) :
    ∀ μ ν : ι, ∑ lam : ι, (N lam)⁻¹ * c lam μ * c lam ν = if μ = ν then (w μ)⁻¹ else 0 := by
  let M : Matrix ι ι Coefficient := Matrix.of c
  let K : Matrix ι ι Coefficient := Matrix.of fun μ ρ => (N ρ)⁻¹ * c ρ μ * w μ
  have hMK : M * K = 1 := by
    ext lam ρ
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ μ : ι, M lam μ * K μ ρ = (N ρ)⁻¹ * ∑ μ : ι, c lam μ * c ρ μ * w μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by dsimp only [M, K, Matrix.of_apply]; ring
    rw [hsum, horth lam ρ]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (hN lam)
    · rw [mul_zero]
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hMK, Matrix.det_one]))
  have hKeq : K = M⁻¹ := by
    calc K = (M⁻¹ * M) * K := by rw [Matrix.nonsing_inv_mul M hdet, one_mul]
      _ = M⁻¹ * (M * K) := by rw [Matrix.mul_assoc]
      _ = M⁻¹ := by rw [hMK, mul_one]
  have hKM : K * M = 1 := by rw [hKeq, Matrix.nonsing_inv_mul M hdet]
  intro μ ν
  have hentry := congr_fun (congr_fun hKM μ) ν
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hsum : ∑ lam : ι, K μ lam * M lam ν = w μ * ∑ lam : ι, (N lam)⁻¹ * c lam μ * c lam ν := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lam _ => by dsimp only [M, K, Matrix.of_apply]; ring
  rw [hsum] at hentry
  have hmul := congr_arg ((w μ)⁻¹ * ·) hentry
  rw [← mul_assoc, inv_mul_cancel₀ (hw μ), one_mul] at hmul
  rw [hmul]; split_ifs <;> simp

def dualCauchySlice (n d : ℕ) : MvPolynomial (Fin n ⊕ Fin n) Coefficient :=
  ∑ μ ∈ shapesOfCard d,
    MvPolynomial.C (((-1 : Coefficient) ^ (d - μ.rowLens.length)) * (centralizerSize μ : Coefficient)⁻¹) *
      MvPolynomial.rename Sum.inl (powerSymmetric n μ) *
      MvPolynomial.rename Sum.inr (powerSymmetric n μ)

lemma map_coeff_dualExpKernelQ (n d : ℕ) :
    MvPolynomial.map (algebraMap ℚ Coefficient) ((dualExpKernelQ n d).coeff d) = dualCauchySlice n d := by
  unfold dualExpKernelQ dualExpFactorQ dualCauchySlice
  let S := (Finset.range (d + 1)).erase 0
  rw [Finset.prod_sum, Polynomial.finsetSum_coeff, map_sum]
  have hterm : ∀ g ∈ S.pi (fun _ => Finset.range (d + 1)),
      MvPolynomial.map (algebraMap ℚ Coefficient)
        ((∏ k ∈ S.attach,
          Polynomial.C
            (MvPolynomial.C (((-1 : ℚ) ^ ((k.1 - 1) * g k.1 k.2)) / (((g k.1 k.2).factorial : ℚ) * (k.1 : ℚ) ^ (g k.1 k.2))) *
              (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) ℚ k.1) *
               MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) ℚ k.1)) ^ (g k.1 k.2)) *
            Polynomial.X ^ (k.1 * g k.1 k.2)).coeff d) =
      if ∑ k ∈ S.attach, k.1 * g k.1 k.2 = d then
        ∏ k ∈ S.attach,
          MvPolynomial.C (((-1 : Coefficient) ^ ((k.1 - 1) * g k.1 k.2)) *
            (((g k.1 k.2).factorial : Coefficient) * (k.1 : Coefficient) ^ (g k.1 k.2))⁻¹) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k.1) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k.1)) ^ (g k.1 k.2)
      else 0 := by
    intro g _
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
    by_cases h : ∑ k ∈ S.attach, k.1 * g k.1 k.2 = d
    · rw [if_pos h.symm, if_pos h, mul_one, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, map_mul, MvPolynomial.map_C]
      have hpsum : ∀ (f : Fin n → Fin n ⊕ Fin n),
          MvPolynomial.map (algebraMap ℚ Coefficient) (MvPolynomial.rename f (MvPolynomial.psum (Fin n) ℚ k.1)) =
            MvPolynomial.rename f (MvPolynomial.psum (Fin n) Coefficient k.1) := fun f => by
        simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.rename_X, MvPolynomial.map_X]
      rw [hpsum Sum.inl, hpsum Sum.inr]
      congr 2
      simp only [div_eq_mul_inv, map_mul, map_inv₀, map_pow, map_neg, map_one, map_natCast]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero, map_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun g _ => shapeOfList (S.attach.toList.flatMap fun k => List.replicate (g k.1 k.2) k.1))
    (fun μ _ => fun k _ => μ.rowLens.count k)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg
    rw [mem_shapesOfCard]
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun k => List.replicate (g k.1 k.2) k.1), 0 < x := by
      intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨k, _, hxk⟩ := hx
      rw [List.mem_replicate] at hxk; rw [hxk.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp k.2).1
    rw [shapeOfList_card _ hpos, list_sum_flatMap]
    have h1 : ∀ k : {x // x ∈ S}, (List.replicate (g k.1 k.2) k.1).sum = k.1 * g k.1 k.2 := fun k => by
      simp [List.sum_replicate, mul_comm]
    simp_rw [h1]
    rw [finset_sum_map_toList S.attach (fun k => k.1 * g k.1 k.2), hg.2]
  · intro μ hμ
    have hμd : μ.card = d := mem_shapesOfCard.mp hμ
    rw [Finset.mem_filter, Finset.mem_pi]
    have hcount_sum : ∑ k ∈ S.attach, k.1 * μ.rowLens.count k.1 = d := by
      rw [← hμd, card_eq_sum_rowLen, sum_range_eq_list_sum, YoungDiagram.length_rowLens]
      have hrl : ((List.range (μ.colLen 0)).map μ.rowLen).sum = μ.rowLens.sum := rfl
      rw [hrl, Finset.sum_attach S (fun k => k * μ.rowLens.count k)]
      have hmemS : ∀ x ∈ μ.rowLens, x ∈ S := fun x hx => by
        rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨Nat.ne_of_gt (YoungDiagram.pos_of_mem_rowLens μ x hx), ?_⟩
        rw [YoungDiagram.rowLens, List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
        exact Nat.lt_succ_of_le ((rowLen_le_card μ i).trans hμd.le)
      have hlist_sum : ∀ l : List ℕ, (∀ x ∈ l, x ∈ S) → ∑ k ∈ S, k * l.count k = l.sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.sum_cons, ← ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          have haS : a ∈ S := hl a List.mem_cons_self
          rw [← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ haS]
          simp only [List.count_cons_self]
          have hother : ∑ k ∈ S.erase a, k * (a :: t).count k = ∑ k ∈ S.erase a, k * t.count k :=
            Finset.sum_congr rfl fun k hk => by rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hk).1)]
          rw [hother]; ring
      exact hlist_sum μ.rowLens hmemS
    refine ⟨fun k hk => Finset.mem_range.mpr ?_, hcount_sum⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    have hle : k * μ.rowLens.count k ≤ d := by
      rw [← hcount_sum]
      exact Finset.single_le_sum (f := fun x : {x // x ∈ S} => x.1 * μ.rowLens.count x.1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_attach S ⟨k, hk⟩)
    have : μ.rowLens.count k ≤ k * μ.rowLens.count k := Nat.le_mul_of_pos_left _ hk_pos
    omega
  · intro g hg
    funext k hk
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (g a.1 a.2) a.1), 0 < x := by
      intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
      rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
    have hfilt : (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1).filter (· ≠ 0) =
        S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1 :=
      List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
    have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1)
    rw [hfilt] at hperm
    rw [hperm.count_eq]
    have hcount_flat : ∀ (l : List {x // x ∈ S}), l.Nodup →
        (l.flatMap fun a => List.replicate (g a.1 a.2) a.1).count k =
          if ⟨k, hk⟩ ∈ l then g k hk else 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
        by_cases hak : a.1 = k
        · have ha_eq : a = ⟨k, hk⟩ := Subtype.ext hak; subst ha_eq; simp [hl.1]
        · have hne : a ≠ ⟨k, hk⟩ := fun h => hak (congr_arg Subtype.val h); simp [hak, Ne.symm hne]
    rw [hcount_flat _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.mpr (Finset.mem_attach S ⟨k, hk⟩))]
  · intro μ hμ
    have hμd : μ.card = d := mem_shapesOfCard.mp hμ
    have hmemS : ∀ x ∈ μ.rowLens, x ∈ S := fun x hx => by
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨Nat.ne_of_gt (YoungDiagram.pos_of_mem_rowLens μ x hx), ?_⟩
      rw [YoungDiagram.rowLens, List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
      exact Nat.lt_succ_of_le ((rowLen_le_card μ i).trans hμd.le)
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (μ.rowLens.count a.1) a.1), 0 < x := by
      intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
      rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
    have hfilt : (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1).filter (· ≠ 0) =
        S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1 :=
      List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
    have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1)
    rw [hfilt] at hperm
    have hperm2 : (shapeOfList (S.attach.toList.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1)).rowLens.Perm μ.rowLens := by
      rw [List.perm_iff_count]; intro x; rw [hperm.count_eq]
      have hcount_flat : ∀ (l : List {a // a ∈ S}), l.Nodup →
          (l.flatMap fun a => List.replicate (μ.rowLens.count a.1) a.1).count x =
            if hx : x ∈ S then (if ⟨x, hx⟩ ∈ l then μ.rowLens.count x else 0) else 0 := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
          by_cases hax : a.1 = x
          · subst hax; simp [a.2, hl.1]
          · by_cases hxS : x ∈ S
            · have hne : a ≠ ⟨x, hxS⟩ := fun h => hax (congr_arg Subtype.val h); simp [hxS, hax, Ne.symm hne]
            · simp [hxS, hax]
      rw [hcount_flat _ (Finset.nodup_toList _)]
      by_cases hxS : x ∈ S
      · simp [hxS, Finset.mem_toList]
      · rw [dif_neg hxS]; symm; exact List.count_eq_zero.mpr fun hx => hxS (hmemS x hx)
    have hrl_eq := hperm2.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
      (List.sortedGE_iff_pairwise.mp (YoungDiagram.rowLens_sorted _))
    exact YoungDiagram.equivListRowLens.injective (Subtype.ext hrl_eq)
  · intro g hg
    let μ := shapeOfList (S.attach.toList.flatMap fun k => List.replicate (g k.1 k.2) k.1)
    have hsum_d : ∑ k ∈ S.attach, k.1 * g k.1 k.2 = d := (Finset.mem_filter.mp hg).2
    have hpos : ∀ x ∈ S.attach.toList.flatMap (fun a => List.replicate (g a.1 a.2) a.1), 0 < x := by
      intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨a, _, hxa⟩ := hx
      rw [List.mem_replicate] at hxa; rw [hxa.2]; exact Nat.pos_of_ne_zero (Finset.mem_erase.mp a.2).1
    have hfilt : (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1).filter (· ≠ 0) =
        S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1 :=
      List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_gt (hpos x hx)]
    have hperm := shapeOfList_rowLens_perm (S.attach.toList.flatMap fun a => List.replicate (g a.1 a.2) a.1)
    rw [hfilt] at hperm
    have hμd : μ.card = d := by
      rw [shapeOfList_card _ hpos, list_sum_flatMap]
      have h1 : ∀ k : {x // x ∈ S}, (List.replicate (g k.1 k.2) k.1).sum = k.1 * g k.1 k.2 := fun k => by
        simp [List.sum_replicate, mul_comm]
      simp_rw [h1]; rw [finset_sum_map_toList S.attach (fun k => k.1 * g k.1 k.2), hsum_d]
    have hcount_eq : ∀ k : {x // x ∈ S}, μ.rowLens.count k.1 = g k.1 k.2 := by
      intro k; rw [hperm.count_eq]
      have hcount_flat : ∀ (l : List {a // a ∈ S}), l.Nodup →
          (l.flatMap fun a => List.replicate (g a.1 a.2) a.1).count k.1 =
            if k ∈ l then g k.1 k.2 else 0 := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
          by_cases hak : a.1 = k.1
          · have ha_eq : a = k := Subtype.ext hak; subst ha_eq; simp [hl.1]
          · have hne : a ≠ k := fun h => hak (congr_arg Subtype.val h); simp [hak, Ne.symm hne]
      rw [hcount_flat _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.mpr (Finset.mem_attach S k))]
    have hcent : centralizerSize μ = ∏ k ∈ S.attach, k.1 ^ (g k.1 k.2) * (g k.1 k.2).factorial := by
      unfold centralizerSize; rw [hμd]
      change ∏ r ∈ S, r ^ μ.rowLens.count r * (μ.rowLens.count r).factorial = _
      rw [← Finset.prod_attach S]
      exact Finset.prod_congr rfl fun k _ => by rw [hcount_eq k]
    have hlen : μ.rowLens.length = ∑ k ∈ S.attach, g k.1 k.2 := by
      rw [hperm.length_eq, List.length_flatMap]
      have h1 : ∀ k : {x // x ∈ S}, (List.replicate (g k.1 k.2) k.1).length = g k.1 k.2 := fun k => by simp
      simp_rw [h1]; exact finset_sum_map_toList S.attach (fun k => g k.1 k.2)
    have hpow : powerSymmetric n μ = ∏ k ∈ S.attach, (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2) := by
      rw [← powerSymmetricR_eq, powerSymmetricR_eq_list_prod, (hperm.map _).prod_eq, List.map_flatMap, list_prod_flatMap]
      have h1 : ∀ k : {x // x ∈ S}, ((List.replicate (g k.1 k.2) k.1).map (MvPolynomial.psum (Fin n) Coefficient)).prod =
          (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2) := fun k => by
        rw [List.map_replicate, List.prod_replicate]
      simp_rw [h1]
      exact finset_prod_map_toList S.attach (fun k => (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2))
    have hsign_exp : ∑ k ∈ S.attach, (k.1 - 1) * g k.1 k.2 = d - μ.rowLens.length := by
      have hadd : (∑ k ∈ S.attach, (k.1 - 1) * g k.1 k.2) + μ.rowLens.length = d := by
        rw [hlen, ← Finset.sum_add_distrib, ← hsum_d]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkpos : 1 ≤ k.1 := Nat.pos_of_ne_zero (Finset.mem_erase.mp k.2).1
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hkpos]
      omega
    rw [hcent, ← hsign_exp, hpow]
    have hscal : (∏ k ∈ S.attach, ((-1 : Coefficient) ^ ((k.1 - 1) * g k.1 k.2)) *
          (((g k.1 k.2).factorial : Coefficient) * (k.1 : Coefficient) ^ (g k.1 k.2))⁻¹) =
        ((-1 : Coefficient) ^ ∑ k ∈ S.attach, (k.1 - 1) * g k.1 k.2) *
          (((∏ k ∈ S.attach, k.1 ^ g k.1 k.2 * (g k.1 k.2).factorial : ℕ) : Coefficient))⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.cast_prod, ← Finset.prod_inv_distrib]
      congr 1; refine Finset.prod_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, Nat.cast_pow]; ring
    have hpol : (∏ k ∈ S.attach,
          (MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin n) Coefficient k.1) *
           MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin n) Coefficient k.1)) ^ (g k.1 k.2)) =
        MvPolynomial.rename Sum.inl (∏ k ∈ S.attach, (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2)) *
        MvPolynomial.rename Sum.inr (∏ k ∈ S.attach, (MvPolynomial.psum (Fin n) Coefficient k.1) ^ (g k.1 k.2)) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, hscal, hpol, mul_assoc]

lemma map_coeff_dualProdQ (n d : ℕ) :
    MvPolynomial.map (algebraMap ℚ Coefficient) ((dualProdQ n).coeff d) = dualCauchySlice n d := by
  rw [dualProdQ_eq_dualExpKernelQ_modEq n d d le_rfl, map_coeff_dualExpKernelQ]

/-- Coefficient-wise `τ` (`α ↦ α⁻¹`) on `ShapeCoefficients`. -/
def tauShape (a : ShapeCoefficients) : ShapeCoefficients :=
  a.mapRange tau (map_zero tau)

@[simp]
lemma tauShape_apply (a : ShapeCoefficients) (μ : YoungDiagram) : tauShape a μ = tau (a μ) := rfl

lemma tauShape_invol (a : ShapeCoefficients) : tauShape (tauShape a) = a := by
  ext μ; simp [tau_invol]

lemma tauShape_add (a b : ShapeCoefficients) : tauShape (a + b) = tauShape a + tauShape b := by
  ext μ; simp

lemma tauShape_sub (a b : ShapeCoefficients) : tauShape (a - b) = tauShape a - tauShape b := by
  ext μ; simp

lemma tauShape_smul (c : Coefficient) (a : ShapeCoefficients) : tauShape (c • a) = tau c • tauShape a := by
  ext μ; simp

/-- The `α⁻¹` power-sum inner product: `⟨a, b⟩_{α⁻¹} = τ(⟨τ a, τ b⟩_α)`. -/
def powerPairingInv (a b : ShapeCoefficients) : Coefficient :=
  tau (powerPairing (tauShape a) (tauShape b))

lemma powerPairingInv_eq_sum (a b : ShapeCoefficients) :
    powerPairingInv a b =
      a.sum fun μ t => t * b μ * (centralizerSize μ : Coefficient) * ((RatFunc.X : Coefficient)⁻¹) ^ μ.rowLens.length := by
  unfold powerPairingInv powerPairing
  have hsupp : (tauShape a).support = a.support := by
    ext μ; simp only [Finsupp.mem_support_iff, tauShape_apply, ne_eq]
    exact ⟨fun h ha => h (by rw [ha, map_zero]), fun h ht => h (by have := congr_arg tau ht; rwa [tau_invol, map_zero] at this)⟩
  rw [Finsupp.sum, hsupp, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [tauShape_apply, map_mul, map_pow, tau_invol, map_natCast, tau_X]

lemma powerPairingInv_comm (a b : ShapeCoefficients) : powerPairingInv a b = powerPairingInv b a := by
  unfold powerPairingInv; rw [powerPairing_comm]

lemma powerPairingInv_add_left (a₁ a₂ b : ShapeCoefficients) :
    powerPairingInv (a₁ + a₂) b = powerPairingInv a₁ b + powerPairingInv a₂ b := by
  unfold powerPairingInv; rw [tauShape_add, powerPairing_add_left, map_add]

lemma powerPairingInv_sub_left (a₁ a₂ b : ShapeCoefficients) :
    powerPairingInv (a₁ - a₂) b = powerPairingInv a₁ b - powerPairingInv a₂ b := by
  unfold powerPairingInv; rw [tauShape_sub, powerPairing_sub_left, map_sub]

lemma powerPairingInv_smul_left (c : Coefficient) (a b : ShapeCoefficients) :
    powerPairingInv (c • a) b = c * powerPairingInv a b := by
  unfold powerPairingInv; rw [tauShape_smul, powerPairing_smul_left, map_mul, tau_invol]

lemma powerPairingInv_add_right (a b₁ b₂ : ShapeCoefficients) :
    powerPairingInv a (b₁ + b₂) = powerPairingInv a b₁ + powerPairingInv a b₂ := by
  rw [powerPairingInv_comm, powerPairingInv_add_left, powerPairingInv_comm b₁ a, powerPairingInv_comm b₂ a]

lemma powerPairingInv_smul_right (c : Coefficient) (a b : ShapeCoefficients) :
    powerPairingInv a (c • b) = c * powerPairingInv a b := by
  rw [powerPairingInv_comm, powerPairingInv_smul_left, powerPairingInv_comm]

/-- The Macdonald involution `ω_α` on `ShapeCoefficients`: `p_μ ↦ (-1)^{|μ| - ℓ(μ)} α^{ℓ(μ)} p_μ`. -/
def omegaAlpha (a : ShapeCoefficients) : ShapeCoefficients :=
  a.sum fun μ c =>
    Finsupp.single μ (c * ((-1 : Coefficient) ^ (μ.card - μ.rowLens.length) * (RatFunc.X : Coefficient) ^ μ.rowLens.length))

lemma omegaAlpha_apply (a : ShapeCoefficients) (μ : YoungDiagram) :
    omegaAlpha a μ = a μ * ((-1 : Coefficient) ^ (μ.card - μ.rowLens.length) * (RatFunc.X : Coefficient) ^ μ.rowLens.length) := by
  unfold omegaAlpha
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hμ : μ ∈ a.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro x _ hx; simp [Finsupp.single_apply, hx]
    · intro hnot; exact absurd hμ hnot
  · have ha0 : a μ = 0 := Finsupp.notMem_support_iff.mp hμ
    rw [ha0, zero_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x ≠ μ := fun h => hμ (h ▸ hx)
    simp [Finsupp.single_apply, this]

lemma powerPairingInv_omegaAlpha (a b : ShapeCoefficients) :
    powerPairingInv (omegaAlpha a) (omegaAlpha b) = powerPairing a b := by
  rw [powerPairingInv_eq_sum]
  have hsupp : (omegaAlpha a).support = a.support := by
    ext μ; simp only [Finsupp.mem_support_iff, omegaAlpha_apply, ne_eq]
    have hne : ((-1 : Coefficient) ^ (μ.card - μ.rowLens.length) * (RatFunc.X : Coefficient) ^ μ.rowLens.length) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ ratFunc_X_ne_zero)
    exact ⟨fun h ha => h (by rw [ha, zero_mul]), fun h hm => h ((mul_eq_zero.mp hm).resolve_right hne)⟩
  rw [Finsupp.sum, hsupp]
  unfold powerPairing
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [omegaAlpha_apply, omegaAlpha_apply]
  have hsq : (-1 : Coefficient) ^ (μ.card - μ.rowLens.length) * (-1 : Coefficient) ^ (μ.card - μ.rowLens.length) = 1 := by
    rw [← mul_pow]; norm_num
  have hX : (RatFunc.X : Coefficient) ^ μ.rowLens.length * ((RatFunc.X : Coefficient)⁻¹) ^ μ.rowLens.length = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ratFunc_X_ne_zero, one_pow]
  calc a μ * ((-1) ^ (μ.card - μ.rowLens.length) * RatFunc.X ^ μ.rowLens.length) *
        (b μ * ((-1) ^ (μ.card - μ.rowLens.length) * RatFunc.X ^ μ.rowLens.length)) *
        (centralizerSize μ : Coefficient) * (RatFunc.X⁻¹) ^ μ.rowLens.length
      = (a μ * b μ * (centralizerSize μ : Coefficient) * RatFunc.X ^ μ.rowLens.length) *
        ((-1) ^ (μ.card - μ.rowLens.length) * (-1) ^ (μ.card - μ.rowLens.length)) *
        (RatFunc.X ^ μ.rowLens.length * (RatFunc.X⁻¹) ^ μ.rowLens.length) := by ring
    _ = a μ * b μ * (centralizerSize μ : Coefficient) * RatFunc.X ^ μ.rowLens.length := by rw [hsq, hX, mul_one, mul_one]

lemma pCoords_map_tau {n d : ℕ} (hd : d ≤ n) {f : SymmetricPolynomial n}
    (hf_sym : f.IsSymmetric) (hf_hom : f.IsHomogeneous d) :
    pCoords n d (MvPolynomial.map tau f) = tauShape (pCoords n d f) := by
  have hhom_tau : IsHomogeneousOf (tauShape (pCoords n d f)) d := by
    intro μ hμ
    rw [Finsupp.mem_support_iff, tauShape_apply] at hμ
    exact pCoords_isHomogeneousOf n d f μ (Finsupp.mem_support_iff.mpr fun h0 => hμ (by rw [h0, map_zero]))
  symm
  refine pCoords_unique hd hhom_tau ?_
  have hf_eq := eq_sum_powerSymmetric_pCoords hd hf_sym hf_hom
  have hmap := congr_arg (MvPolynomial.map tau) hf_eq
  rw [hmap]
  have hsub1 : (pCoords n d f).support ⊆ shapesOfCard d := fun μ hμ => mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d f μ hμ)
  have hsub2 : (tauShape (pCoords n d f)).support ⊆ shapesOfCard d := fun μ hμ => mem_shapesOfCard.mpr (hhom_tau μ hμ)
  rw [Finsupp.sum_of_support_subset _ hsub1 _ (by simp), Finsupp.sum_of_support_subset _ hsub2 _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, MvPolynomial.map_C, ← powerSymmetricR_eq, map_powerSymmetricR, powerSymmetricR_eq]; rfl

/-! ### 4.8 Exact Norm Formula: `powerPairing (pCoords J_λ) (pCoords J_λ) = jackNorm λ` -/

noncomputable def dualJackPoly (n d : ℕ) (κ : YoungDiagram) : SymmetricPolynomial n :=
  ∑ ν ∈ shapesOfCard d,
    MvPolynomial.C ((powerPairing ((jackTable n).powers κ) ((jackTable n).powers κ))⁻¹ *
      (omegaAlpha ((jackTable n).powers κ)) ν) * powerSymmetric n ν

lemma pCoords_dualJackPoly {n d : ℕ} (hd : d ≤ n) {κ : YoungDiagram} (hκ : κ ∈ shapesOfCard d) :
    pCoords n d (dualJackPoly n d κ) =
      (powerPairing ((jackTable n).powers κ) ((jackTable n).powers κ))⁻¹ •
        omegaAlpha ((jackTable n).powers κ) := by
  have hκd : κ.card = d := mem_shapesOfCard.mp hκ
  have hhom : IsHomogeneousOf ((powerPairing ((jackTable n).powers κ) ((jackTable n).powers κ))⁻¹ •
      omegaAlpha ((jackTable n).powers κ)) d := by
    intro μ hμ
    rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, omegaAlpha_apply] at hμ
    have ha_nz : (jackTable n).powers κ μ ≠ 0 := fun h0 => hμ (by simp [h0])
    exact hκd ▸ pCoords_isHomogeneousOf n κ.card _ μ (Finsupp.mem_support_iff.mpr ha_nz)
  symm
  refine pCoords_unique hd hhom ?_
  have hsub : ((powerPairing ((jackTable n).powers κ) ((jackTable n).powers κ))⁻¹ •
      omegaAlpha ((jackTable n).powers κ)).support ⊆ shapesOfCard d := fun μ hμ => mem_shapesOfCard.mpr (hhom μ hμ)
  rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)]
  rfl

lemma dualCauchy_jackTable_expansion {n d : ℕ} (hd : d ≤ n) :
    dualCauchySlice n d =
      ∑ κ ∈ shapesOfCard d,
        MvPolynomial.rename Sum.inl ((jackTable n).monic κ) *
        MvPolynomial.rename Sum.inr (dualJackPoly n d κ) := by
  let P : YoungDiagram → SymmetricPolynomial n := (jackTable n).monic
  let a : YoungDiagram → ShapeCoefficients := (jackTable n).powers
  let N : YoungDiagram → Coefficient := fun κ => powerPairing (a κ) (a κ)
  let Q : YoungDiagram → SymmetricPolynomial n := dualJackPoly n d
  have hN_ne : ∀ κ ∈ shapesOfCard d, N κ ≠ 0 := fun κ hκ => jackTable_norm_ne_zero ((mem_shapesOfCard.mp hκ).le.trans hd)
  let ι := ↥(shapesOfCard d)
  have hmat := cauchy_matrix_identity (ι := ι)
    (fun κ μ => a κ.1 μ.1)
    (fun μ => (centralizerSize μ.1 : Coefficient) * (RatFunc.X : Coefficient) ^ μ.1.rowLens.length)
    (fun κ => N κ.1)
    (fun μ => mul_ne_zero (centralizerSize_ne_zero_coeff μ.1) (pow_ne_zero _ ratFunc_X_ne_zero))
    (fun κ => hN_ne κ.1 κ.2)
    (fun κ ρ => by
      have hκd : κ.1.card = d := mem_shapesOfCard.mp κ.2
      have hρd : ρ.1.card = d := mem_shapesOfCard.mp ρ.2
      have hsub : (a κ.1).support ⊆ shapesOfCard d := fun μ hμ =>
        mem_shapesOfCard.mpr (hκd ▸ pCoords_isHomogeneousOf n κ.1.card _ μ hμ)
      have hpp : powerPairing (a κ.1) (a ρ.1) =
          ∑ μ : ι, a κ.1 μ.1 * a ρ.1 μ.1 * ((centralizerSize μ.1 : Coefficient) * (RatFunc.X : Coefficient) ^ μ.1.rowLens.length) := by
        unfold powerPairing
        rw [Finsupp.sum_of_support_subset _ hsub _ (by simp), ← Finset.sum_coe_sort (shapesOfCard d)]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [← hpp]
      split_ifs with h
      · subst h; rfl
      · exact (jackTable_isJackTable n).2 κ.1 ρ.1 (hκd.le.trans hd) (hρd.le.trans hd) (fun heq => h (Subtype.ext heq)))
  have hP_exp : ∀ κ ∈ shapesOfCard d, P κ = ∑ μ ∈ shapesOfCard d, MvPolynomial.C (a κ μ) * powerSymmetric n μ := by
    intro κ hκ
    have hκd : κ.card = d := mem_shapesOfCard.mp hκ
    have h1 := ((jackTable_isJackTable n).1 κ (hκd.le.trans hd)).2.1
    have hsub : (a κ).support ⊆ shapesOfCard d := fun μ hμ =>
      mem_shapesOfCard.mpr (hκd ▸ pCoords_isHomogeneousOf n κ.card _ μ hμ)
    rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)] at h1
    exact h1
  symm
  calc ∑ κ ∈ shapesOfCard d, MvPolynomial.rename Sum.inl (P κ) * MvPolynomial.rename Sum.inr (Q κ)
      = ∑ κ ∈ shapesOfCard d,
          (∑ μ ∈ shapesOfCard d, MvPolynomial.C (a κ μ) * MvPolynomial.rename Sum.inl (powerSymmetric n μ)) *
          (∑ ν ∈ shapesOfCard d, MvPolynomial.C ((N κ)⁻¹ * (omegaAlpha (a κ)) ν) * MvPolynomial.rename Sum.inr (powerSymmetric n ν)) := by
        refine Finset.sum_congr rfl fun κ hκ => ?_
        have h1 : MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (P κ) =
            ∑ μ ∈ shapesOfCard d, MvPolynomial.C (a κ μ) * MvPolynomial.rename (@Sum.inl (Fin n) (Fin n)) (powerSymmetric n μ) := by
          rw [hP_exp κ hκ, map_sum]
          exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, MvPolynomial.rename_C]
        have h2 : MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (Q κ) =
            ∑ ν ∈ shapesOfCard d, MvPolynomial.C ((N κ)⁻¹ * (omegaAlpha (a κ)) ν) * MvPolynomial.rename (@Sum.inr (Fin n) (Fin n)) (powerSymmetric n ν) := by
          dsimp only [Q, dualJackPoly]; rw [map_sum]
          exact Finset.sum_congr rfl fun ν _ => by rw [map_mul, MvPolynomial.rename_C]
        rw [h1, h2]
    _ = ∑ μ ∈ shapesOfCard d, ∑ ν ∈ shapesOfCard d,
          MvPolynomial.C ((∑ κ ∈ shapesOfCard d, (N κ)⁻¹ * a κ μ * a κ ν) *
            ((-1 : Coefficient) ^ (ν.card - ν.rowLens.length) * (RatFunc.X : Coefficient) ^ ν.rowLens.length)) *
            MvPolynomial.rename Sum.inl (powerSymmetric n μ) * MvPolynomial.rename Sum.inr (powerSymmetric n ν) := by
        trans ∑ κ ∈ shapesOfCard d, ∑ μ ∈ shapesOfCard d, ∑ ν ∈ shapesOfCard d,
            MvPolynomial.C ((N κ)⁻¹ * a κ μ * a κ ν *
              ((-1 : Coefficient) ^ (ν.card - ν.rowLens.length) * (RatFunc.X : Coefficient) ^ ν.rowLens.length)) *
              MvPolynomial.rename Sum.inl (powerSymmetric n μ) * MvPolynomial.rename Sum.inr (powerSymmetric n ν)
        · refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [omegaAlpha_apply]; simp only [map_mul]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    _ = dualCauchySlice n d := by
        unfold dualCauchySlice
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [Finset.sum_eq_single μ]
        · have hm := hmat ⟨μ, hμ⟩ ⟨μ, hμ⟩
          rw [if_pos rfl] at hm
          have hsum_eq : ∑ κ ∈ shapesOfCard d, (N κ)⁻¹ * a κ μ * a κ μ =
              ((centralizerSize μ : Coefficient) * (RatFunc.X : Coefficient) ^ μ.rowLens.length)⁻¹ := by
            rw [← Finset.sum_coe_sort (shapesOfCard d)]; exact hm
          rw [hsum_eq, mem_shapesOfCard.mp hμ]
          apply congr_arg (· * MvPolynomial.rename Sum.inr (powerSymmetric n μ))
          apply congr_arg (· * MvPolynomial.rename Sum.inl (powerSymmetric n μ))
          apply congr_arg MvPolynomial.C
          have hX : (RatFunc.X : Coefficient) ^ μ.rowLens.length ≠ 0 := pow_ne_zero _ ratFunc_X_ne_zero
          have hz : (centralizerSize μ : Coefficient) ≠ 0 := centralizerSize_ne_zero_coeff μ
          field_simp [hX, hz]
        · intro ν hν hne
          have hm := hmat ⟨μ, hμ⟩ ⟨ν, hν⟩
          rw [if_neg (fun h => hne (congr_arg Subtype.val h).symm)] at hm
          have hsum_eq : ∑ κ ∈ shapesOfCard d, (N κ)⁻¹ * a κ μ * a κ ν = 0 := by
            rw [← Finset.sum_coe_sort (shapesOfCard d)]; exact hm
          rw [hsum_eq, zero_mul, map_zero, zero_mul, zero_mul]
        · intro hnot; exact absurd hμ hnot

lemma dualJackPoly_domMonic_coeff {n d : ℕ} (hd : d ≤ n) :
    ∀ κ ∈ shapesOfCard d, ∀ μ ∈ shapesOfCard d,
      (¬ DominatedBy μ κ.transpose → (dualJackPoly n d κ).coeff (shapeToFinsupp n μ) = 0) ∧
      (μ = κ.transpose → (dualJackPoly n d κ).coeff (shapeToFinsupp n μ) = 1) := by
  let P : YoungDiagram → SymmetricPolynomial n := (jackTable n).monic
  let Q : YoungDiagram → SymmetricPolynomial n := dualJackPoly n d
  have hdual_exp := dualCauchy_jackTable_expansion hd
  have hcoeff_id : ∀ κ ∈ shapesOfCard d, ∀ μ ∈ shapesOfCard d,
      algebraMap ℚ Coefficient (((dualProdQ n).coeff d).coeff
        (Finsupp.mapDomain Sum.inl (shapeToFinsupp n κ) + Finsupp.mapDomain Sum.inr (shapeToFinsupp n μ))) =
      (Q κ).coeff (shapeToFinsupp n μ) +
        ∑ ρ ∈ (shapesOfCard d).filter (fun ρ => StrictDom κ ρ),
          (P ρ).coeff (shapeToFinsupp n κ) * (Q ρ).coeff (shapeToFinsupp n μ) := by
    intro κ hκ μ hμ
    have h1 := congr_arg (MvPolynomial.coeff (Finsupp.mapDomain Sum.inl (shapeToFinsupp n κ) +
        Finsupp.mapDomain Sum.inr (shapeToFinsupp n μ))) (map_coeff_dualProdQ n d)
    rw [MvPolynomial.coeff_map, hdual_exp, MvPolynomial.coeff_sum] at h1
    rw [h1]
    have hterm : ∀ ρ ∈ shapesOfCard d,
        (MvPolynomial.rename Sum.inl (P ρ) * MvPolynomial.rename Sum.inr (Q ρ)).coeff
          (Finsupp.mapDomain Sum.inl (shapeToFinsupp n κ) + Finsupp.mapDomain Sum.inr (shapeToFinsupp n μ)) =
        (P ρ).coeff (shapeToFinsupp n κ) * (Q ρ).coeff (shapeToFinsupp n μ) := fun ρ _ =>
      coeff_mapDomain_inl_add_inr n (P ρ) (Q ρ) (shapeToFinsupp n κ) (shapeToFinsupp n μ)
    rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hκ,
        jackTable_monic_coeff_self ((mem_shapesOfCard.mp hκ).le.trans hd), one_mul]
    apply congr_arg ((Q κ).coeff (shapeToFinsupp n μ) + ·)
    have hsub : (shapesOfCard d).filter (fun ρ => StrictDom κ ρ) ⊆ (shapesOfCard d).erase κ := by
      intro ρ hρ; obtain ⟨hρd, hsd⟩ := Finset.mem_filter.mp hρ
      exact Finset.mem_erase.mpr ⟨Ne.symm hsd.2.2, hρd⟩
    rw [← Finset.sum_subset hsub]
    intro ρ hρ hnot
    obtain ⟨hne, hρd⟩ := Finset.mem_erase.mp hρ
    have h0 : (P ρ).coeff (shapeToFinsupp n κ) = 0 := by
      by_contra hnz
      rcases jackTable_monic_coeff_ne_zero_imp ((mem_shapesOfCard.mp hρd).le.trans hd)
          ((mem_shapesOfCard.mp hκ).trans (mem_shapesOfCard.mp hρd).symm) hnz with rfl | hsd
      · exact hne rfl
      · exact hnot (Finset.mem_filter.mpr ⟨hρd, hsd⟩)
    rw [h0, zero_mul]
  suffices h : ∀ k : ℕ, ∀ κ ∈ shapesOfCard d,
      ((shapesOfCard d).filter (fun ρ => StrictDom κ ρ)).card = k →
      ∀ μ ∈ shapesOfCard d,
        (¬ DominatedBy μ κ.transpose → (Q κ).coeff (shapeToFinsupp n μ) = 0) ∧
        (μ = κ.transpose → (Q κ).coeff (shapeToFinsupp n μ) = 1) from
    fun κ hκ μ hμ => h _ κ hκ rfl μ hμ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro κ hκ hcard μ hμ
    have hlt_card : ∀ ρ ∈ (shapesOfCard d).filter (fun ρ => StrictDom κ ρ),
        ((shapesOfCard d).filter (fun τ => StrictDom ρ τ)).card < k := by
      intro ρ hρ; obtain ⟨hρd, hsd⟩ := Finset.mem_filter.mp hρ
      rw [← hcard]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
      · exact ⟨ρ, hρ, fun h => (Finset.mem_filter.mp h).2.irrefl⟩
      · intro τ hτ; obtain ⟨hτd, hρτ⟩ := Finset.mem_filter.mp hτ
        exact Finset.mem_filter.mpr ⟨hτd, hsd.trans hρτ⟩
    have hgr := coeff_dualProdQ_galeRyser hd (mem_shapesOfCard.mp hκ) (mem_shapesOfCard.mp hμ)
    have hid := hcoeff_id κ hκ μ hμ
    constructor
    · intro hnot
      have hsum0 : ∑ ρ ∈ (shapesOfCard d).filter (fun ρ => StrictDom κ ρ),
          (P ρ).coeff (shapeToFinsupp n κ) * (Q ρ).coeff (shapeToFinsupp n μ) = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ => ?_
        obtain ⟨hρd, hsd⟩ := Finset.mem_filter.mp hρ
        have hnot' : ¬ DominatedBy μ ρ.transpose := fun hdom =>
          hnot (fun j => le_trans (hdom j) ((DominatedBy_transpose hsd.1 hsd.2.1) j))
        rw [(ih _ (hlt_card ρ hρ) ρ hρd rfl μ hμ).1 hnot', mul_zero]
      rw [hgr.1 hnot, map_zero, hsum0, add_zero] at hid
      exact hid.symm
    · intro hμ_eq
      have hsum0 : ∑ ρ ∈ (shapesOfCard d).filter (fun ρ => StrictDom κ ρ),
          (P ρ).coeff (shapeToFinsupp n κ) * (Q ρ).coeff (shapeToFinsupp n μ) = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ => ?_
        obtain ⟨hρd, hsd⟩ := Finset.mem_filter.mp hρ
        have hnot' : ¬ DominatedBy μ ρ.transpose := by
          intro hdom; rw [hμ_eq] at hdom
          have hsd' := strictDom_transpose hsd
          exact hsd'.2.2 (dominatedBy_antisymm hsd'.2.1 hdom)
        rw [(ih _ (hlt_card ρ hρ) ρ hρd rfl μ hμ).1 hnot', mul_zero]
      rw [hgr.2 hμ_eq, map_one, hsum0, add_zero] at hid
      exact hid.symm

lemma dualJackPoly_dom_exp {n d : ℕ} (hd : d ≤ n) {μ : YoungDiagram} (hμ : μ ∈ shapesOfCard d) :
    dualJackPoly n d μ.transpose = monomialSymmetric n μ +
      ∑ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν μ),
        MvPolynomial.C ((dualJackPoly n d μ.transpose).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν := by
  have hQ_coeff := dualJackPoly_domMonic_coeff hd
  have hμ' : μ.transpose ∈ shapesOfCard d := mem_shapesOfCard.mpr (by rw [card_transpose_eq]; exact mem_shapesOfCard.mp hμ)
  have hQ_sym : (dualJackPoly n d μ.transpose).IsSymmetric := fun σ => by
    unfold dualJackPoly; rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [map_mul, MvPolynomial.rename_C, ← powerSymmetricR_eq, powerSymmetricR_isSymmetric _ n ν σ]
  have hQ_hom : (dualJackPoly n d μ.transpose).IsHomogeneous d := by
    unfold dualJackPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ν hν => ?_
    have hp : (powerSymmetric n ν).IsHomogeneous ν.card := by
      rw [← powerSymmetricR_eq]; exact powerSymmetricR_isHomogeneous _ n ν
    have h1 := (MvPolynomial.isHomogeneous_C (Fin n)
      ((powerPairing ((jackTable n).powers μ.transpose) ((jackTable n).powers μ.transpose))⁻¹ *
        (omegaAlpha ((jackTable n).powers μ.transpose)) ν)).mul hp
    rwa [zero_add, mem_shapesOfCard.mp hν] at h1
  have hexp := eq_sum_monomialSymmetricR hd hQ_sym hQ_hom
  conv_lhs =>
    rw [hexp, ← Finset.add_sum_erase _ _ hμ, monomialSymmetricR_eq,
        (hQ_coeff _ hμ' μ hμ).2 (YoungDiagram.transpose_transpose μ).symm, map_one, one_mul]
  apply congr_arg (monomialSymmetric n μ + ·)
  have hsub : (shapesOfCard d).filter (fun ν => StrictDom ν μ) ⊆ (shapesOfCard d).erase μ := by
    intro ν hν; obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
    exact Finset.mem_erase.mpr ⟨hsd.2.2, hνd⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ν _ => by rw [monomialSymmetricR_eq]
  · intro ν hν hnot
    obtain ⟨hne, hνd⟩ := Finset.mem_erase.mp hν
    have h0 : (dualJackPoly n d μ.transpose).coeff (shapeToFinsupp n ν) = 0 := by
      apply (hQ_coeff _ hμ' ν hνd).1
      rw [YoungDiagram.transpose_transpose]
      intro hdom
      exact hnot (Finset.mem_filter.mpr ⟨hνd, (mem_shapesOfCard.mp hνd).trans (mem_shapesOfCard.mp hμ).symm, hdom, hne⟩)
    rw [h0, map_zero, zero_mul]

lemma mapTauJack_dom_exp {n d : ℕ} (hd : d ≤ n) {μ : YoungDiagram} (hμ : μ ∈ shapesOfCard d) :
    MvPolynomial.map tau ((jackTable n).monic μ) = monomialSymmetric n μ +
      ∑ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν μ),
        MvPolynomial.C ((MvPolynomial.map tau ((jackTable n).monic μ)).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν := by
  have h1 := congr_arg (MvPolynomial.map tau) (jackTable_monic_dom_exp hd hμ)
  have hmap_m : ∀ shape : YoungDiagram, MvPolynomial.map tau (monomialSymmetric n shape) = monomialSymmetric n shape := fun shape => by
    rw [← monomialSymmetricR_eq, map_monomialSymmetricR, monomialSymmetricR_eq]
  conv_lhs => rw [h1, map_add, map_sum, hmap_m]
  apply congr_arg (monomialSymmetric n μ + ·)
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_mul, MvPolynomial.map_C, hmap_m, MvPolynomial.coeff_map]

lemma dualJackPoly_orth {n d : ℕ} (hd : d ≤ n) {κ ρ : YoungDiagram}
    (hκ : κ ∈ shapesOfCard d) (hρ : ρ ∈ shapesOfCard d) (hne : κ ≠ ρ) :
    powerPairingInv (pCoords n d (dualJackPoly n d κ)) (pCoords n d (dualJackPoly n d ρ)) = 0 := by
  rw [pCoords_dualJackPoly hd hκ, pCoords_dualJackPoly hd hρ,
      powerPairingInv_smul_left, powerPairingInv_smul_right, powerPairingInv_omegaAlpha]
  have h0 := (jackTable_isJackTable n).2 κ ρ ((mem_shapesOfCard.mp hκ).le.trans hd) ((mem_shapesOfCard.mp hρ).le.trans hd) hne
  rw [h0, mul_zero, mul_zero]

lemma mapTauJack_pCoords {n d : ℕ} (hd : d ≤ n) {κ : YoungDiagram} (hκ : κ ∈ shapesOfCard d) :
    pCoords n d (MvPolynomial.map tau ((jackTable n).monic κ.transpose)) =
      tauShape ((jackTable n).powers κ.transpose) := by
  have hκ'd : κ.transpose.card = d := by rw [card_transpose_eq]; exact mem_shapesOfCard.mp hκ
  have hhom : ((jackTable n).monic κ.transpose).IsHomogeneous d := by
    have h := jackTable_monic_isHomogeneous (n := n) (hκ'd.le.trans hd)
    rwa [hκ'd] at h
  have h1 := pCoords_map_tau hd (jackTable_monic_isSymmetric (hκ'd.le.trans hd)) hhom
  rw [h1]; dsimp only [jackTable]; rw [hκ'd]

lemma mapTauJack_orth {n d : ℕ} (hd : d ≤ n) {κ ρ : YoungDiagram}
    (hκ : κ ∈ shapesOfCard d) (hρ : ρ ∈ shapesOfCard d) (hne : κ ≠ ρ) :
    powerPairingInv
      (pCoords n d (MvPolynomial.map tau ((jackTable n).monic κ.transpose)))
      (pCoords n d (MvPolynomial.map tau ((jackTable n).monic ρ.transpose))) = 0 := by
  rw [mapTauJack_pCoords hd hκ, mapTauJack_pCoords hd hρ]
  unfold powerPairingInv
  rw [tauShape_invol, tauShape_invol]
  have hne' : κ.transpose ≠ ρ.transpose := fun h => hne (by have := congr_arg YoungDiagram.transpose h; simpa using this)
  have h0 := (jackTable_isJackTable n).2 κ.transpose ρ.transpose
    (by rw [card_transpose_eq, mem_shapesOfCard.mp hκ]; exact hd)
    (by rw [card_transpose_eq, mem_shapesOfCard.mp hρ]; exact hd) hne'
  rw [h0, map_zero]

lemma mapTauJack_norm_ne_zero {n d : ℕ} (hd : d ≤ n) {κ : YoungDiagram} (hκ : κ ∈ shapesOfCard d) :
    powerPairingInv
      (pCoords n d (MvPolynomial.map tau ((jackTable n).monic κ.transpose)))
      (pCoords n d (MvPolynomial.map tau ((jackTable n).monic κ.transpose))) ≠ 0 := by
  rw [mapTauJack_pCoords hd hκ]
  unfold powerPairingInv; rw [tauShape_invol]
  intro h0
  have h1 := congr_arg tau h0
  rw [tau_invol, map_zero] at h1
  exact jackTable_norm_ne_zero (by rw [card_transpose_eq, mem_shapesOfCard.mp hκ]; exact hd) h1

lemma dualJackPoly_eq_map_tau {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    dualJackPoly n lam.card lam = MvPolynomial.map tau ((jackTable n).monic lam.transpose) := by
  let d := lam.card
  have hd : d ≤ n := hlam
  let Q : YoungDiagram → SymmetricPolynomial n := dualJackPoly n d
  let R : YoungDiagram → SymmetricPolynomial n := fun κ => MvPolynomial.map tau ((jackTable n).monic κ.transpose)
  have hQ_dom_exp : ∀ μ ∈ shapesOfCard d,
      Q μ.transpose = monomialSymmetric n μ +
        ∑ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν μ),
          MvPolynomial.C ((Q μ.transpose).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν :=
    fun μ hμ => dualJackPoly_dom_exp hd hμ
  have hR_dom_exp : ∀ μ ∈ shapesOfCard d,
      R μ.transpose = monomialSymmetric n μ +
        ∑ ν ∈ (shapesOfCard d).filter (fun ν => StrictDom ν μ),
          MvPolynomial.C ((R μ.transpose).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν := by
    intro μ hμ; dsimp only [R]; rw [YoungDiagram.transpose_transpose]; exact mapTauJack_dom_exp hd hμ
  have hlam_mem : lam ∈ shapesOfCard d := mem_shapesOfCard.mpr rfl
  have hlam'_mem : lam.transpose ∈ shapesOfCard d := mem_shapesOfCard.mpr (card_transpose_eq lam)
  let T := (shapesOfCard d).filter (fun ν => StrictDom ν lam.transpose)
  have hdiff_span : ∃ w : YoungDiagram → Coefficient,
      Q lam - R lam = ∑ ν ∈ T, MvPolynomial.C (w ν) * R ν.transpose := by
    have hdiff_m : Q lam - R lam =
        ∑ ν ∈ T, MvPolynomial.C ((Q lam).coeff (shapeToFinsupp n ν) - (R lam).coeff (shapeToFinsupp n ν)) *
          monomialSymmetric n ν := by
      have h1 := hQ_dom_exp lam.transpose hlam'_mem
      have h2 := hR_dom_exp lam.transpose hlam'_mem
      rw [YoungDiagram.transpose_transpose] at h1 h2
      conv_lhs => rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by rw [map_sub, sub_mul]
    have hspan_R := monomialSymmetric_in_span_of_domMonic hd (fun μ => R μ.transpose) hR_dom_exp
    have hsub_R : ∀ ν ∈ T, ∃ cν : YoungDiagram → Coefficient,
        monomialSymmetric n ν = ∑ κ ∈ T, MvPolynomial.C (cν κ) * R κ.transpose := by
      intro ν hν; obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
      obtain ⟨c0, hc0⟩ := hspan_R ν hνd
      refine ⟨fun κ => if κ = ν ∨ StrictDom κ ν then c0 κ else 0, ?_⟩
      rw [hc0]
      have hsub : (shapesOfCard d).filter (fun κ => κ = ν ∨ StrictDom κ ν) ⊆ T := by
        intro κ hκ; obtain ⟨hκd, h1 | h1⟩ := Finset.mem_filter.mp hκ
        · subst h1; exact hν
        · exact Finset.mem_filter.mpr ⟨hκd, h1.trans hsd⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun κ hκ => by dsimp only; rw [if_pos (Finset.mem_filter.mp hκ).2]
      · intro κ hκ hnot
        have : ¬ (κ = ν ∨ StrictDom κ ν) := fun h => hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hκ).1, h⟩)
        dsimp only; rw [if_neg this, map_zero, zero_mul]
    choose cν hcν using hsub_R
    refine ⟨fun κ => ∑ ν ∈ T.attach, ((Q lam).coeff (shapeToFinsupp n ν.1) - (R lam).coeff (shapeToFinsupp n ν.1)) * cν ν.1 ν.2 κ, ?_⟩
    rw [hdiff_m, ← Finset.sum_attach T (fun ν => MvPolynomial.C ((Q lam).coeff (shapeToFinsupp n ν) - (R lam).coeff (shapeToFinsupp n ν)) * monomialSymmetric n ν)]
    trans ∑ ν ∈ T.attach, ∑ κ ∈ T,
        MvPolynomial.C (((Q lam).coeff (shapeToFinsupp n ν.1) - (R lam).coeff (shapeToFinsupp n ν.1)) * cν ν.1 ν.2 κ) * R κ.transpose
    · refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hcν ν.1 ν.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => by rw [map_mul, mul_assoc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => by rw [map_sum, Finset.sum_mul]
  have hQR_orth : ∀ ν ∈ T, powerPairingInv (pCoords n d (Q lam)) (pCoords n d (R ν.transpose)) = 0 := by
    intro ν hν
    obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
    have hspan_Q := monomialSymmetric_in_span_of_domMonic hd (fun μ => Q μ.transpose) hQ_dom_exp
    have hlin : ∀ (S : Finset YoungDiagram) (g : YoungDiagram → SymmetricPolynomial n),
        (∀ x ∈ S, powerPairingInv (pCoords n d (Q lam)) (pCoords n d (g x)) = 0) →
        powerPairingInv (pCoords n d (Q lam)) (pCoords n d (∑ x ∈ S, g x)) = 0 := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty =>
        have hp0 : pCoords n d (0 : SymmetricPolynomial n) = 0 := by ext x; simp [pCoords]
        simp [hp0, powerPairingInv_comm, powerPairingInv_eq_sum]
      | insert a U ha ih =>
        rw [Finset.sum_insert ha, pCoords_add, powerPairingInv_add_right,
            hg a (Finset.mem_insert_self _ _), ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)), add_zero]
    have hm_orth : ∀ μ ∈ shapesOfCard d, (μ = ν ∨ StrictDom μ ν) →
        powerPairingInv (pCoords n d (Q lam)) (pCoords n d (monomialSymmetric n μ)) = 0 := by
      intro μ hμ hμν
      obtain ⟨c, hc⟩ := hspan_Q μ hμ
      rw [hc]
      refine hlin _ _ fun κ hκ => ?_
      obtain ⟨hκd, hκμ⟩ := Finset.mem_filter.mp hκ
      rw [pCoords_C_mul, powerPairingInv_smul_right]
      have hκ'_mem : κ.transpose ∈ shapesOfCard d := mem_shapesOfCard.mpr (by rw [card_transpose_eq]; exact mem_shapesOfCard.mp hκd)
      have hne_lam : lam ≠ κ.transpose := by
        intro h; have hkl : κ = lam.transpose := by rw [h, YoungDiagram.transpose_transpose]
        subst hkl
        rcases hκμ with rfl | h1
        · rcases hμν with rfl | h2
          · exact hsd.irrefl
          · exact (h2.trans hsd).irrefl
        · rcases hμν with rfl | h2
          · exact (h1.trans hsd).irrefl
          · exact ((h1.trans h2).trans hsd).irrefl
      rw [dualJackPoly_orth hd hlam_mem hκ'_mem hne_lam, mul_zero]
    rw [hR_dom_exp ν hνd, pCoords_add, powerPairingInv_add_right, hm_orth ν hνd (Or.inl rfl), zero_add]
    refine hlin _ _ fun μ hμ => ?_
    obtain ⟨hμd, hμν⟩ := Finset.mem_filter.mp hμ
    rw [pCoords_C_mul, powerPairingInv_smul_right, hm_orth μ hμd (Or.inr hμν), mul_zero]
  obtain ⟨w, hw⟩ := hdiff_span
  have hw0 : ∀ ν ∈ T, w ν = 0 := by
    intro ν hν
    obtain ⟨hνd, hsd⟩ := Finset.mem_filter.mp hν
    have hν'_mem : ν.transpose ∈ shapesOfCard d := mem_shapesOfCard.mpr (by rw [card_transpose_eq]; exact mem_shapesOfCard.mp hνd)
    have hpair := congr_arg (fun f : SymmetricPolynomial n => powerPairingInv (pCoords n d f) (pCoords n d (R ν.transpose))) hw
    have hLHS : powerPairingInv (pCoords n d (Q lam - R lam)) (pCoords n d (R ν.transpose)) = 0 := by
      rw [pCoords_sub, powerPairingInv_sub_left, hQR_orth ν hν]
      have hne : lam ≠ ν.transpose := fun h => hsd.2.2 (by rw [h, YoungDiagram.transpose_transpose])
      rw [mapTauJack_orth hd hlam_mem hν'_mem hne, sub_zero]
    have hRHS : powerPairingInv (pCoords n d (∑ κ ∈ T, MvPolynomial.C (w κ) * R κ.transpose)) (pCoords n d (R ν.transpose)) =
        w ν * powerPairingInv (pCoords n d (R ν.transpose)) (pCoords n d (R ν.transpose)) := by
      have hlin_l : ∀ (S : Finset YoungDiagram) (g : YoungDiagram → SymmetricPolynomial n),
          powerPairingInv (pCoords n d (∑ x ∈ S, g x)) (pCoords n d (R ν.transpose)) =
            ∑ x ∈ S, powerPairingInv (pCoords n d (g x)) (pCoords n d (R ν.transpose)) := by
        intro S g; induction S using Finset.induction_on with
        | empty =>
          have hp0 : pCoords n d (0 : SymmetricPolynomial n) = 0 := by ext x; simp [pCoords]
          simp [hp0, powerPairingInv_eq_sum]
        | insert x U hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, pCoords_add, powerPairingInv_add_left, ih]
      rw [hlin_l, Finset.sum_eq_single ν]
      · rw [pCoords_C_mul, powerPairingInv_smul_left]
      · intro κ hκ hne
        rw [pCoords_C_mul, powerPairingInv_smul_left]
        have hκ'_mem : κ.transpose ∈ shapesOfCard d := mem_shapesOfCard.mpr (by rw [card_transpose_eq]; exact mem_shapesOfCard.mp (Finset.mem_filter.mp hκ).1)
        have hne' : κ.transpose ≠ ν.transpose := fun h => hne (by have := congr_arg YoungDiagram.transpose h; simpa using this)
        rw [mapTauJack_orth hd hκ'_mem hν'_mem hne', mul_zero]
      · intro hnot; exact absurd hν hnot
    rw [hLHS, hRHS] at hpair
    exact (mul_eq_zero.mp hpair.symm).resolve_right (mapTauJack_norm_ne_zero hd hν'_mem)
  have hdiff0 : Q lam - R lam = 0 := by
    rw [hw]; exact Finset.sum_eq_zero fun ν hν => by rw [hw0 ν hν, map_zero, zero_mul]
  exact sub_eq_zero.mp hdiff0

theorem J_coeff_powerPairing_self {n : ℕ} {lam : YoungDiagram} (hlam : lam.card ≤ n) :
    powerPairing (pCoords n lam.card (J_coeff n lam)) (pCoords n lam.card (J_coeff n lam)) =
      jackNorm lam := by
  let d := lam.card
  have hd : d ≤ n := hlam
  let P : YoungDiagram → SymmetricPolynomial n := (jackTable n).monic
  let a : YoungDiagram → ShapeCoefficients := (jackTable n).powers
  let N : YoungDiagram → Coefficient := fun κ => powerPairing (a κ) (a κ)
  have hN_ne : ∀ κ ∈ shapesOfCard d, N κ ≠ 0 := fun κ hκ => jackTable_norm_ne_zero ((mem_shapesOfCard.mp hκ).le.trans hd)
  have hlam_mem : lam ∈ shapesOfCard d := mem_shapesOfCard.mpr rfl
  have hlam'_mem : lam.transpose ∈ shapesOfCard d := mem_shapesOfCard.mpr (card_transpose_eq lam)
  have hQ_eq_R := dualJackPoly_eq_map_tau hlam
  have hQ_pCoords : pCoords n d (dualJackPoly n d lam) = (N lam)⁻¹ • omegaAlpha (a lam) :=
    pCoords_dualJackPoly hd hlam_mem
  have hR_pCoords : pCoords n d (MvPolynomial.map tau (P lam.transpose)) = tauShape (a lam.transpose) := by
    have hκ'd : lam.transpose.card = d := card_transpose_eq lam
    have h1 := pCoords_map_tau hd (jackTable_monic_isSymmetric (hκ'd.le.trans hd)) (hκ'd ▸ jackTable_monic_isHomogeneous (hκ'd.le.trans hd))
    rw [h1]; dsimp only [a, jackTable]; rw [hκ'd]
  have ha_sqf : ∀ κ ∈ shapesOfCard d, a κ (singleCol d) = (hookProduct κ (fun _ => false))⁻¹ := by
    intro κ hκ
    have hκd : κ.card = d := mem_shapesOfCard.mp hκ
    have hsq1 : (P κ).coeff (squarefreeExp n d) = (hookProduct κ (fun _ => false))⁻¹ * (d.factorial : Coefficient) := by
      dsimp only [P, jackTable]
      rw [MvPolynomial.coeff_C_mul, J_coeff_eq_J_Sym1 (hκd.le.trans hd)]
      have hsq_eq : squarefreeExp n d = compFinsupp (sqfExp n 0 κ.card) := by
        ext i; simp [squarefreeExp, compFinsupp, sqfExp, hκd]
      rw [hsq_eq, J_Sym1_coeff_sqf (hκd.le.trans hd), hκd]
    have hsq2 : (P κ).coeff (squarefreeExp n d) = a κ (singleCol d) * (d.factorial : Coefficient) := by
      have h1 := ((jackTable_isJackTable n).1 κ (hκd.le.trans hd)).2.1
      have hsub : (a κ).support ⊆ shapesOfCard d := fun μ hμ =>
        mem_shapesOfCard.mpr (hκd ▸ pCoords_isHomogeneousOf n κ.card _ μ hμ)
      rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)] at h1
      change P κ = ∑ μ ∈ shapesOfCard d, MvPolynomial.C (a κ μ) * powerSymmetric n μ at h1
      rw [h1, MvPolynomial.coeff_sum, Finset.sum_eq_single (singleCol d)]
      · rw [MvPolynomial.coeff_C_mul, coeff_squarefree_powerSymmetric hd (singleCol_card d), if_pos rfl]
      · intro μ hμ hne
        rw [MvPolynomial.coeff_C_mul, coeff_squarefree_powerSymmetric hd (mem_shapesOfCard.mp hμ), if_neg hne, mul_zero]
      · intro hnot; exact absurd (mem_shapesOfCard.mpr (singleCol_card d)) hnot
    have hfac_ne : (d.factorial : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    exact mul_right_cancel₀ hfac_ne (hsq2.symm.trans hsq1)
  have hcoord := congr_arg (fun f : SymmetricPolynomial n => pCoords n d f (singleCol d)) hQ_eq_R
  rw [hQ_pCoords, hR_pCoords, Finsupp.smul_apply, smul_eq_mul,
      omegaAlpha_apply, tauShape_apply, ha_sqf lam hlam_mem, ha_sqf lam.transpose hlam'_mem,
      singleCol_card, singleCol_rowLens, List.length_replicate, Nat.sub_self, pow_zero, one_mul, map_inv₀] at hcoord
  have hN_eq : N lam = hookProduct lam (fun _ => true) / hookProduct lam (fun _ => false) := by
    have h1 := hookProduct_ne_zero lam (fun _ => false)
    have h2 : tau (hookProduct lam.transpose (fun _ => false)) ≠ 0 := by
      intro h0; have := congr_arg tau h0; rw [tau_invol, map_zero] at this
      exact hookProduct_ne_zero lam.transpose _ this
    have h3 := hN_ne lam hlam_mem
    have htr := tau_hookProduct_transpose lam
    change (RatFunc.X : Coefficient) ^ d * tau (hookProduct lam.transpose (fun _ => false)) = hookProduct lam (fun _ => true) at htr
    rw [← htr]
    generalize N lam = nv at hcoord h3 ⊢
    generalize hookProduct lam (fun _ => false) = hf at hcoord h1 ⊢
    generalize tau (hookProduct lam.transpose (fun _ => false)) = ht at hcoord h2 ⊢
    generalize (RatFunc.X : Coefficient) ^ d = xd at hcoord ⊢
    field_simp [h1, h2, h3] at hcoord ⊢
    linear_combination -hcoord
  -- Convert from `N lam = powerPairing (pCoords (P lam)) (pCoords (P lam))` to `J_coeff n lam`!
  have hJ_eq : J_coeff n lam = MvPolynomial.C (hookProduct lam (fun _ => false)) * P lam :=
    (integralJack_jackTable n lam).symm
  rw [hJ_eq, pCoords_C_mul, powerPairing_smul_left, powerPairing_smul_right]
  change hookProduct lam (fun _ => false) * (hookProduct lam (fun _ => false) * N lam) = jackNorm lam
  rw [hN_eq, jackNorm]
  have h1 := hookProduct_ne_zero lam (fun _ => false)
  field_simp [h1]

end Section4

/-!
## Section 5: 4-Line Pivot Congruence, Integral Product Expansion, and `OMA.solution`
-/

section Section5

/-! ### 5.1 Polynomial-Ring Pivot Congruence (`h_poly ∣ J_poly n t - J_poly n s`) -/

def skipTwo (r₀ r₁ i : ℕ) : ℕ :=
  if i < r₀ then i else if i + 1 < r₁ then i + 1 else i + 2

lemma skipTwo_strictMono {r₀ r₁ : ℕ} (hr : r₀ < r₁) : StrictMono (skipTwo r₀ r₁) := by
  intro a b hab
  unfold skipTwo
  split_ifs <;> omega

lemma skipTwo_ne {r₀ r₁ : ℕ} (hr : r₀ < r₁) (i : ℕ) :
    skipTwo r₀ r₁ i ≠ r₀ ∧ skipTwo r₀ r₁ i ≠ r₁ := by
  unfold skipTwo
  split_ifs <;> omega

lemma skipTwo_lt {r₀ r₁ m i : ℕ} (hr : r₀ < r₁) (hm : r₁ < m) (hi : i < m - 2) :
    skipTwo r₀ r₁ i < m := by
  unfold skipTwo
  split_ifs <;> omega

/-- The core polynomial-ring pivot congruence: if `Pivot s t h` with `s.card ≤ n`, `t.card ≤ n`,
then `h` lifts to `h_poly : Polynomial ℚ` dividing `J_poly n t - J_poly n s` in `ℚ[α][x_0, ..., x_{n-1}]`! -/
theorem pivot_J_poly_dvd {n : ℕ} {s t : YoungDiagram} {h : Coefficient}
    (hp : Pivot s t h) (hs_card : s.card ≤ n) (ht_card : t.card ≤ n) :
    ∃ (h_poly : Polynomial ℚ) (q : MvPolynomial (Fin n) (Polynomial ℚ)),
      algebraMap (Polynomial ℚ) Coefficient h_poly = h ∧
      J_poly n t - J_poly n s = MvPolynomial.C h_poly * q := by
  obtain ⟨r₀, r₁, c₀, c₁, hr, hc, hs0, ht0, hs1, ht1, heq, hbefore, hafter, hh⟩ := pivot_structure hp
  let h_poly : Polynomial ℚ :=
    Polynomial.X * Polynomial.C ((c₁ - c₀ : ℕ) : ℚ) + Polynomial.C ((r₁ - r₀ : ℕ) : ℚ)
  have hh_map : algebraMap (Polynomial ℚ) Coefficient h_poly = h := by
    rw [hh]; dsimp only [h_poly]
    rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    simp only [map_add, map_mul, RatFunc.algebraMap_X, map_natCast]
  have hh_ne : h_poly ≠ 0 := by
    intro h0
    have hcoeff1 := congr_arg (fun p : Polynomial ℚ => p.coeff 1) h0
    simp only [h_poly, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero,
      Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] at hcoeff1
    have hca : c₁ - c₀ = 0 := Nat.cast_injective (R := ℚ) (by simpa using hcoeff1)
    omega
  let m := max s.rowLens.length t.rowLens.length
  have hr1_lt_s : r₁ < s.rowLens.length := lt_rowLens_length_iff.mpr (by omega)
  have hr1_lt_m : r₁ < m := lt_of_lt_of_le hr1_lt_s (le_max_left _ _)
  have hm_ge2 : 2 ≤ m := by omega
  have hsm : s.rowLens.length ≤ m := le_max_left _ _
  have htm : t.rowLens.length ≤ m := le_max_right _ _
  let other : ℕ → ℕ := fun i => s.rowLen (skipTwo r₀ r₁ i)
  have hother_t : ∀ i, t.rowLen (skipTwo r₀ r₁ i) = other i := fun i => by
    have ⟨h1, h2⟩ := skipTwo_ne hr i
    exact (heq _ h1 h2).symm
  have hother_gt_c1 : ∀ i, i < r₀ → c₁ < other i := fun i hi => by
    dsimp only [other, skipTwo]; rw [if_pos hi]; exact hbefore i hi
  have hother_mid : ∀ i, r₀ ≤ i → i + 1 < r₁ → c₀ < other i ∧ other i ≤ c₁ := fun i hi1 hi2 => by
    dsimp only [other, skipTwo]; rw [if_neg (not_lt.mpr hi1), if_pos hi2]
    have hle : s.rowLen (i + 1) ≤ s.rowLen r₀ := s.rowLen_anti r₀ (i + 1) (by omega)
    have hge : s.rowLen r₁ ≤ s.rowLen (i + 1) := s.rowLen_anti (i + 1) r₁ (by omega)
    omega
  have hother_le_c0 : ∀ i, r₁ ≤ i + 1 → other i ≤ c₀ := fun i hi => by
    dsimp only [other, skipTwo]
    rw [if_neg (by omega : ¬ i < r₀), if_neg (by omega : ¬ i + 1 < r₁)]
    exact hafter (i + 2) (by omega)
  -- The four compositions in `Fin (m + n) → ℕ`:
  let γ_s : Fin (m + n) → ℕ := fun i =>
    if i.val = 0 then c₀ else if i.val = 1 then c₁ else if i.val < m then other (i.val - 2) else 0
  let γ_t : Fin (m + n) → ℕ := fun i =>
    if i.val = 0 then c₁ else if i.val = 1 then c₀ else if i.val < m then other (i.val - 2) else 0
  let η_s : Fin (m + n) → ℕ := fun i =>
    if i.val = 0 then c₁ else if i.val + 1 < m then other (i.val - 1) else if i.val = m - 1 then c₀ + 1 else 0
  let η_t : Fin (m + n) → ℕ := fun i =>
    if i.val = 0 then c₀ else if i.val + 1 < m then other (i.val - 1) else if i.val = m - 1 then c₁ + 1 else 0
  let i0 : Fin (m + n) := ⟨0, by omega⟩
  let i1 : Fin (m + n) := ⟨1, by omega⟩
  let im : Fin (m + n) := ⟨m - 1, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  -- 1) `γ_s = γ_t ∘ swap i0 i1`
  have hγ_sw : γ_t ∘ Equiv.swap i0 i1 = γ_s := by
    funext k
    simp only [Function.comp_apply]
    by_cases hk0 : k = i0
    · subst hk0; simp [γ_s, γ_t, i0, i1]
    · by_cases hk1 : k = i1
      · subst hk1; simp [γ_s, γ_t, i0, i1]
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
        have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have h1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        simp [γ_s, γ_t, h0, h1]
  -- 2) `sortToShape η_s = s` and `sortToShape η_t = t`
  let πs_f : Fin (m + n) → Fin (m + n) := fun i =>
    if h0 : i.val = 0 then ⟨r₀, by omega⟩
    else if h1 : i.val + 1 < m then ⟨skipTwo r₀ r₁ (i.val - 1), by have := skipTwo_lt hr hr1_lt_m (by omega : i.val - 1 < m - 2); omega⟩
    else if h2 : i.val = m - 1 then ⟨r₁, by omega⟩
    else i
  have hπs_inj : Function.Injective πs_f := by
    intro a b h
    have hval := congr_arg Fin.val h
    dsimp only [πs_f] at hval
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hval
      split_ifs at hval with hb1 hb2
      · exfalso; exact (skipTwo_ne hr (b.val - 1)).1 (by simpa using hval.symm)
      · exfalso; simp at hval; omega
      · exfalso; simp at hval; omega
    · rw [dif_neg ha0, dif_pos hb0] at hval
      split_ifs at hval with ha1 ha2
      · exfalso; exact (skipTwo_ne hr (a.val - 1)).1 (by simpa using hval)
      · exfalso; simp at hval; omega
      · exfalso; simp at hval; omega
    · rw [dif_neg ha0, dif_neg hb0] at hval
      split_ifs at hval with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1''
      · have heq' : skipTwo r₀ r₁ (a.val - 1) = skipTwo r₀ r₁ (b.val - 1) := by simpa using hval
        have := (skipTwo_strictMono hr).injective heq'
        exact Fin.ext (by omega)
      · exfalso; exact (skipTwo_ne hr (a.val - 1)).2 (by simpa using hval)
      · exfalso; have := skipTwo_lt hr hr1_lt_m (by omega : a.val - 1 < m - 2); simp at hval; omega
      · exfalso; exact (skipTwo_ne hr (b.val - 1)).2 (by simpa using hval.symm)
      · exact Fin.ext (by omega)
      · exfalso; simp at hval; omega
      · exfalso; have := skipTwo_lt hr hr1_lt_m (by omega : b.val - 1 < m - 2); simp at hval; omega
      · exfalso; simp at hval; omega
      · exact Fin.ext (by simpa using hval)
  let πs : Equiv.Perm (Fin (m + n)) := Equiv.ofBijective πs_f (Finite.injective_iff_bijective.mp hπs_inj)
  have hηs_sort : sortToShape (compFinsupp η_s) = s := by
    rw [sortToShape_eq_iff (le_trans hs_card (Nat.le_add_left n m))]
    refine ⟨πs, fun i => ?_⟩
    change η_s i = s.rowLen (πs_f i).val
    dsimp only [η_s, πs_f]
    split_ifs with h1 h2 h3
    · exact hs0.symm
    · rfl
    · exact hs1.symm
    · exact (rowLen_eq_zero_of_ge (by omega)).symm
  let πt : Equiv.Perm (Fin (m + n)) := (Equiv.swap i0 im).trans πs
  have hηt_sort : sortToShape (compFinsupp η_t) = t := by
    rw [sortToShape_eq_iff (le_trans ht_card (Nat.le_add_left n m))]
    refine ⟨πt, fun j => ?_⟩
    change η_t j = t.rowLen (πs_f (Equiv.swap i0 im j)).val
    by_cases hj0 : j = i0
    · subst hj0
      simp only [Equiv.swap_apply_left, η_t, πs_f, i0, im, ↓reduceIte, ↓reduceDIte,
        show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
      exact ht1.symm
    · by_cases hjm : j = im
      · subst hjm
        simp only [Equiv.swap_apply_right, η_t, πs_f, i0, im, ↓reduceIte, ↓reduceDIte,
          show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
        exact ht0.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjm]
        have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hm1 : j.val ≠ m - 1 := fun h => hjm (Fin.ext h)
        dsimp only [η_t, πs_f]
        rw [if_neg h0, dif_neg h0]
        by_cases hlt : j.val + 1 < m
        · rw [if_pos hlt, dif_pos hlt]; exact (hother_t (j.val - 1)).symm
        · rw [if_neg hlt, dif_neg hlt, if_neg hm1, dif_neg hm1]
          exact (rowLen_eq_zero_of_ge (by omega)).symm
  -- 3) `barLamPoly (m + n) γ_t i0 - barLamPoly (m + n) γ_t i1 = h_poly`
  have hxp : barLamPoly (m + n) γ_t i0 - barLamPoly (m + n) γ_t i1 = h_poly := by
    have hkp0 : kPrime (m + n) γ_t i0 = 0 := by
      unfold kPrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; rintro ⟨h, _⟩; have : j.val < 0 := h; omega
    have hkdp0 : kDoublePrime (m + n) γ_t i0 = r₀ := by
      unfold kDoublePrime
      refine (Finset.card_bij (fun (j : Fin (m + n)) _ => j.val - 2) ?_ ?_ ?_).trans (Finset.card_range r₀)
      · intro j hj
        obtain ⟨hgt, hlt⟩ := (Finset.mem_filter.mp hj).2
        have hγ0 : γ_t i0 = c₁ := by simp [γ_t, i0]
        rw [hγ0] at hlt
        have hj0 : j.val ≠ 0 := by have : 0 < j.val := hgt; omega
        have hj1 : j.val ≠ 1 := by intro h; simp [γ_t, h] at hlt; omega
        have hjm : j.val < m := by by_contra hge; simp [γ_t, hj0, hj1, hge] at hlt
        simp only [γ_t, hj0, hj1, hjm, ↓reduceIte] at hlt
        apply Finset.mem_range.mpr
        by_contra hge
        by_cases hmid : j.val - 2 + 1 < r₁
        · have := (hother_mid (j.val - 2) (Nat.le_of_not_lt hge) hmid).2; omega
        · have := hother_le_c0 (j.val - 2) (Nat.le_of_not_lt hmid); omega
      · intro a ha b hb h
        obtain ⟨ha0, hal⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨hb0, hbl⟩ := (Finset.mem_filter.mp hb).2
        have hγ0 : γ_t i0 = c₁ := by simp [γ_t, i0]
        rw [hγ0] at hal hbl
        have ha1 : a.val ≠ 1 := by intro h1; simp [γ_t, h1] at hal; omega
        have hb1 : b.val ≠ 1 := by intro h1; simp [γ_t, h1] at hbl; omega
        have ha_gt : 0 < a.val := ha0; have hb_gt : 0 < b.val := hb0
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨⟨r + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [i0]; omega), ?_⟩, by dsimp; omega⟩
        simp only [γ_t, i0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
          show r + 2 ≠ 1 by omega, show r + 2 < m by omega, Nat.add_sub_cancel]
        exact hother_gt_c1 r hr
    have hkp1 : kPrime (m + n) γ_t i1 = 1 := by
      unfold kPrime
      have hset : Finset.univ.filter (fun j : Fin (m + n) => j < i1 ∧ γ_t i1 ≤ γ_t j) = {i0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, _⟩; exact Fin.ext (by have : j.val < 1 := hj; dsimp [i0]; omega)
        · rintro rfl; exact ⟨Fin.lt_def.mpr (by simp [i0, i1]), by simp [γ_t, i0, i1]; omega⟩
      rw [hset, Finset.card_singleton]
    have hkdp1 : kDoublePrime (m + n) γ_t i1 = r₁ - 1 := by
      unfold kDoublePrime
      refine (Finset.card_bij (fun (j : Fin (m + n)) _ => j.val - 2) ?_ ?_ ?_).trans (Finset.card_range (r₁ - 1))
      · intro j hj
        obtain ⟨hgt, hlt⟩ := (Finset.mem_filter.mp hj).2
        have hγ1 : γ_t i1 = c₀ := by simp [γ_t, i1]
        rw [hγ1] at hlt
        have hj2 : 2 ≤ j.val := by have : 1 < j.val := hgt; omega
        have hjm : j.val < m := by by_contra hge; simp [γ_t, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hge] at hlt
        simp only [γ_t, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hjm, ↓reduceIte] at hlt
        apply Finset.mem_range.mpr
        by_contra hge
        have := hother_le_c0 (j.val - 2) (by omega); omega
      · intro a ha b hb h
        have ha2 : 1 < a.val := (Finset.mem_filter.mp ha).2.1
        have hb2 : 1 < b.val := (Finset.mem_filter.mp hb).2.1
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨⟨r + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [i1]; omega), ?_⟩, by dsimp; omega⟩
        simp only [γ_t, i1, ↓reduceIte, one_ne_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
          show r + 2 ≠ 1 by omega, show r + 2 < m by omega, Nat.add_sub_cancel]
        by_cases hrr0 : r < r₀
        · exact lt_trans hc (hother_gt_c1 r hrr0)
        · exact (hother_mid r (Nat.le_of_not_lt hrr0) (by omega)).1
    unfold barLamPoly
    have hγ0 : γ_t i0 = c₁ := by simp [γ_t, i0]
    have hγ1 : γ_t i1 = c₀ := by simp [γ_t, i1]
    rw [hγ0, hγ1, hkp0, hkdp0, hkp1, hkdp1]
    dsimp only [h_poly]
    have hc_sub : ((c₁ - c₀ : ℕ) : ℚ) = (c₁ : ℚ) - (c₀ : ℚ) := Nat.cast_sub hc.le
    have hr_sub : ((r₁ - r₀ : ℕ) : ℚ) = (r₁ : ℚ) - (r₀ : ℚ) := Nat.cast_sub hr.le
    rw [zero_add, show 1 + (r₁ - 1) = r₁ by omega, hc_sub, hr_sub]
    simp only [map_sub]; ring
  -- 4) `(h_poly + 1) * D_poly (m + n) γ_t = h_poly * D_poly (m + n) γ_s`
  have hD_rel : (h_poly + 1) * D_poly (m + n) γ_t = h_poly * D_poly (m + n) γ_s := by
    -- Boxes with `i ≥ 2`: identical!
    have hbox_ge2 : ∀ (i : Fin (m + n)), 2 ≤ i.val → ∀ j < γ_t i, dBoxPoly (m + n) γ_t i j = dBoxPoly (m + n) γ_s i j := by
      intro i hi j _
      have hγi : γ_t i = γ_s i := by simp [γ_t, γ_s, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
      unfold dBoxPoly armComp legComp
      rw [hγi]
      have hlp : legPrime (m + n) γ_t i j = legPrime (m + n) γ_s i j := by
        unfold legPrime
        refine Finset.card_bij (fun k _ => Equiv.swap i0 i1 k) ?_ (fun _ _ _ _ h => (Equiv.swap i0 i1).injective h) ?_
        · intro k hk
          obtain ⟨hki, h1, h2⟩ := (Finset.mem_filter.mp hk).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · by_cases hk0 : k = i0
            · subst hk0; rw [Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [i1]; omega)
            · by_cases hk1 : k = i1
              · subst hk1; rw [Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by dsimp [i0]; omega)
              · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]; exact hki
          · have hsw : γ_s (Equiv.swap i0 i1 k) = γ_t k := by rw [← hγ_sw]; simp
            rw [hsw]; exact h1
          · have hsw : γ_s (Equiv.swap i0 i1 k) = γ_t k := by rw [← hγ_sw]; simp
            rw [hsw, ← hγi]; exact h2
        · intro k hk
          obtain ⟨hki, h1, h2⟩ := (Finset.mem_filter.mp hk).2
          refine ⟨Equiv.swap i0 i1 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, Equiv.swap_apply_self i0 i1 k⟩
          · by_cases hk0 : k = i0
            · subst hk0; rw [Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [i1]; omega)
            · by_cases hk1 : k = i1
              · subst hk1; rw [Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by dsimp [i0]; omega)
              · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]; exact hki
          · have : γ_t (Equiv.swap i0 i1 k) = γ_s k := congr_fun hγ_sw k
            rwa [this]
          · have : γ_t (Equiv.swap i0 i1 k) = γ_s k := congr_fun hγ_sw k
            rwa [this, hγi]
      have hldp : legDoublePrime (m + n) γ_t i j = legDoublePrime (m + n) γ_s i j := by
        unfold legDoublePrime; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hik, h1, h2⟩
        · have hk2 : 2 ≤ k.val := by have : i.val < k.val := hik; omega
          have hγk : γ_t k = γ_s k := by simp [γ_t, γ_s, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
          exact ⟨hik, hγk ▸ h1, hγk ▸ hγi ▸ h2⟩
        · have hk2 : 2 ≤ k.val := by have : i.val < k.val := hik; omega
          have hγk : γ_t k = γ_s k := by simp [γ_t, γ_s, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
          exact ⟨hik, hγk.symm ▸ h1, hγk.symm ▸ hγi.symm ▸ h2⟩
      rw [hlp, hldp]
    -- Row `c₀`: `(i1, j)` in `γ_t` vs `(i0, j)` in `γ_s` (`j < c₀`)
    have hbox_c0 : ∀ j < c₀, dBoxPoly (m + n) γ_t i1 j = dBoxPoly (m + n) γ_s i0 j := by
      intro j hj
      have hγt1 : γ_t i1 = c₀ := by simp [γ_t, i1]
      have hγs0 : γ_s i0 = c₀ := by simp [γ_s, i0]
      unfold dBoxPoly armComp legComp
      rw [hγt1, hγs0]
      have hlp_t : legPrime (m + n) γ_t i1 j = 0 := by
        unfold legPrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; rintro ⟨hk, _, hlt⟩
        have hk0 : k = i0 := Fin.ext (by have : k.val < 1 := hk; dsimp [i0]; omega)
        subst hk0; simp [γ_t, i0, i1] at hlt; omega
      have hlp_s : legPrime (m + n) γ_s i0 j = 0 := by
        unfold legPrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; rintro ⟨hk, _, _⟩; have : k.val < 0 := hk; omega
      have hldp : legDoublePrime (m + n) γ_t i1 j = legDoublePrime (m + n) γ_s i0 j := by
        unfold legDoublePrime; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hγt1, hγs0]
        constructor
        · rintro ⟨hk, h1, h2⟩
          have hk2 : 2 ≤ k.val := by have : 1 < k.val := hk; omega
          have hγk : γ_t k = γ_s k := by simp [γ_t, γ_s, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
          exact ⟨Fin.lt_def.mpr (by dsimp [i0]; omega), hγk ▸ h1, hγk ▸ h2⟩
        · rintro ⟨hk, h1, h2⟩
          have hk0 : k.val ≠ 0 := by have : 0 < k.val := hk; omega
          have hk1 : k.val ≠ 1 := by intro h; simp [γ_s, h] at h2; omega
          have hγk : γ_t k = γ_s k := by simp [γ_t, γ_s, hk0, hk1]
          exact ⟨Fin.lt_def.mpr (by dsimp [i1]; omega), hγk.symm ▸ h1, hγk.symm ▸ h2⟩
      rw [hlp_t, hlp_s, hldp]
    -- Row `c₁`: `(i0, j)` in `γ_t` vs `(i1, j)` in `γ_s` (`j < c₁`)
    have hleg_c1_t : ∀ j < c₁, legComp (m + n) γ_t i0 j =
        (if j < c₀ then 1 else 0) + (Finset.univ.filter (fun k : Fin (m + n) => 2 ≤ k.val ∧ j < γ_t k ∧ γ_t k ≤ c₁)).card := by
      intro j hj
      have hγt0 : γ_t i0 = c₁ := by simp [γ_t, i0]
      unfold legComp legPrime legDoublePrime
      have hlp0 : (Finset.univ.filter (fun k : Fin (m + n) => k < i0 ∧ j ≤ γ_t k ∧ γ_t k < γ_t i0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; rintro ⟨hk, _, _⟩; have : k.val < 0 := hk; omega
      rw [hlp0, zero_add, hγt0]
      have hsplit : Finset.univ.filter (fun k : Fin (m + n) => i0 < k ∧ j < γ_t k ∧ γ_t k ≤ c₁) =
          (if j < c₀ then {i1} else ∅) ∪ Finset.univ.filter (fun k : Fin (m + n) => 2 ≤ k.val ∧ j < γ_t k ∧ γ_t k ≤ c₁) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hk1 : k = i1
        · subst hk1
          have hnot2 : ¬ 2 ≤ i1.val := by simp [i1]
          have hlt01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
          have hγ1 : γ_t i1 = c₀ := by simp [γ_t, i1]
          split_ifs with hjc <;> simp [hnot2, hlt01, hγ1, hjc, hc.le]
        · have hk1_val : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
          have hnot : k ∉ (if j < c₀ then ({i1} : Finset (Fin (m + n))) else ∅) := by split_ifs <;> simp [hk1]
          simp only [hnot, false_or]
          constructor
          · rintro ⟨hgt, h1, h2⟩; exact ⟨by have : 0 < k.val := hgt; omega, h1, h2⟩
          · rintro ⟨h2, h1, h3⟩; exact ⟨Fin.lt_def.mpr (by dsimp [i0]; omega), h1, h3⟩
      have hdisj : Disjoint (if j < c₀ then ({i1} : Finset (Fin (m + n))) else ∅)
          (Finset.univ.filter (fun k : Fin (m + n) => 2 ≤ k.val ∧ j < γ_t k ∧ γ_t k ≤ c₁)) := by
        split_ifs <;> simp [i1]
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have hleg_c1_s : ∀ j < c₁, legComp (m + n) γ_s i1 j =
        (if j ≤ c₀ then 1 else 0) + (Finset.univ.filter (fun k : Fin (m + n) => 2 ≤ k.val ∧ j < γ_t k ∧ γ_t k ≤ c₁)).card := by
      intro j hj
      have hγs1 : γ_s i1 = c₁ := by simp [γ_s, i1]
      unfold legComp legPrime legDoublePrime
      rw [hγs1]
      have hlp : (Finset.univ.filter (fun k : Fin (m + n) => k < i1 ∧ j ≤ γ_s k ∧ γ_s k < c₁)).card = if j ≤ c₀ then 1 else 0 := by
        have hset : Finset.univ.filter (fun k : Fin (m + n) => k < i1 ∧ j ≤ γ_s k ∧ γ_s k < c₁) =
            if j ≤ c₀ then {i0} else ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hk0 : k = i0
          · subst hk0; split_ifs with h <;> simp [γ_s, i0, i1, h, hc]
          · have hnot : k ∉ (if j ≤ c₀ then ({i0} : Finset (Fin (m + n))) else ∅) := by split_ifs <;> simp [hk0]
            rw [iff_false_right hnot]; rintro ⟨hlt, _, _⟩
            exact hk0 (Fin.ext (by have : k.val < 1 := hlt; dsimp [i0]; omega))
        rw [hset]; split_ifs <;> simp
      have hldp : (Finset.univ.filter (fun k : Fin (m + n) => i1 < k ∧ j < γ_s k ∧ γ_s k ≤ c₁)).card =
          (Finset.univ.filter (fun k : Fin (m + n) => 2 ≤ k.val ∧ j < γ_t k ∧ γ_t k ≤ c₁)).card := by
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hgt, h1, h2⟩
          have hk2 : 2 ≤ k.val := by have : 1 < k.val := hgt; omega
          have hγk : γ_t k = γ_s k := by simp [γ_t, γ_s, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
          exact ⟨hk2, hγk.symm ▸ h1, hγk.symm ▸ h2⟩
        · rintro ⟨hk2, h1, h2⟩
          have hγk : γ_t k = γ_s k := by simp [γ_t, γ_s, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
          exact ⟨Fin.lt_def.mpr (by dsimp [i1]; omega), hγk ▸ h1, hγk ▸ h2⟩
      rw [hlp, hldp]
    have hbox_c1_ne : ∀ j < c₁, j ≠ c₀ → dBoxPoly (m + n) γ_t i0 j = dBoxPoly (m + n) γ_s i1 j := by
      intro j hj hne
      unfold dBoxPoly armComp
      rw [hleg_c1_t j hj, hleg_c1_s j hj]
      have hγt0 : γ_t i0 = c₁ := by simp [γ_t, i0]
      have hγs1 : γ_s i1 = c₁ := by simp [γ_s, i1]
      rw [hγt0, hγs1]
      have hiff : (j < c₀) ↔ (j ≤ c₀) := by omega
      simp [hiff]
    -- At `j = c₀`: `dBoxPoly γ_t i0 c₀ = h_poly` and `dBoxPoly γ_s i1 c₀ = h_poly + 1`!
    have hmid_cnt : (Finset.univ.filter (fun k : Fin (m + n) => 2 ≤ k.val ∧ c₀ < γ_t k ∧ γ_t k ≤ c₁)).card = r₁ - r₀ - 1 := by
      refine (Finset.card_bij (fun (k : Fin (m + n)) _ => k.val - 2 - r₀) ?_ ?_ ?_).trans (Finset.card_range (r₁ - r₀ - 1))
      · intro k hk
        obtain ⟨hk2, hgt, hle⟩ := (Finset.mem_filter.mp hk).2
        have hkm : k.val < m := by by_contra hge; simp [γ_t, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, hge] at hgt
        simp only [γ_t, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, hkm, ↓reduceIte] at hgt hle
        apply Finset.mem_range.mpr
        have hge_r0 : r₀ ≤ k.val - 2 := by
          by_contra hlt; have := hother_gt_c1 (k.val - 2) (Nat.lt_of_not_le hlt); omega
        have hlt_r1 : k.val - 2 + 1 < r₁ := by
          by_contra hge; have := hother_le_c0 (k.val - 2) (Nat.le_of_not_lt hge); omega
        omega
      · intro a ha b hb h
        obtain ⟨ha2, hagt, hale⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨hb2, hbgt, hble⟩ := (Finset.mem_filter.mp hb).2
        have ham : a.val < m := by by_contra hge; simp [γ_t, show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, hge] at hagt
        have hbm : b.val < m := by by_contra hge; simp [γ_t, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, hge] at hbgt
        simp only [γ_t, show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, ham, ↓reduceIte] at hagt hale
        simp only [γ_t, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, hbm, ↓reduceIte] at hbgt hble
        have ha_r0 : r₀ ≤ a.val - 2 := by by_contra hlt; have := hother_gt_c1 (a.val - 2) (Nat.lt_of_not_le hlt); omega
        have hb_r0 : r₀ ≤ b.val - 2 := by by_contra hlt; have := hother_gt_c1 (b.val - 2) (Nat.lt_of_not_le hlt); omega
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨⟨r + r₀ + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩, by dsimp; omega⟩
        simp only [γ_t, show r + r₀ + 2 ≠ 0 by omega, show r + r₀ + 2 ≠ 1 by omega, show r + r₀ + 2 < m by omega,
          ↓reduceIte, show r + r₀ + 2 - 2 = r + r₀ by omega]
        exact hother_mid (r + r₀) (by omega) (by omega)
    have hbox_c0_t : dBoxPoly (m + n) γ_t i0 c₀ = h_poly := by
      unfold dBoxPoly armComp
      rw [hleg_c1_t c₀ hc, if_neg (lt_irrefl c₀), zero_add, hmid_cnt]
      have hγt0 : γ_t i0 = c₁ := by simp [γ_t, i0]
      rw [hγt0]
      dsimp only [h_poly]
      have h1 : c₁ - (c₀ + 1) + 1 = c₁ - c₀ := by omega
      have h2 : r₁ - r₀ - 1 + 1 = r₁ - r₀ := by omega
      rw [h1, h2]
    have hbox_c0_s : dBoxPoly (m + n) γ_s i1 c₀ = h_poly + 1 := by
      unfold dBoxPoly armComp
      rw [hleg_c1_s c₀ hc, if_pos le_rfl, hmid_cnt]
      have hγs1 : γ_s i1 = c₁ := by simp [γ_s, i1]
      rw [hγs1]
      dsimp only [h_poly]
      have h1 : c₁ - (c₀ + 1) + 1 = c₁ - c₀ := by omega
      have h2 : 1 + (r₁ - r₀ - 1) + 1 = (r₁ - r₀) + 1 := by omega
      rw [h1, h2, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
    -- Combine across all `i : Fin (m + n)` and `j < γ i`!
    unfold D_poly
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin (m + n))).erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), ← Finset.mul_prod_erase _ _ hi1_mem]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), ← Finset.mul_prod_erase _ _ hi1_mem]
    have hrest : (∏ i ∈ (Finset.univ.erase i0).erase i1, ∏ j ∈ Finset.range (γ_t i), dBoxPoly (m + n) γ_t i j) =
        ∏ i ∈ (Finset.univ.erase i0).erase i1, ∏ j ∈ Finset.range (γ_s i), dBoxPoly (m + n) γ_s i j := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hge2 : 2 ≤ i.val := by
        have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        omega
      have hγi : γ_t i = γ_s i := by simp [γ_t, γ_s, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
      rw [hγi]
      exact Finset.prod_congr rfl fun j hj => hbox_ge2 i hge2 j (hγi.symm ▸ Finset.mem_range.mp hj)
    have hrow_c0 : (∏ j ∈ Finset.range (γ_t i1), dBoxPoly (m + n) γ_t i1 j) =
        ∏ j ∈ Finset.range (γ_s i0), dBoxPoly (m + n) γ_s i0 j := by
      have h1 : γ_t i1 = c₀ := by simp [γ_t, i1]
      have h2 : γ_s i0 = c₀ := by simp [γ_s, i0]
      rw [h1, h2]
      exact Finset.prod_congr rfl fun j hj => hbox_c0 j (Finset.mem_range.mp hj)
    have hrow_c1 : (h_poly + 1) * (∏ j ∈ Finset.range (γ_t i0), dBoxPoly (m + n) γ_t i0 j) =
        h_poly * (∏ j ∈ Finset.range (γ_s i1), dBoxPoly (m + n) γ_s i1 j) := by
      have h1 : γ_t i0 = c₁ := by simp [γ_t, i0]
      have h2 : γ_s i1 = c₁ := by simp [γ_s, i1]
      rw [h1, h2, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hc),
          ← Finset.mul_prod_erase (Finset.range c₁) (fun j => dBoxPoly (m + n) γ_s i1 j) (Finset.mem_range.mpr hc),
          hbox_c0_t, hbox_c0_s]
      have hother_j : (∏ j ∈ (Finset.range c₁).erase c₀, dBoxPoly (m + n) γ_t i0 j) =
          ∏ j ∈ (Finset.range c₁).erase c₀, dBoxPoly (m + n) γ_s i1 j :=
        Finset.prod_congr rfl fun j hj => hbox_c1_ne j (Finset.mem_range.mp (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
      rw [hother_j]; ring
    rw [hrest, hrow_c0]
    linear_combination (∏ j ∈ Finset.range (γ_s i0), dBoxPoly (m + n) γ_s i0 j) *
      (∏ i ∈ (Finset.univ.erase i0).erase i1, ∏ j ∈ Finset.range (γ_s i), dBoxPoly (m + n) γ_s i j) * hrow_c1
  -- 5) Apply `F_poly_LemA` to deduce `F_poly γ_t - F_poly γ_s = C h_poly * (swapPoly i0 i1 (F_poly γ_s) - F_poly γ_t)`!
  have hγ_diff : F_poly (m + n) γ_t - F_poly (m + n) γ_s =
      MvPolynomial.C h_poly * (swapPoly i0 i1 (F_poly (m + n) γ_s) - F_poly (m + n) γ_t) := by
    have hgt : γ_t ⟨i0.val + 1, by dsimp [i0]; omega⟩ < γ_t i0 := by simp [γ_t, i0, hc]
    have hlem := F_poly_LemA γ_t i0 (by dsimp [i0]; omega) hgt
    have hi1_eq : (⟨i0.val + 1, by dsimp [i0]; omega⟩ : Fin (m + n)) = i1 := Fin.ext (by simp [i0, i1])
    dsimp only at hlem
    rw [hi1_eq, hxp, hγ_sw] at hlem
    have hmul := congr_arg (MvPolynomial.C (h_poly + 1) * ·) hlem
    rw [← mul_assoc, ← map_mul] at hmul
    conv_rhs at hmul => rw [← mul_assoc, ← map_mul, hD_rel]
    have hne_c : (MvPolynomial.C (D_poly (m + n) γ_s * h_poly) : MvPolynomial (Fin (m + n)) (Polynomial ℚ)) ≠ 0 :=
      fun h0 => mul_ne_zero (D_poly_ne_zero (m + n) γ_s) hh_ne (MvPolynomial.C_eq_zero.mp h0)
    have hcanc : MvPolynomial.C (h_poly + 1) * F_poly (m + n) γ_t =
        MvPolynomial.C h_poly * swapPoly i0 i1 (F_poly (m + n) γ_s) + F_poly (m + n) γ_s := by
      apply mul_left_cancel₀ hne_c
      have hL : MvPolynomial.C (D_poly (m + n) γ_s * h_poly) * (MvPolynomial.C (h_poly + 1) * F_poly (m + n) γ_t) =
          MvPolynomial.C ((h_poly + 1) * (D_poly (m + n) γ_s * h_poly)) * F_poly (m + n) γ_t := by
        rw [← mul_assoc, ← map_mul, mul_comm (h_poly + 1)]
      have hR : MvPolynomial.C (D_poly (m + n) γ_s * h_poly) *
            (MvPolynomial.C h_poly * swapPoly i0 i1 (F_poly (m + n) γ_s) + F_poly (m + n) γ_s) =
          MvPolynomial.C (h_poly * D_poly (m + n) γ_s) *
            (MvPolynomial.C h_poly * swapPoly i0 i1 (F_poly (m + n) γ_s) + F_poly (m + n) γ_s) := by
        rw [mul_comm (D_poly (m + n) γ_s) h_poly]
      rw [hL, hR]; exact hmul
    rw [map_add, map_one] at hcanc
    linear_combination hcanc
  -- 6) Step up via `F_poly_rec` to `η_t` and `η_s`, then apply `evalFirstMZero m n`!
  have hηs_last : 0 < η_s im := by
    simp only [η_s, im, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega, ↓reduceIte]; omega
  have hηt_last : 0 < η_t im := by
    simp only [η_t, im, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega, ↓reduceIte]; omega
  have hηs_tail : ∀ i : Fin (m + n), m ≤ i.val → η_s i = 0 := fun i hi => by
    simp [η_s, show i.val ≠ 0 by omega, show ¬ i.val + 1 < m by omega, show i.val ≠ m - 1 by omega]
  have hηt_tail : ∀ i : Fin (m + n), m ≤ i.val → η_t i = 0 := fun i hi => by
    simp [η_t, show i.val ≠ 0 by omega, show ¬ i.val + 1 < m by omega, show i.val ≠ m - 1 by omega]
  have hne_s : ∃ i : Fin (m + n), η_s i ≠ 0 := ⟨im, ne_of_gt hηs_last⟩
  have hne_t : ∃ i : Fin (m + n), η_t i ≠ 0 := ⟨im, ne_of_gt hηt_last⟩
  have hm0_s : lastNonzero η_s hne_s = im := by
    apply le_antisymm
    · by_contra hgt
      have hlt : im.val < (lastNonzero η_s hne_s).val := lt_of_not_ge hgt
      have him_val : im.val = m - 1 := rfl
      have hge : m ≤ (lastNonzero η_s hne_s).val := by omega
      exact lastNonzero_ne_zero η_s hne_s (hηs_tail _ hge)
    · unfold lastNonzero
      have hne' : η_s im ≠ 0 := ne_of_gt hηs_last
      exact Finset.le_max' _ im (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
  have hm0_t : lastNonzero η_t hne_t = im := by
    apply le_antisymm
    · by_contra hgt
      have hlt : im.val < (lastNonzero η_t hne_t).val := lt_of_not_ge hgt
      have him_val : im.val = m - 1 := rfl
      have hge : m ≤ (lastNonzero η_t hne_t).val := by omega
      exact lastNonzero_ne_zero η_t hne_t (hηt_tail _ hge)
    · unfold lastNonzero
      have hne' : η_t im ≠ 0 := ne_of_gt hηt_last
      exact Finset.le_max' _ im (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
  have hls_s : lamStar η_s im = γ_s := by
    funext j; simp only [lamStar, im, γ_s]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, if_pos hj0]; simp [η_s, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
    · rw [if_neg hj0, if_neg hj0]
      by_cases hjm : j.val < m
      · rw [if_pos (by omega : j.val ≤ m - 1), if_pos hjm]
        by_cases hj1 : j.val = 1
        · rw [if_pos hj1]; simp [η_s, hj1]
        · rw [if_neg hj1]; simp [η_s, show j.val - 1 ≠ 0 by omega, show j.val - 1 + 1 < m by omega, show j.val - 1 - 1 = j.val - 2 by omega]
      · rw [if_neg (by omega : ¬ j.val ≤ m - 1), if_neg (by omega : ¬ j.val = 1), if_neg hjm]
  have hls_t : lamStar η_t im = γ_t := by
    funext j; simp only [lamStar, im, γ_t]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, if_pos hj0]; simp [η_t, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
    · rw [if_neg hj0, if_neg hj0]
      by_cases hjm : j.val < m
      · rw [if_pos (by omega : j.val ≤ m - 1), if_pos hjm]
        by_cases hj1 : j.val = 1
        · rw [if_pos hj1]; simp [η_t, hj1]
        · rw [if_neg hj1]; simp [η_t, show j.val - 1 ≠ 0 by omega, show j.val - 1 + 1 < m by omega, show j.val - 1 - 1 = j.val - 2 by omega]
      · rw [if_neg (by omega : ¬ j.val ≤ m - 1), if_neg (by omega : ¬ j.val = 1), if_neg hjm]
  have hd0_diff : barLamPoly (m + n) η_t im - barLamPoly (m + n) η_s im = h_poly := by
    have hkdp_t : kDoublePrime (m + n) η_t im = 0 := by
      unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; rintro ⟨hgt, hlt⟩
      have hjge : m ≤ j.val := by have : m - 1 < j.val := hgt; omega
      rw [hηt_tail j hjge] at hlt; exact Nat.not_lt_zero _ hlt
    have hkdp_s : kDoublePrime (m + n) η_s im = 0 := by
      unfold kDoublePrime; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; rintro ⟨hgt, hlt⟩
      have hjge : m ≤ j.val := by have : m - 1 < j.val := hgt; omega
      rw [hηs_tail j hjge] at hlt; exact Nat.not_lt_zero _ hlt
    have hkp_t : kPrime (m + n) η_t im = r₀ := by
      unfold kPrime
      have hηim : η_t im = c₁ + 1 := by simp [η_t, im, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
      rw [hηim]
      refine (Finset.card_bij (fun (j : Fin (m + n)) _ => j.val - 1) ?_ ?_ ?_).trans (Finset.card_range r₀)
      · intro j hj
        obtain ⟨hjm, hle⟩ := (Finset.mem_filter.mp hj).2
        have hlt_m : j.val + 1 < m := by have : j.val < m - 1 := hjm; omega
        have hj0 : j.val ≠ 0 := by intro h; simp [η_t, h] at hle; omega
        simp only [η_t, hj0, hlt_m, ↓reduceIte] at hle
        apply Finset.mem_range.mpr
        by_contra hge
        by_cases hmid : j.val - 1 + 1 < r₁
        · have := (hother_mid (j.val - 1) (Nat.le_of_not_lt hge) hmid).2; omega
        · have := hother_le_c0 (j.val - 1) (Nat.le_of_not_lt hmid); omega
      · intro a ha b hb h
        have ha0 : a.val ≠ 0 := by intro h0; have := (Finset.mem_filter.mp ha).2.2; simp [η_t, h0] at this; omega
        have hb0 : b.val ≠ 0 := by intro h0; have := (Finset.mem_filter.mp hb).2.2; simp [η_t, h0] at this; omega
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨⟨r + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [im]; omega), ?_⟩, rfl⟩
        simp only [η_t, show r + 1 ≠ 0 by omega, show r + 1 + 1 < m by omega, ↓reduceIte, Nat.add_sub_cancel]
        have := hother_gt_c1 r hr; omega
    have hkp_s : kPrime (m + n) η_s im = r₁ := by
      unfold kPrime
      have hηim : η_s im = c₀ + 1 := by simp [η_s, im, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
      rw [hηim]
      refine (Finset.card_bij (fun (j : Fin (m + n)) _ => j.val) ?_ ?_ ?_).trans (Finset.card_range r₁)
      · intro j hj
        obtain ⟨hjm, hle⟩ := (Finset.mem_filter.mp hj).2
        have hlt_m : j.val + 1 < m := by have : j.val < m - 1 := hjm; omega
        apply Finset.mem_range.mpr
        by_cases hj0 : j.val = 0
        · omega
        · simp only [η_s, hj0, hlt_m, ↓reduceIte] at hle
          by_contra hge
          have := hother_le_c0 (j.val - 1) (by omega); omega
      · intro a _ b _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [im]; omega), ?_⟩, rfl⟩
        by_cases hr0 : r = 0
        · simp [η_s, hr0]; omega
        · simp only [η_s, hr0, show r + 1 < m by omega, ↓reduceIte]
          by_cases hrr0 : r - 1 < r₀
          · have := hother_gt_c1 (r - 1) hrr0; omega
          · have := (hother_mid (r - 1) (Nat.le_of_not_lt hrr0) (by omega)).1; omega
    unfold barLamPoly
    have hηt_im : η_t im = c₁ + 1 := by simp [η_t, im, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
    have hηs_im : η_s im = c₀ + 1 := by simp [η_s, im, show m - 1 ≠ 0 by omega, show ¬ m - 1 + 1 < m by omega]
    rw [hηt_im, hηs_im, hkdp_t, hkdp_s, hkp_t, hkp_s, add_zero, add_zero]
    dsimp only [h_poly]
    have hc_sub : ((c₁ - c₀ : ℕ) : ℚ) = (c₁ : ℚ) - (c₀ : ℚ) := Nat.cast_sub hc.le
    have hr_sub : ((r₁ - r₀ : ℕ) : ℚ) = (r₁ : ℚ) - (r₀ : ℚ) := Nat.cast_sub hr.le
    rw [hc_sub, hr_sub, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    simp only [map_sub, map_add, map_one]; ring
  -- Combine via `F_poly_rec`!
  have hrec_s := F_poly_rec hne_s
  have hrec_t := F_poly_rec hne_t
  rw [hm0_s, hls_s] at hrec_s
  rw [hm0_t, hls_t] at hrec_t
  have hPhi_sub : ∀ (k : Fin (m + n)) (p q : MvPolynomial (Fin (m + n)) (Polynomial ℚ)),
      PhiPoly k p - PhiPoly k q = PhiPoly k (p - q) := fun k p q => by
    unfold PhiPoly; rw [map_sub, mul_sub]
  let q₀ : MvPolynomial (Fin (m + n)) (Polynomial ℚ) := swapPoly i0 i1 (F_poly (m + n) γ_s) - F_poly (m + n) γ_t
  let Q_big : MvPolynomial (Fin (m + n)) (Polynomial ℚ) :=
    PhiPoly im (F_poly (m + n) γ_t) +
    MvPolynomial.C (barLamPoly (m + n) η_s im + Polynomial.C ((im.val + 1 : ℕ) : ℚ)) * PhiPoly im q₀ +
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + n) => im < k), PhiPoly k q₀
  have hη_diff : F_poly (m + n) η_t - F_poly (m + n) η_s = MvPolynomial.C h_poly * Q_big := by
    rw [hrec_t, hrec_s]
    have hsum_diff : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + n) => im < k), PhiPoly k (F_poly (m + n) γ_t)) -
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m + n) => im < k), PhiPoly k (F_poly (m + n) γ_s)) =
        MvPolynomial.C h_poly * ∑ k ∈ Finset.univ.filter (fun k : Fin (m + n) => im < k), PhiPoly k q₀ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hPhi_sub, hγ_diff, PhiPoly_C_mul]
    have hlead_diff :
        MvPolynomial.C (barLamPoly (m + n) η_t im + Polynomial.C ((im.val + 1 : ℕ) : ℚ)) * PhiPoly im (F_poly (m + n) γ_t) -
        MvPolynomial.C (barLamPoly (m + n) η_s im + Polynomial.C ((im.val + 1 : ℕ) : ℚ)) * PhiPoly im (F_poly (m + n) γ_s) =
        MvPolynomial.C h_poly * (PhiPoly im (F_poly (m + n) γ_t) +
          MvPolynomial.C (barLamPoly (m + n) η_s im + Polynomial.C ((im.val + 1 : ℕ) : ℚ)) * PhiPoly im q₀) := by
      have h1 : barLamPoly (m + n) η_t im + Polynomial.C ((im.val + 1 : ℕ) : ℚ) =
          h_poly + (barLamPoly (m + n) η_s im + Polynomial.C ((im.val + 1 : ℕ) : ℚ)) := by
        linear_combination hd0_diff
      rw [h1, map_add]
      have h2 : PhiPoly im (F_poly (m + n) γ_t) - PhiPoly im (F_poly (m + n) γ_s) =
          MvPolynomial.C h_poly * PhiPoly im q₀ := by
        rw [hPhi_sub, hγ_diff, PhiPoly_C_mul]
      linear_combination MvPolynomial.C (barLamPoly (m + n) η_s im + Polynomial.C ((im.val + 1 : ℕ) : ℚ)) * h2
    dsimp only [Q_big]
    linear_combination hlead_diff + hsum_diff
  have hev := congr_arg (evalFirstMZero m n) hη_diff
  rw [map_sub, map_mul, evalFirstMZero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hev
  have hJt := evalFirstMZero_F_poly_eq_J_poly m n η_t hηt_tail (hηt_sort ▸ ht_card)
  have hJs := evalFirstMZero_F_poly_eq_J_poly m n η_s hηs_tail (hηs_sort ▸ hs_card)
  rw [hηt_sort] at hJt; rw [hηs_sort] at hJs
  change evalFirstMZero m n (F_poly (m + n) η_t) - evalFirstMZero m n (F_poly (m + n) η_s) =
      MvPolynomial.C h_poly * evalFirstMZero m n Q_big at hev
  rw [hJt, hJs] at hev
  exact ⟨h_poly, evalFirstMZero m n Q_big, hh_map, hev⟩

/-! ### 5.2 Polynomial Lifting of `pCoords` and `powerPairing` -/

def pCoordsPoly (n d : ℕ) (P : MvPolynomial (Fin n) (Polynomial ℚ)) (μ : YoungDiagram) : Polynomial ℚ :=
  ∑ lam ∈ shapesOfCard d, P.coeff (shapeToFinsupp n lam) * Polynomial.C (pOfM n lam μ)

def powerPairingPoly (n d : ℕ) (P Q : MvPolynomial (Fin n) (Polynomial ℚ)) : Polynomial ℚ :=
  ∑ μ ∈ shapesOfCard d,
    pCoordsPoly n d P μ * pCoordsPoly n d Q μ *
      Polynomial.C (centralizerSize μ : ℚ) * Polynomial.X ^ μ.rowLens.length

lemma pCoordsPoly_C_mul (n d : ℕ) (h : Polynomial ℚ) (P : MvPolynomial (Fin n) (Polynomial ℚ)) (μ : YoungDiagram) :
    pCoordsPoly n d (MvPolynomial.C h * P) μ = h * pCoordsPoly n d P μ := by
  unfold pCoordsPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ => by rw [MvPolynomial.coeff_C_mul, mul_assoc]

lemma powerPairingPoly_C_mul_left (n d : ℕ) (h : Polynomial ℚ) (P Q : MvPolynomial (Fin n) (Polynomial ℚ)) :
    powerPairingPoly n d (MvPolynomial.C h * P) Q = h * powerPairingPoly n d P Q := by
  unfold powerPairingPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => by rw [pCoordsPoly_C_mul]; ring

lemma powerPairingPoly_C_mul_right (n d : ℕ) (h : Polynomial ℚ) (P Q : MvPolynomial (Fin n) (Polynomial ℚ)) :
    powerPairingPoly n d P (MvPolynomial.C h * Q) = h * powerPairingPoly n d P Q := by
  unfold powerPairingPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => by rw [pCoordsPoly_C_mul]; ring

lemma powerPairing_polyToCoeff (n d : ℕ) (P Q : MvPolynomial (Fin n) (Polynomial ℚ)) :
    powerPairing (pCoords n d (polyToCoeff n P)) (pCoords n d (polyToCoeff n Q)) =
      algebraMap (Polynomial ℚ) Coefficient (powerPairingPoly n d P Q) := by
  have hpC : ∀ (R : MvPolynomial (Fin n) (Polynomial ℚ)) (μ : YoungDiagram), μ ∈ shapesOfCard d →
      pCoords n d (polyToCoeff n R) μ = algebraMap (Polynomial ℚ) Coefficient (pCoordsPoly n d R μ) := by
    intro R μ hμ
    rw [pCoords_apply _ (mem_shapesOfCard.mp hμ)]
    unfold pCoordsPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [map_mul]
    have hcoeff : (polyToCoeff n R).coeff (shapeToFinsupp n lam) =
        algebraMap (Polynomial ℚ) Coefficient (R.coeff (shapeToFinsupp n lam)) := by
      unfold polyToCoeff; rw [MvPolynomial.coeff_map]
    have hC : algebraMap (Polynomial ℚ) Coefficient (Polynomial.C (pOfM n lam μ)) =
        algebraMap ℚ Coefficient (pOfM n lam μ) :=
      (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) Coefficient (pOfM n lam μ)).symm
    rw [hcoeff, hC]
  unfold powerPairing powerPairingPoly
  have hsub : (pCoords n d (polyToCoeff n P)).support ⊆ shapesOfCard d := fun μ hμ =>
    mem_shapesOfCard.mpr (pCoords_isHomogeneousOf n d _ μ hμ)
  rw [Finsupp.sum_of_support_subset _ hsub _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [hpC P μ hμ, hpC Q μ hμ]
  simp only [map_mul, map_pow, RatFunc.algebraMap_X, Polynomial.C_eq_natCast, map_natCast]

/-! ### 5.3 Integral Product Expansion `prodCoeff` and Main Theorem `OMA.solution` -/

def prodCoeff (n : ℕ) (a b : YoungDiagram) : ShapeCoefficients :=
  Finsupp.onFinset (shapesOfCard (a.card + b.card))
    (fun c => if c.card = a.card + b.card then
      powerPairing (pCoords n (a.card + b.card) (J_coeff n a * J_coeff n b)) (pCoords n (a.card + b.card) (J_coeff n c)) /
        jackNorm c
      else 0)
    (by intro c hc; rw [mem_shapesOfCard]; by_contra hne; exact hc (if_neg hne))

lemma prodCoeff_apply {n : ℕ} {a b c : YoungDiagram} (hc : c.card = a.card + b.card) :
    prodCoeff n a b c =
      powerPairing (pCoords n (a.card + b.card) (J_coeff n a * J_coeff n b)) (pCoords n (a.card + b.card) (J_coeff n c)) /
        jackNorm c := by
  simp [prodCoeff, hc]

lemma jackNorm_mul_prodCoeff {n : ℕ} {a b c : YoungDiagram} (hc : c.card = a.card + b.card) :
    jackNorm c * prodCoeff n a b c =
      powerPairing (pCoords n (a.card + b.card) (J_coeff n a * J_coeff n b)) (pCoords n (a.card + b.card) (J_coeff n c)) := by
  rw [prodCoeff_apply hc, mul_div_cancel₀ _ (jackNorm_ne_zero c)]

lemma isProductExpansion_prodCoeff {n : ℕ} {a b : YoungDiagram} (hab : a.card + b.card ≤ n) :
    IsProductExpansion (jackTable n) a b (prodCoeff n a b) := by
  let d := a.card + b.card
  have hd : d ≤ n := hab
  have ha : a.card ≤ n := le_trans (Nat.le_add_right _ _) hd
  have hb : b.card ≤ n := le_trans (Nat.le_add_left _ _) hd
  have hhom_g : IsHomogeneousOf (prodCoeff n a b) d := by
    intro c hc; rw [Finsupp.mem_support_iff] at hc
    by_contra hne; exact hc (by simp [prodCoeff, d, hne])
  refine ⟨hhom_g, ?_⟩
  rw [integralJack_jackTable, integralJack_jackTable]
  have hsym : (J_coeff n a * J_coeff n b).IsSymmetric := fun σ => by
    rw [map_mul, J_coeff_isSymmetric ha σ, J_coeff_isSymmetric hb σ]
  have hhom : (J_coeff n a * J_coeff n b).IsHomogeneous d :=
    (J_coeff_isHomogeneous ha).mul (J_coeff_isHomogeneous hb)
  -- Expand `J_coeff n a * J_coeff n b` in the basis `{J_coeff n c | c ∈ shapesOfCard d}`!
  have hspan_m : ∀ μ ∈ shapesOfCard d, ∃ w : YoungDiagram → Coefficient,
      monomialSymmetric n μ = ∑ c ∈ shapesOfCard d, MvPolynomial.C (w c) * J_coeff n c := by
    intro μ hμ
    obtain ⟨w0, hw0⟩ := monomialSymmetric_in_span_of_domMonic hd (jackTable n).monic
      (fun κ hκ => jackTable_monic_dom_exp hd hκ) μ hμ
    refine ⟨fun c => if c = μ ∨ StrictDom c μ then w0 c * (hookProduct c (fun _ => false))⁻¹ else 0, ?_⟩
    rw [hw0, ← Finset.sum_subset (Finset.filter_subset (fun c => c = μ ∨ StrictDom c μ) (shapesOfCard d))]
    · refine Finset.sum_congr rfl fun c hc => ?_
      dsimp only; rw [if_pos (Finset.mem_filter.mp hc).2, map_mul, mul_assoc]; rfl
    · intro c hc hnot
      have : ¬ (c = μ ∨ StrictDom c μ) := fun h => hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
      dsimp only; rw [if_neg this, map_zero, zero_mul]
  have hexp_exists : ∃ w : YoungDiagram → Coefficient,
      J_coeff n a * J_coeff n b = ∑ c ∈ shapesOfCard d, MvPolynomial.C (w c) * J_coeff n c := by
    have hm := eq_sum_monomialSymmetricR hd hsym hhom
    choose wμ hwμ using hspan_m
    refine ⟨fun c => ∑ μ ∈ (shapesOfCard d).attach, ((J_coeff n a * J_coeff n b).coeff (shapeToFinsupp n μ.1)) * wμ μ.1 μ.2 c, ?_⟩
    conv_lhs => rw [hm, ← Finset.sum_attach (shapesOfCard d)]
    trans ∑ μ ∈ (shapesOfCard d).attach, ∑ c ∈ shapesOfCard d,
        MvPolynomial.C (((J_coeff n a * J_coeff n b).coeff (shapeToFinsupp n μ.1)) * wμ μ.1 μ.2 c) * J_coeff n c
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [monomialSymmetricR_eq, hwμ μ.1 μ.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [map_mul, mul_assoc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => by rw [map_sum, Finset.sum_mul]
  obtain ⟨w, hw⟩ := hexp_exists
  -- Identify `w c = prodCoeff n a b c` by taking `powerPairing · (pCoords n d (J_coeff n c))`!
  have hw_eq : ∀ c ∈ shapesOfCard d, w c = prodCoeff n a b c := by
    intro c hc
    have hcd : c.card = d := mem_shapesOfCard.mp hc
    have hpair := congr_arg (fun f : SymmetricPolynomial n => powerPairing (pCoords n d f) (pCoords n d (J_coeff n c))) hw
    have hlin : ∀ (S : Finset YoungDiagram) (g : YoungDiagram → SymmetricPolynomial n),
        powerPairing (pCoords n d (∑ x ∈ S, g x)) (pCoords n d (J_coeff n c)) =
          ∑ x ∈ S, powerPairing (pCoords n d (g x)) (pCoords n d (J_coeff n c)) := by
      intro S g; induction S using Finset.induction_on with
      | empty =>
        have hp0 : pCoords n d (0 : SymmetricPolynomial n) = 0 := by ext x; simp [pCoords]
        simp [hp0, powerPairing]
      | insert x U hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, pCoords_add, powerPairing_add_left, ih]
    rw [hlin, Finset.sum_eq_single c] at hpair
    · rw [pCoords_C_mul, powerPairing_smul_left, ← hcd, J_coeff_powerPairing_self (hcd.le.trans hd)] at hpair
      rw [hcd] at hpair
      rw [prodCoeff_apply hcd, hpair, mul_div_cancel_right₀ _ (jackNorm_ne_zero c)]
    · intro x hx hne
      have hxd : x.card = d := mem_shapesOfCard.mp hx
      rw [pCoords_C_mul, powerPairing_smul_left]
      have horth := J_coeff_orthogonal (hxd.le.trans hd) (hcd.le.trans hd) hne
      rw [hxd, hcd] at horth
      rw [horth, mul_zero]
    · intro hnot; exact absurd hc hnot
  have hsub : (prodCoeff n a b).support ⊆ shapesOfCard d := fun c hc => mem_shapesOfCard.mpr (hhom_g c hc)
  rw [Finsupp.sum_of_support_subset _ hsub _ (by simp), hw]
  refine Finset.sum_congr rfl fun c hc => by rw [hw_eq c hc, integralJack_jackTable]

theorem main_proof : type_of% @OMA.S_arxiv_2605_10608_c2.main := by
  intro n
  refine ⟨jackTable n, prodCoeff n, jackTable_isJackTable n,
      fun a b hab => isProductExpansion_prodCoeff hab, ?_⟩
  intro a b c a' b' c' hc hcn hc' hc'n h hadj
  have ha_le : a.card ≤ n := by omega
  have hb_le : b.card ≤ n := by omega
  have ha'_le : a'.card ≤ n := by omega
  have hb'_le : b'.card ≤ n := by omega
  rw [jackNorm_mul_prodCoeff hc, jackNorm_mul_prodCoeff hc']
  have hJ_poly : ∀ shape : YoungDiagram, J_coeff n shape = polyToCoeff n (J_poly n shape) := fun _ => rfl
  rcases hadj with ⟨hp, rfl, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, rfl, hp⟩
  · -- Case 1: `Pivot a a' h`, `b = b'`, `c = c'`
    have hd_eq : a.card + b.card = a'.card + b.card := hc.symm.trans hc'
    rw [← hd_eq, ← powerPairing_sub_left, ← pCoords_sub, ← sub_mul]
    obtain ⟨h_poly, q₀, hh_map, hdiff⟩ := pivot_J_poly_dvd hp ha_le ha'_le
    have hpoly_sub : J_coeff n a - J_coeff n a' = polyToCoeff n (MvPolynomial.C h_poly * (-q₀)) := by
      have h1 : J_poly n a - J_poly n a' = MvPolynomial.C h_poly * (-q₀) := by linear_combination -hdiff
      rw [hJ_poly a, hJ_poly a', ← map_sub, h1]
    rw [hpoly_sub, hJ_poly b, hJ_poly c, ← map_mul, powerPairing_polyToCoeff,
        mul_assoc, powerPairingPoly_C_mul_left, map_mul, hh_map]
    exact ⟨powerPairingPoly n (a.card + b.card) (-q₀ * J_poly n b) (J_poly n c), rfl⟩
  · -- Case 2: `a = a'`, `Pivot b b' h`, `c = c'`
    have hd_eq : a.card + b.card = a.card + b'.card := hc.symm.trans hc'
    rw [← hd_eq, ← powerPairing_sub_left, ← pCoords_sub, ← mul_sub]
    obtain ⟨h_poly, q₀, hh_map, hdiff⟩ := pivot_J_poly_dvd hp hb_le hb'_le
    have hpoly_sub : J_coeff n b - J_coeff n b' = polyToCoeff n (MvPolynomial.C h_poly * (-q₀)) := by
      have h1 : J_poly n b - J_poly n b' = MvPolynomial.C h_poly * (-q₀) := by linear_combination -hdiff
      rw [hJ_poly b, hJ_poly b', ← map_sub, h1]
    rw [hpoly_sub, hJ_poly a, hJ_poly c, ← map_mul,
        show J_poly n a * (MvPolynomial.C h_poly * (-q₀)) = MvPolynomial.C h_poly * (J_poly n a * (-q₀)) by ring,
        powerPairing_polyToCoeff, powerPairingPoly_C_mul_left, map_mul, hh_map]
    exact ⟨powerPairingPoly n (a.card + b.card) (J_poly n a * (-q₀)) (J_poly n c), rfl⟩
  · -- Case 3: `a = a'`, `b = b'`, `Pivot c c' h`
    rw [← powerPairing_sub_right, ← pCoords_sub]
    obtain ⟨h_poly, q₀, hh_map, hdiff⟩ := pivot_J_poly_dvd hp hcn hc'n
    have hpoly_sub : J_coeff n c - J_coeff n c' = polyToCoeff n (MvPolynomial.C h_poly * (-q₀)) := by
      have h1 : J_poly n c - J_poly n c' = MvPolynomial.C h_poly * (-q₀) := by linear_combination -hdiff
      rw [hJ_poly c, hJ_poly c', ← map_sub, h1]
    rw [hpoly_sub, hJ_poly a, hJ_poly b, ← map_mul, powerPairing_polyToCoeff,
        powerPairingPoly_C_mul_right, map_mul, hh_map]
    exact ⟨powerPairingPoly n (a.card + b.card) (J_poly n a * J_poly n b) (-q₀), rfl⟩

end Section5

end OMA.S_arxiv_2605_10608_c2_Proof

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_10608_c2.main :=
  OMA.S_arxiv_2605_10608_c2_Proof.main_proof
