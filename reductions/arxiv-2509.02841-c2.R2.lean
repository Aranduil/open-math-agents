import OMAStatements.S_arxiv_2509_02841_c2

-- Reduction arxiv-2509.02841-c2.R2 of Toward Lower Bounds for Chromatic Symmetric Functions in the Elementary Basis
-- Credit: @Aranduil
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2509_02841_c2_R2

-- Source: https://arxiv.org/abs/2509.02841v3 (Siegl, in particular Section 5)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b78c8cd3f021a8184971103519b15c09220c9aa0/reductions/arxiv-2509.02841-c2.R1.lean (via LTS Wiki)
-- Credit: @MonMothma1ABY (the R1 lemmas on expansion, symmetry and column colourings below)

/-!
# Saturated cuts at fixed inversion degree

d lists column lengths. A slice allows only colours in an interval I to
change and fixes every exterior colour at its vertex. The inversion count
stays fixed. A cut into L followed by R is saturated here if no colouring
in the slice uses more than the prescribed number of entries in L.

H1 asks for elementary coefficient extraction on these slices. Its first
identity tests the functional against products of elementary functions,
using a subset of colours for each row. The second asks for factorisation
at a saturated cut. In the top L-degree each row must take as many colours
from L as possible.

H2 concerns the remaining intervals. Every proper prefix must be able to
exceed its target, possibly on different colourings. Only internal
matchings are required. No condition is imposed at the two ends of I.

The proof below sums signed weights on rectangles of colourings before
multiplying the estimates. Multiplying signed pointwise inequalities
would lose the direction. Each rectangle is constructed at fixed k,
so the induction does not require coefficientwise convolution in q.
-/

open OMA.S_arxiv_2509_02841_c2 MvPolynomial
open scoped Classical
open Finset

def H1 : Prop :=
  ∀ (n : ℕ) (d : Fin n →₀ ℕ), Antitone d →
  ∃ u : Finset (Fin n) → (Fin n →₀ ℕ) → ℤ,
  (∀ I : Finset (Fin n), ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
    (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ I ∧ (f r).card = b r,
      u I (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
    if ∀ i ∈ I, (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i then 1 else 0) ∧
  ∀ (V : Type) [PartialOrder V] [Fintype V] (e : V ≃ Fin n),
  IsNaturalUnitIntervalOrder e → ∀ k : ℕ,
  let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
  let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let W := fun (J : Finset (Fin n)) (c : X) =>
    ∑ x with c.val x ∈ J, Finsupp.single (c.val x) (1 : ℕ)
  ∀ I : Finset (Fin n), Set.OrdConnected (I : Set (Fin n)) →
  ∀ a : X, let S := univ.filter fun c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
  ∀ j ∈ I, (∃ i ∈ I, j < i) →
  let L := I.filter (· ≤ j)
  let R := I.filter (j < ·)
  (∀ c ∈ S, (∑ i ∈ L, C c i) ≤ ∑ i ∈ L, d i) →
  (∑ c ∈ S, u I (W I c)) = ∑ c ∈ S, u L (W L c) * u R (W R c)

def H2 : Prop :=
  ∀ (n : ℕ) (d : Fin n →₀ ℕ), Antitone d →
  ∀ (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
  ∀ U : (Fin n →₀ ℕ) → ℤ,
  (∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
    (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ I ∧ (f r).card = b r,
      U (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
    if ∀ i ∈ I, (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i then 1 else 0) →
  ∀ (V : Type) [PartialOrder V] [Fintype V] (e : V ≃ Fin n),
  IsNaturalUnitIntervalOrder e → ∀ k : ℕ,
  let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
  let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let W := fun (J : Finset (Fin n)) (c : X) =>
    ∑ x with c.val x ∈ J, Finsupp.single (c.val x) (1 : ℕ)
  ∀ a : X, let S := univ.filter fun c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
  (∀ j ∈ I, (∃ i ∈ I, j < i) →
  let L := I.filter (· ≤ j)
  ∃ c ∈ S, (∑ i ∈ L, d i) < ∑ i ∈ L, C c i) →
  let Good := fun c : X => (∀ i ∈ I, C c i = d i) ∧
    ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
  (∑ c ∈ S, if Good c then (1 : ℤ) else 0) ≤ ∑ c ∈ S, U (W I c)

-- From R1, with the original credit above.
section

variable {V : Type} [PartialOrder V] [Fintype V] {n : ℕ}

omit [PartialOrder V] [Fintype V] in
lemma content_prod (c : V → Fin n) (s : Finset V) :
    (∏ x ∈ s, X (c x) : MvPolynomial (Fin n) (Polynomial ℤ)) =
      monomial (∑ x ∈ s, Finsupp.single (c x) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, add_comm, monomial_add_single,
      pow_one, ih, mul_comm]

lemma content_coeff (e : V ≃ Fin n) (d : Fin n →₀ ℕ) (k : ℕ) :
    (coeff d (chromaticPolynomial e)).coeff k =
      (Nat.card {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧
        (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k} : ℤ) := by
  classical
  rw [chromaticPolynomial, coeff_sum, Polynomial.finsetSum_coeff,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : ∀ x y, Incomparable x y → c x ≠ c y
  · rw [if_pos hp, coeff_C_mul, content_prod, coeff_monomial]
    simp only [eq_true hp, true_and]
    by_cases hc : (∑ x, Finsupp.single (c x) 1) = d
    · simp [hc, Polynomial.coeff_X_pow, eq_comm]
    · simp [hc]
  · simp [hp]

-- A row contributes a squarefree monomial indexed by its subset of colors.
lemma rows_prod {M : Type} [CommMonoid M] (μ : n.Partition) (g : ℕ → M) :
    (μ.parts.map g).prod = ∏ i, g ((μ.parts.sort (· ≥ ·)).get i) := by
  let L := μ.parts.sort (· ≥ ·)
  have hl : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  calc
    _ = (L.map g).prod := by rw [← hl]; rfl
    _ = _ := by
      rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

lemma unit_monomials {ι : Type} (s : Finset ι) (w : ι → Fin n →₀ ℕ) :
    (∏ i ∈ s, monomial (w i) (1 : Polynomial ℤ)) = monomial (∑ i ∈ s, w i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul, one_mul]

lemma elem_content (μ : n.Partition) (d : Fin n →₀ ℕ) :
    coeff d (esymmPart (Fin n) (Polynomial ℤ) μ) =
      (Nat.card {f : Fin (μ.parts.sort (· ≥ ·)).length → Finset (Fin n) //
        (∀ i, (f i).card = (μ.parts.sort (· ≥ ·)).get i) ∧
        (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d} : Polynomial ℤ) := by
  classical
  rw [esymmPart, rows_prod]
  simp only [esymm_eq_sum_monomial]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp only [unit_monomials, coeff_monomial, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext f
  simp [Fintype.mem_piFinset]

lemma elem_coeff_degree (μ : n.Partition) (b : Polynomial ℤ) (d : Fin n →₀ ℕ) (k : ℕ) :
    (coeff d (C b * esymmPart (Fin n) (Polynomial ℤ) μ)).coeff k =
      (Nat.card {f : Fin (μ.parts.sort (· ≥ ·)).length → Finset (Fin n) //
        (∀ i, (f i).card = (μ.parts.sort (· ≥ ·)).get i) ∧
        (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d} : ℤ) * b.coeff k := by
  rw [coeff_C_mul, elem_content, mul_comm, ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul]

-- The first m colors give the unique minimum weight among subsets of size m.
lemma initial_card (n m : ℕ) (h : m ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < m).card = m := by
  by_cases hh : m = n
  · subst m
    simp
  · have hlt : m < n := by omega
    exact (show (Finset.univ.filter fun j : Fin n => j.val < m) =
        Finset.Iio (⟨m, hlt⟩ : Fin n) by ext; simp [Fin.lt_def]) ▸
      Fin.card_Iio (⟨m, hlt⟩ : Fin n)

lemma initial_min (s : Finset (Fin n)) (m : ℕ) (h : s.card = m)
    (hne : s ≠ Finset.univ.filter fun j => j.val < m) :
    (∑ j : Fin n with j.val < m, j.val) < ∑ j ∈ s, j.val := by
  let t := Finset.univ.filter fun j : Fin n => j.val < m
  have ht : t.card = s.card := by
    rw [h]
    apply initial_card
    rw [← h]
    simpa only [Fintype.card_fin] using Finset.card_le_univ s
  have hl : (t \ s).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hn =>
      hne (Finset.eq_of_subset_of_card_le hn ht.ge).symm
  have h1 := Finset.sum_lt_sum_of_nonempty (f := Fin.val) (g := fun _ => m) hl
    (fun j hj => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2)
  have h2 : (∑ _j ∈ s \ t, m) ≤ ∑ j ∈ s \ t, j.val := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hh := (Finset.mem_sdiff.mp hj).2
    simp [t] at hh
    exact hh
  rw [Finset.sum_const, Finset.card_sdiff_comm ht, ← Finset.sum_const] at h1
  have he := h1.trans_le h2
  have ht' := Finset.sum_sdiff (f := Fin.val) (Finset.inter_subset_left (s₁ := t) (s₂ := s))
  have hs' := Finset.sum_sdiff (f := Fin.val) (Finset.inter_subset_right (s₁ := t) (s₂ := s))
  rw [Finset.sdiff_inter_self_left] at ht'
  rw [Finset.sdiff_inter_self_right] at hs'
  change (∑ j ∈ t, j.val) < _
  omega

lemma row_bound (μ : n.Partition) (i : Fin (μ.parts.sort (· ≥ ·)).length) :
    (μ.parts.sort (· ≥ ·)).get i ≤ n := by
  apply Nat.Partition.le_of_mem_parts (p := μ)
  have hi : (μ.parts.sort (· ≥ ·)).get i ∈ (↑(μ.parts.sort (· ≥ ·)) : Multiset ℕ) :=
    List.get_mem _ _
  rwa [Multiset.sort_eq] at hi

lemma row_min_eq (μ : n.Partition)
    (f : Fin (μ.parts.sort (· ≥ ·)).length → Finset (Fin n))
    (hf : ∀ i, (f i).card = (μ.parts.sort (· ≥ ·)).get i)
    (h : Finsupp.weight Fin.val (∑ i, ∑ j ∈ f i, Finsupp.single j 1) ≤
      Finsupp.weight Fin.val (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
        ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)) :
    f = fun i => Finset.univ.filter fun j => j.val < (μ.parts.sort (· ≥ ·)).get i := by
  simp only [map_sum, Finsupp.weight_single, one_smul] at h
  by_contra hne
  refine (not_lt_of_ge h) (Finset.sum_lt_sum ?_ ?_)
  · intro i _
    by_cases hi : f i = Finset.univ.filter fun j => j.val < (μ.parts.sort (· ≥ ·)).get i
    · rw [hi]
    · exact (initial_min _ _ (hf i) hi).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ _, initial_min _ _ (hf i) hi⟩

lemma rows_sum {M : Type} [AddCommMonoid M] (μ : n.Partition) (g : ℕ → M) :
    (μ.parts.map g).sum = ∑ i, g ((μ.parts.sort (· ≥ ·)).get i) := by
  let L := μ.parts.sort (· ≥ ·)
  have hl : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  calc
    _ = (L.map g).sum := by rw [← hl]; rfl
    _ = _ := by
      rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

-- Successive column counts recover the multiplicity of each positive row length.
lemma columns_eval (μ : n.Partition) (j : Fin n) :
    (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ b : Fin n with b.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single b 1) j =
        μ.parts.countP (fun r => j.val < r) := by
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← rows_sum μ (fun r => if j.val < r then 1 else 0)]
  induction μ.parts using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih, add_comm]

lemma parts_recover (s : Multiset ℕ) (j : ℕ) :
    s.countP (fun r => j < r) = s.count (j+1) + s.countP (fun r => j+1 < r) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    split_ifs <;> omega

lemma columns_unique (μ ν : n.Partition)
    (h : ∀ j : Fin n, μ.parts.countP (fun r => j.val < r) =
      ν.parts.countP (fun r => j.val < r)) :
    μ = ν := by
  have hall : ∀ j : ℕ, μ.parts.countP (fun r => j < r) =
      ν.parts.countP (fun r => j < r) := by
    intro j
    by_cases hj : j < n
    · exact h ⟨j,hj⟩
    · have hz (π : n.Partition) : π.parts.countP (fun r => j < r) = 0 :=
        Multiset.countP_eq_zero.mpr fun _ hr =>
          not_lt_of_ge ((Nat.Partition.le_of_mem_parts hr).trans (le_of_not_gt hj))
      rw [hz, hz]
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  rintro (_ | j)
  · have hz (π : n.Partition) : π.parts.count 0 = 0 :=
      Multiset.count_eq_zero.mpr fun h0 => (lt_irrefl 0) (π.parts_pos h0)
    rw [hz, hz]
  · have hh := hall j
    rw [parts_recover, parts_recover ν.parts j, hall (j+1)] at hh
    exact Nat.add_right_cancel hh

-- Weight ties between different shapes cause no off-diagonal entries.
lemma slot_triangular :
    let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
    let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    Nat.card {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
    ∀ μ ν : n.Partition, Finsupp.weight Fin.val (D μ) ≤ Finsupp.weight Fin.val (D ν) →
      B (D μ) ν = if ν = μ then 1 else 0 := by
  classical
  intro D B μ ν h
  let F := fun i : Fin (ν.parts.sort (· ≥ ·)).length =>
    Finset.univ.filter fun j : Fin n => j.val < (ν.parts.sort (· ≥ ·)).get i
  let Q := fun f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) =>
    (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = D μ
  have uniq (f : {f // Q f}) : f.val = F := by
    apply row_min_eq ν _ f.property.1
    rw [f.property.2]
    exact h
  change Nat.card {f // Q f} = _
  split
  next hν =>
    subst μ
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => Subtype.ext ((uniq f).trans
      (uniq g).symm)⟩, ⟨F, fun i => initial_card _ _ (row_bound ν i), rfl⟩⟩
  next hν =>
    by_contra hne
    obtain ⟨⟨f⟩, _⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
    have hh := f.property.2
    rw [uniq f] at hh
    apply hν
    apply columns_unique
    intro j
    rw [← columns_eval, ← columns_eval]
    exact congrArg (fun d : Fin n →₀ ℕ => d j) hh

lemma solve_triangular {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℕ) (B : ι → ι → ℕ) (A : ι → Polynomial ℤ)
    (hB : ∀ i j, r i ≤ r j → B i j = if j = i then 1 else 0) :
    ∃ c : ι → Polynomial ℤ, ∀ i, A i = ∑ j, (B i j : Polynomial ℤ) * c j := by
  classical
  suffices ∀ N : ℕ, ∃ c : ι → Polynomial ℤ, ∀ i, r i < N →
      A i = ∑ j, (B i j : Polynomial ℤ) * c j by
    obtain ⟨c,hc⟩ := this (Finset.univ.sup r + 1)
    exact ⟨c, fun i => hc i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩
  intro N
  induction N with
  | zero => exact ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ N ih =>
    obtain ⟨c,hc⟩ := ih
    let b := fun i => if r i < N then c i else
      A i - ∑ j ∈ Finset.univ.erase i, (B i j : Polynomial ℤ) * c j
    refine ⟨b, fun i hi => ?_⟩
    have ho : (∑ j ∈ Finset.univ.erase i, (B i j : Polynomial ℤ) * b j) =
        ∑ j ∈ Finset.univ.erase i, (B i j : Polynomial ℤ) * c j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hj' : r j < N
      · simp [b,hj']
      · simp [hB i j (by omega), (Finset.mem_erase.mp hj).1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ho]
    by_cases hr : r i < N
    · rw [show b i = c i from if_pos hr, Finset.add_sum_erase _ (fun j => (B i j : Polynomial ℤ) * c j) (Finset.mem_univ i)]
      exact hc i hr
    · simp [b,hr,hB i i le_rfl]

-- Recover a partition from any decreasing content by counting its horizontal slices.
lemma columns_represent (d : Fin n → ℕ) (hs : ∑ j, d j = n) (hd : Antitone d) :
    ∃ μ : n.Partition, ∀ j : Fin n, μ.parts.countP (fun r => j.val < r) = d j := by
  let L := fun i : Fin n => (Finset.univ.filter fun j => i.val < d j).card
  have hbd (j) : d j ≤ n := (Finset.single_le_sum (f := d)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hs
  have hL : (Finset.univ.val.map L).sum = n := by
    rw [Finset.sum_map_val]
    simp only [L, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs
    rw [← Finset.card_filter, initial_card n (d j) (hbd j)]
  refine ⟨Nat.Partition.ofSums n _ hL, fun j => ?_⟩
  simp only [Nat.Partition.ofSums, Multiset.countP_filter, Multiset.countP_map,
    ← Finset.filter_val, Finset.card_val]
  refine Eq.trans (congrArg Finset.card ?_) (initial_card n (d j) (hbd j))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hij,_⟩
    by_contra hn
    have hsub : (Finset.univ.filter fun b => i.val < d b) ⊆ Finset.Iio j := by
      intro b hb
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hj =>
        hn (lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hd hj)))
    exact (not_le_of_gt hij) ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio j))
  · intro hij
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun b => i.val < d b := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans_le (hd (Finset.mem_Iic.mp hb))⟩
    have hlt : j.val + 1 ≤ L i := (Fin.card_Iic j).symm.le.trans (Finset.card_le_card hsub)
    exact ⟨hlt, by omega⟩

lemma degree_repr (d : Fin n →₀ ℕ) (hd : d.degree = n) :
    let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
    ∃ (μ : n.Partition) (σ : Equiv.Perm (Fin n)), d = Finsupp.mapDomain σ (D μ) := by
  intro D
  let g := fun i => OrderDual.toDual (d i)
  let σ := Tuple.sort g
  have ha : Antitone (fun i => d (σ i)) := Tuple.monotone_sort g
  have hs : ∑ i, d (σ i) = n := (Equiv.sum_comp σ d).trans
    ((Finsupp.degree_eq_sum d).symm.trans hd)
  obtain ⟨μ,hμ⟩ := columns_represent _ hs ha
  refine ⟨μ, σ, ?_⟩
  ext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [Finsupp.mapDomain_apply σ.injective]
  exact ((columns_eval μ i).trans (hμ i)).symm

lemma coloring_degree (e : V ≃ Fin n) (d : Fin n →₀ ℕ) (hd : d.degree ≠ n) :
    coeff d (chromaticPolynomial e) = 0 := by
  classical
  rw [chromaticPolynomial,coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hne : (∑ x, Finsupp.single (c x) 1) ≠ d := by
    rintro rfl
    apply hd
    simp [map_sum, Finsupp.degree_single, Fintype.card_congr e]
  split
  · rw [coeff_C_mul, content_prod, coeff_monomial, if_neg hne, mul_zero]
  · exact coeff_zero _

lemma elem_degree (μ : n.Partition) (d : Fin n →₀ ℕ) (hd : d.degree ≠ n) :
    coeff d (esymmPart (Fin n) (Polynomial ℤ) μ) = 0 := by
  classical
  rw [elem_content]
  suffices h : (fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    Nat.card {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}) d μ = 0 from by
    rw [show Nat.card _ = 0 from h, Nat.cast_zero]
  by_contra h
  obtain ⟨⟨f,hf,he⟩,_⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  apply hd
  rw [← he]
  simp only [map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, hf]
  exact (rows_sum μ id).symm.trans (by rw [Multiset.map_id, μ.parts_sum])

-- The canonical equations suffice because every degree n monomial is a permutation of one.
lemma expansion_of_symmetry (e : V ≃ Fin n) (hs : (chromaticPolynomial e).IsSymmetric) :
    ∃ c : n.Partition → Polynomial ℤ, chromaticPolynomial e =
      ∑ μ, C (c μ) * esymmPart (Fin n) (Polynomial ℤ) μ := by
  classical
  let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
  let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    Nat.card {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
  obtain ⟨c,hc⟩ := solve_triangular (fun μ => Finsupp.weight Fin.val (D μ))
    (fun μ ν => B (D μ) ν) (fun μ => coeff (D μ) (chromaticPolynomial e)) slot_triangular
  refine ⟨c, ?_⟩
  ext d : 1
  by_cases hd : d.degree = n
  · obtain ⟨μ,σ,rfl⟩ := degree_repr d hd
    have hsym : (∑ ν, C (c ν) * esymmPart (Fin n) (Polynomial ℤ) ν).IsSymmetric := by
      intro τ
      simp only [map_sum, map_mul, rename_C, esymmPart, rows_prod, map_prod, rename_esymm]
    rw [← hs σ, ← hsym σ, coeff_rename_mapDomain _ σ.injective,
      coeff_rename_mapDomain _ σ.injective, coeff_sum]
    refine (hc μ).trans (Finset.sum_congr rfl fun ν _ => ?_)
    rw [coeff_C_mul, elem_content, mul_comm]
  · rw [coloring_degree e d hd, coeff_sum]
    exact (Finset.sum_eq_zero fun ν _ => by
      rw [coeff_C_mul,elem_degree ν d hd,mul_zero]).symm

-- A strong tableau injects into proper column colorings with no failed gaps.
lemma cell_row {μ : n.Partition} (x : Cells μ) :
    x.val.1 < (μ.parts.sort (· ≥ ·)).length ∧
      x.val.2 < (μ.parts.sort (· ≥ ·)).get ⟨x.val.1, by
        exact (YoungDiagram.mem_ofRowLens.mp
          ((YoungDiagram.mem_cells _).mp x.property)).choose⟩ := by
  obtain ⟨h,h'⟩ := YoungDiagram.mem_ofRowLens.mp ((YoungDiagram.mem_cells _).mp x.property)
  exact ⟨h,h'⟩

lemma cell_bound {μ : n.Partition} (x : Cells μ) : x.val.2 < n :=
  (cell_row x).2.trans_le (row_bound μ _)

omit [Fintype V] in
lemma strict_column {μ : n.Partition} (T : Cells μ ≃ V) (hT : IsStrong T)
    (x y : Cells μ) (hc : x.val.2 = y.val.2) (hr : x.val.1 < y.val.1) :
    T x < T y := by
  suffices ∀ m : ℕ, x.val.1 + 1 ≤ m → ∀ z : Cells μ,
      x.val.2 = z.val.2 → z.val.1 = m → T x < T z from this _ hr y hc rfl
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun z h e => hT.1 x z h e.symm
  | succ i _ ih =>
    intro z hz he
    let w : Cells μ := ⟨(i, z.val.2), (YoungDiagram.mem_cells _).mpr
      ((diagram μ).up_left_mem (show i ≤ z.val.1 by omega) le_rfl
        ((YoungDiagram.mem_cells _).mp z.property))⟩
    exact lt_trans (ih w hz rfl) (hT.1 w z rfl he.symm)

omit [Fintype V] in
lemma columns_determine {μ : n.Partition} (T U : Cells μ ≃ V)
    (ht : IsStrong T) (hu : IsStrong U)
    (h : ∀ v, (T.symm v).val.2 = (U.symm v).val.2) : T = U := by
  ext x
  suffices ∀ m, ∀ z : Cells μ, z.val.1 = m → T z = U z from this _ x rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z hz
    let y := U.symm (T z)
    let w := T.symm (U z)
    have hy : z.val.2 = y.val.2 := by simpa [y] using h (T z)
    have hw : z.val.2 = w.val.2 := by simpa [w] using (h (U z)).symm
    have ey : U y = T z := U.apply_symm_apply _
    have ew : T w = U z := T.apply_symm_apply _
    rcases lt_trichotomy y.val.1 m with h1|h1|h1
    · have hh := ih _ h1 y rfl
      have : y = z := T.injective (hh.trans ey)
      exact ey.symm.trans (congrArg U this)
    · exact ey.symm.trans (congrArg U (Subtype.ext (Prod.ext (h1.trans hz.symm) hy.symm)))
    rcases lt_trichotomy w.val.1 m with h2|h2|h2
    · have hh := ih _ h2 w rfl
      have : w = z := U.injective (hh.symm.trans ew)
      exact (congrArg T this).symm.trans ew
    · exact (congrArg T (show w = z from
        Subtype.ext (Prod.ext (h2.trans hz.symm) hw.symm))).symm.trans ew
    · have h3 := strict_column U hu z y hy (hz.trans_lt h1)
      have h4 := strict_column T ht z w hw (hz.trans_lt h2)
      rw [ey] at h3
      rw [ew] at h4
      exact (lt_asymm h3 h4).elim

omit [PartialOrder V] in
lemma column_content {μ : n.Partition} (T : Cells μ ≃ V)
    (c : V → Fin n) (hc : ∀ v, (c v).val = (T.symm v).val.2) :
    (∑ x, Finsupp.single (c x) 1) = (fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)) μ := by
  classical
  ext j
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.card_filter, ← Finset.card_filter]
  apply Finset.card_bij (fun v _ =>
    ⟨(T.symm v).val.1, (cell_row (T.symm v)).1⟩)
  · intro v hv
    have h := hc v
    rw [(Finset.mem_filter.mp hv).2] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans_lt (cell_row (T.symm v)).2⟩
  · intro x hx y hy he
    apply T.symm.injective
    refine Subtype.ext (Prod.ext (congrArg Fin.val he) ?_)
    rw [← hc, ← hc, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  · intro i hi
    let z : Cells μ := ⟨(i.val, j.val), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_ofRowLens.mpr ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩)⟩
    refine ⟨T z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
    · rw [hc, T.symm_apply_apply]
    · simp [z]

omit [Fintype V] in
lemma column_match {μ : n.Partition} (T : Cells μ ≃ V) (ht : IsStrong T)
    (c : V → Fin n) (hc : ∀ v, (c v).val = (T.symm v).val.2) :
    ∀ j : Fin n, ¬ (fun (c : V → Fin n) (j : Fin n) =>
      ¬ ∃ f : {x // (c x).val = j.val + 1} ↪ {x // (c x).val = j.val},
        ∀ x, Incomparable x.val (f x).val) c j := by
  intro j
  obtain ⟨f,hf⟩ := ht.2.2 j.val
  let a : {x // (c x).val = j.val + 1} → Column μ (j.val+1) :=
    fun x => ⟨T.symm x, (hc x).symm.trans x.property⟩
  let b : Column μ j.val → {x // (c x).val = j.val} :=
    fun x => ⟨T x.val, by rw [hc,T.symm_apply_apply,x.property]⟩
  have ia : Function.Injective a := fun x y h =>
    Subtype.ext (T.symm.injective (congrArg Subtype.val h))
  have ib : Function.Injective b := fun x y h =>
    Subtype.ext (T.injective (congrArg Subtype.val h))
  apply not_not.mpr
  refine ⟨⟨fun x => b (f (a x)), ib.comp (f.injective.comp ia)⟩, fun x => ?_⟩
  have h := hf (a x)
  change Incomparable (T (T.symm x.val)) (T (f (a x)).val) at h
  rw [T.apply_symm_apply] at h
  exact h

omit [Fintype V] in
lemma column_proper {μ : n.Partition} (T : Cells μ ≃ V) (ht : IsStrong T)
    (c : V → Fin n) (hc : ∀ v, (c v).val = (T.symm v).val.2) :
    ∀ x y, Incomparable x y → c x ≠ c y := by
  intro x y h hxy
  have he : (T.symm x).val.2 = (T.symm y).val.2 := by rw [← hc, ← hc, hxy]
  rcases lt_trichotomy (T.symm x).val.1 (T.symm y).val.1 with hh|hh|hh
  · have hx := strict_column T ht _ _ he hh
    rw [T.apply_symm_apply,T.apply_symm_apply] at hx
    exact h.1 hx.le
  · have hx : x = y := T.symm.injective (Subtype.ext (Prod.ext hh he))
    exact h.1 hx.le
  · have hx := strict_column T ht _ _ he.symm hh
    rw [T.apply_symm_apply,T.apply_symm_apply] at hx
    exact h.2 hx.le

lemma tableau_into_matched (e : V ≃ Fin n) (μ : n.Partition) (k : ℕ) :
    let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
    let A := fun d : Fin n →₀ ℕ => {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧
      (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k}
    let bad := fun (c : V → Fin n) (j : Fin n) =>
      ¬ ∃ f : {x // (c x).val = j.val + 1} ↪ {x // (c x).val = j.val},
        ∀ x, Incomparable x.val (f x).val
    Nat.card {T : Cells μ ≃ V // IsStrong T ∧ tableauInv e T = k} ≤
      Nat.card {c : A (D μ) // ∀ j, ¬bad c.val j} := by
  classical
  intro D A bad
  let col := fun (T : Cells μ ≃ V) (v : V) => (⟨(T.symm v).val.2,cell_bound _⟩ : Fin n)
  let F : {T : Cells μ ≃ V // IsStrong T ∧ tableauInv e T = k} →
      {c : A (D μ) // ∀ j, ¬bad c.val j} := fun T =>
    ⟨⟨col T.val, column_proper T.val T.property.1 _ (fun _ => rfl),
      column_content T.val _ (fun _ => rfl), T.property.2⟩,
      column_match T.val T.property.1 _ (fun _ => rfl)⟩
  refine Nat.card_le_card_of_injective F ?_
  intro T U he
  apply Subtype.ext
  refine columns_determine _ _ T.property.1 U.property.1 fun v => ?_
  exact congrArg (fun x : {c : A (D μ) // ∀ j, ¬bad c.val j} => (x.val.val v).val) he

-- Reflect each contiguous path in the induced two-color graph.
lemma order_reflect (s : Finset (Fin n)) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧
      (∀ x ∉ s, f x = x) ∧ (∀ x ∈ s, f x ∈ s) ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → f y < f x := by
  let g := s.orderIsoOfFin rfl
  let r := fun a : s => g (g.symm a).rev
  let f := fun x => if h : x ∈ s then (r ⟨x,h⟩).val else x
  have hfx (x : s) : f x = (r x).val := dif_pos x.property
  refine ⟨f,?_,fun x hx => dif_neg hx,?_,?_⟩
  · intro x
    by_cases hx : x ∈ s
    · change f (f (⟨x,hx⟩ : s)) = x
      rw [hfx,hfx]
      simp [r]
    · simp [f,hx]
  · intro x hx
    rw [show f x = (r ⟨x,hx⟩).val from hfx ⟨x,hx⟩]
    exact (r _).property
  · intro x hx y hy hxy
    rw [show f x = (r ⟨x,hx⟩).val from hfx ⟨x,hx⟩, show f y = (r ⟨y,hy⟩).val from hfx ⟨y,hy⟩]
    exact g.strictMono (Fin.rev_lt_rev.mpr (g.symm.strictMono
      (show (⟨x,hx⟩ : s) < ⟨y,hy⟩ from hxy)))

lemma path_reflect (A : Fin n → Fin n → Prop) (s : Finset (Fin n))
    (ha : ∀ x ∈ s, ∀ y ∈ s, A x y → x < y ∧ ∀ z ∈ s, x < z → z < y → False) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧
      (∀ x ∉ s, f x = x) ∧ (∀ x ∈ s, f x ∈ s) ∧
      ∀ x ∈ s, ∀ y ∈ s, A x y → A (f y) (f x) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hc : ∀ x ∈ s, ∀ y ∈ s, x < y →
        (∀ z ∈ s, x < z → z < y → False) → A x y
    · obtain ⟨f,inv,fix,mem,rev⟩ := order_reflect s
      refine ⟨f,inv,fix,mem,?_⟩
      intro x hx y hy he
      obtain ⟨hlt,hgap⟩ := ha x hx y hy he
      apply hc _ (mem y hy) _ (mem x hx) (rev x hx y hy hlt)
      intro z hz hyz hzx
      apply hgap (f z) (mem z hz)
      · simpa only [inv _] using rev z hz (f x) (mem x hx) hzx
      · simpa only [inv _] using rev (f y) (mem y hy) z hz hyz
    push Not at hc
    obtain ⟨a,ha',b,hb,hab,hgap,hne⟩ := hc
    let l := s.filter (· ≤ a)
    let u := s.filter (a < ·)
    have ls : l ⊆ s := Finset.filter_subset _ _
    have us : u ⊆ s := Finset.filter_subset _ _
    have hl : l ⊂ s := (Finset.ssubset_iff_of_subset ls).mpr
      ⟨b,hb,by simp [l, not_le.mpr hab]⟩
    have hu : u ⊂ s := (Finset.ssubset_iff_of_subset us).mpr
      ⟨a,ha',by simp [u]⟩
    obtain ⟨f, fi, ff, fm, fr⟩ := ih l hl (fun x hx y hy he =>
      let h := ha x (ls hx) y (ls hy) he
      ⟨h.1,fun z hz => h.2 z (ls hz)⟩)
    obtain ⟨g, gi, gf, gm, gr⟩ := ih u hu (fun x hx y hy he =>
      let h := ha x (us hx) y (us hy) he
      ⟨h.1,fun z hz => h.2 z (us hz)⟩)
    let t := fun x => if x ≤ a then f x else g x
    have tl (x) (h : x ∈ l) : t x = f x := if_pos (Finset.mem_filter.mp h).2
    have tu (x) (h : x ∈ u) : t x = g x := if_neg (not_le.mpr (Finset.mem_filter.mp h).2)
    have fix (x) (hx : x ∉ s) : t x = x := by
      simp [t, ff x (fun h => hx (ls h)), gf x (fun h => hx (us h))]
    have cases' (x) (hx : x ∈ s) : x ∈ l ∨ x ∈ u := by
      simp only [l,u,Finset.mem_filter,hx,true_and]
      exact le_or_gt _ _
    refine ⟨t,?_,fix,?_,?_⟩
    · intro x
      by_cases hx : x ∈ s
      · rcases cases' x hx with h|h
        · rw [tl _ h, tl _ (fm _ h),fi x]
        · rw [tu _ h, tu _ (gm _ h),gi x]
      · rw [fix _ hx, fix _ hx]
    · intro x hx
      rcases cases' x hx with h|h
      · rw [tl _ h]; exact ls (fm _ h)
      · rw [tu _ h]; exact us (gm _ h)
    · intro x hx y hy he
      obtain ⟨hxy,hno⟩ := ha x hx y hy he
      by_cases hya : y ≤ a
      · have hxl : x ∈ l := Finset.mem_filter.mpr ⟨hx,hxy.le.trans hya⟩
        have hyl : y ∈ l := Finset.mem_filter.mpr ⟨hy,hya⟩
        rw [tl _ hxl, tl _ hyl]
        exact fr x hxl y hyl he
      by_cases hax : a < x
      · have hxu : x ∈ u := Finset.mem_filter.mpr ⟨hx,hax⟩
        have hyu : y ∈ u := Finset.mem_filter.mpr ⟨hy,hax.trans hxy⟩
        rw [tu _ hxu, tu _ hyu]
        exact gr x hxu y hyu he
      have ex : x = a := le_antisymm (le_of_not_gt hax)
        (le_of_not_gt fun hh => hno a ha' hh (lt_of_not_ge hya))
      subst x
      have ey : y = b := le_antisymm (le_of_not_gt fun hh => hno b hb hab hh)
        (le_of_not_gt fun hh => hgap y hy hxy hh)
      subst y
      exact (hne he).elim

omit [Fintype V] in
lemma between_edges (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    {x z y : V} (hx : e x < e z) (hy : e z < e y) (h : Incomparable x y) :
    Incomparable x z ∧ Incomparable z y := by
  obtain ⟨a,ha,hord⟩ := he
  have hxz := ha hx.le
  have hzy := ha hy.le
  have hb : a (e y) ≤ a (e x) + 1 :=
    le_of_not_gt fun hh => h.1 ((hord x y).mpr hh).le
  have H (u v : V) (huv : e u < e v) (hl : a (e v) ≤ a (e u) + 1) :
      Incomparable u v := by
    have hm := ha huv.le
    have hn : u ≠ v := fun hh => huv.ne (congrArg e hh)
    exact ⟨fun h1 => (not_lt_of_ge hl) ((hord u v).mp (lt_of_le_of_ne h1 hn)),
      fun h1 => by
        have ht := (hord v u).mp (lt_of_le_of_ne h1 (Ne.symm hn))
        linarith⟩
  exact ⟨H x z hx (hzy.trans hb), H z y hy (by linarith)⟩

omit [Fintype V] in
lemma two_color_reversal (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (a b : Fin n) :
    let K := fun (c : V → Fin n) x => c x = a ∨ c x = b
    let E := fun x y => e x < e y ∧ Incomparable x y
    ∃ F : (V → Fin n) → V → V,
      (∀ c d, (∀ x, K c x ↔ K d x) → F c = F d) ∧
      ∀ c, (∀ x y, Incomparable x y → c x ≠ c y) →
        Function.Involutive (F c) ∧ (∀ x, ¬K c x → F c x = x) ∧
        (∀ x, K c x → K c (F c x)) ∧
        ∀ x y, K c x → K c y → E x y → E (F c y) (F c x) := by
  classical
  intro K E
  let A := fun i j => E (e.symm i) (e.symm j)
  let C := fun c => Finset.univ.filter (fun i => K c (e.symm i))
  have H (s : Finset (Fin n)) : ∃ f : Fin n → Fin n,
      (∀ x ∈ s, ∀ y ∈ s, A x y → x < y ∧ ∀ z ∈ s, x < z → z < y → False) →
        Function.Involutive f ∧ (∀ x ∉ s, f x = x) ∧ (∀ x ∈ s, f x ∈ s) ∧
          ∀ x ∈ s, ∀ y ∈ s, A x y → A (f y) (f x) := by
    by_cases hh : ∀ x ∈ s, ∀ y ∈ s, A x y → x < y ∧ ∀ z ∈ s, x < z → z < y → False
    · obtain ⟨f,hf⟩ := path_reflect _ _ hh
      exact ⟨f,fun _ => hf⟩
    · exact ⟨id,fun h' => (hh h').elim⟩
  choose f hf using H
  refine ⟨fun c x => e.symm (f (C c) (e x)),?_,?_⟩
  · intro c d h
    have hcd : C c = C d := by ext; simp [C,h]
    simp only [hcd]
  intro c hc
  have hh : ∀ x ∈ C c, ∀ y ∈ C c, A x y → x < y ∧ ∀ z ∈ C c, x < z → z < y → False := by
    intro x hx y hy hxy
    refine ⟨by simpa using hxy.1, ?_⟩
    intro z hz hxz hzy
    have hz' := between_edges e he (z := e.symm z) (by simpa using hxz)
      (by simpa using hzy) hxy.2
    have h1 := hc _ _ hxy.2
    have h2 := hc _ _ hz'.1
    have h3 := hc _ _ hz'.2
    simp only [C,Finset.mem_filter,K] at hx hy hz
    rcases hx.2 with h|h <;> rcases hy.2 with k|k <;> rcases hz.2 with l|l <;> grind
  obtain ⟨fi,ff,fm,fr⟩ := hf (C c) hh
  have mem (x) : e x ∈ C c ↔ K c x := by simp [C]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    simp only [e.apply_symm_apply,fi _, e.symm_apply_apply]
  · intro x hx
    simp only [ff _ (mt (mem x).mp hx),e.symm_apply_apply]
  · intro x hx
    exact (Finset.mem_filter.mp (fm _ ((mem x).mpr hx))).2
  · intro x y hx hy hxy
    exact fr _ ((mem x).mpr hx) _ ((mem y).mpr hy) (by simpa [A] using hxy)

lemma swap_colorings (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (a b : Fin n) (hab : b.val = a.val + 1) :
    let good := fun c : V → Fin n => ∀ x y, Incomparable x y → c x ≠ c y
    ∃ t : (V → Fin n) → V → Fin n, ∀ c, good c →
      good (t c) ∧ t (t c) = c ∧ coloringInv e c ≤ coloringInv e (t c) ∧
      ∃ σ : Equiv.Perm V, ∀ x, t c x = Equiv.swap a b (c (σ x)) := by
  classical
  intro good
  let K := fun (c : V → Fin n) x => c x = a ∨ c x = b
  let E := fun x y => e x < e y ∧ Incomparable x y
  obtain ⟨F,hF,hrev⟩ := two_color_reversal e he a b
  let t := fun (c : V → Fin n) x => Equiv.swap a b (c (F c x))
  refine ⟨t, fun c hc => ?_⟩
  obtain ⟨fi,ff,fm,fr⟩ := hrev c hc
  have hk (x) : K (t c) x ↔ K c x := by
    by_cases hx : K c x
    · refine iff_of_true ?_ hx
      rcases fm _ hx with h|h <;> simp [K,t,h]
    · have h : t c x = c x := by
        dsimp [t]
        rw [ff x hx]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      simp only [K,h]
  have fix (x) (hx : ¬K c x) : t c x = c x := by
    dsimp [t]
    rw [ff x hx]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
  have order (x y) (hx : ¬K c x ∨ ¬K c y) : t c y < t c x ↔ c y < c x := by
    by_cases px : K c x
    · have py := hx.resolve_left (not_not.mpr px)
      rw [fix _ py]
      have hx' := (hk x).mpr px
      unfold K at px hx' py
      omega
    · rw [fix _ px]
      by_cases py : K c y
      · have hy' := (hk y).mpr py
        unfold K at px hy' py
        omega
      · rw [fix _ py]
  refine ⟨?_,?_,?_,⟨⟨F c,F c,fi,fi⟩,fun _ => rfl⟩⟩
  · have hne (x y) (hxy : E x y) : t c x ≠ t c y := by
      by_cases h : K c x ∧ K c y
      · exact fun heq => hc _ _ (fr _ _ h.1 h.2 hxy).2 ((Equiv.swap a b).injective heq.symm)
      have hor : ¬K c x ∨ ¬K c y := not_and_or.mp h
      rcases lt_or_gt_of_ne (hc x y hxy.2) with h'|h'
      · exact ((order y x hor.symm).mpr h').ne
      · exact ((order x y hor).mpr h').ne'
    intro x y hxy
    rcases lt_trichotomy (e x) (e y) with h|h|h
    · exact hne _ _ ⟨h,hxy⟩
    · exact (hxy.1 (e.injective h).le).elim
    · exact (hne _ _ ⟨h, hxy.2,hxy.1⟩).symm
  · funext x
    change Equiv.swap a b (Equiv.swap a b (c (F c (F (t c) x)))) = c x
    rw [hF (t c) c hk,fi x, Equiv.swap_apply_self]
  · let M := fun p : V × V =>
      if K c p.1 ∧ K c p.2 then (F c p.2,F c p.1) else p
    have mi : Function.Involutive M := by
      rintro ⟨x,y⟩
      by_cases h : K c x ∧ K c y
      · simp only [M, h.1, h.2, and_self, if_true, show K c (F c x) from fm _ h.1,
          show K c (F c y) from fm _ h.2, fi _]
      · simp [M,h]
    let I := fun (d : V → Fin n) (p : V × V) => E p.1 p.2 ∧ d p.2 < d p.1
    have hm (p : V × V) (hp : I c p) : I (t c) (M p) := by
      rcases p with ⟨x,y⟩
      dsimp only [M]
      split
      next h =>
        refine ⟨fr _ _ h.1 h.2 hp.1, ?_⟩
        have hlt : c y < c x := hp.2
        have hy : c y = a := by unfold K at h; omega
        have hx : c x = b := by unfold K at h; omega
        simp only [t,fi _,hx,hy,Equiv.swap_apply_left,Equiv.swap_apply_right]
        omega
      next h => exact ⟨hp.1,(order x y (not_and_or.mp h)).mpr hp.2⟩
    have hh : Nat.card {p // I c p} ≤ Nat.card {p // I (t c) p} :=
      Nat.card_le_card_of_injective (fun p => ⟨M p.val,hm _ p.property⟩)
        (fun _ _ h => Subtype.ext (mi.injective (congrArg Subtype.val h)))
    simpa only [coloringInv,I,E,and_assoc] using hh

lemma adjacent_rename (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (a b : Fin n) (hab : b.val = a.val + 1) :
    rename (Equiv.swap a b) (chromaticPolynomial e) = chromaticPolynomial e := by
  classical
  let good := fun c : V → Fin n => ∀ x y, Incomparable x y → c x ≠ c y
  let val := fun c : V → Fin n =>
    C ((Polynomial.X : Polynomial ℤ)^coloringInv e c) * ∏ x, X (c x)
  have hs : chromaticPolynomial e = ∑ c : {c // good c}, val c.val := by
    unfold chromaticPolynomial
    rw [← Finset.sum_subtype (Finset.univ.filter good)
      (show ∀ x, x ∈ Finset.univ.filter good ↔ good x by simp) val, Finset.sum_filter]
  obtain ⟨t,ht⟩ := swap_colorings e he a b hab
  let u : {c // good c} → {c // good c} :=
    fun c => ⟨t c, (ht c c.property).1⟩
  have hu : Function.Involutive u := fun c => Subtype.ext (ht c c.property).2.1
  rw [hs,map_sum]
  apply Fintype.sum_equiv (⟨u,u,hu,hu⟩ : Equiv.Perm {c // good c})
  intro c
  obtain ⟨hgood,htc,hle,σ,hσ⟩ := ht c c.property
  have hinv : coloringInv e c = coloringInv e (t c) := by
    refine le_antisymm hle ?_
    have hh := (ht _ hgood).2.2.1
    rwa [htc] at hh
  change rename _ (val c) = val (t c)
  simp only [val,map_mul,rename_C,map_prod,rename_X,hinv,hσ]
  exact congrArg (_ * ·) (Equiv.prod_comp σ
    (fun x => (X ((Equiv.swap a b) (c.val x)) : MvPolynomial (Fin n) (Polynomial ℤ)))).symm

lemma chromatic_symmetric (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e) :
    (chromaticPolynomial e).IsSymmetric := by
  intro σ
  cases n with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim _ _
    rw [hσ]
    exact MvPolynomial.rename_id_apply _
  | succ m =>
    have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hmem using Submonoid.closure_induction with
    | mem τ ht =>
      obtain ⟨i,rfl⟩ := ht
      exact adjacent_rename e he _ _ rfl
    | one => exact MvPolynomial.rename_id_apply _
    | mul τ ρ _ _ hτ hρ =>
      change rename (τ ∘ ρ) _ = _
      rw [← rename_rename,hρ,hτ]

end

-- Comparison on independent palettes.
section
variable {X : Type} [Fintype X]

-- It is enough to compare the sums on each equivalence class.
lemma sum_on_classes (E : X → X → Prop) [DecidableRel E] (hE : Equivalence E)
    (f g : X → ℤ)
    (cmp : ∀ a, (∑ x with E a x, f x) ≤ ∑ x with E a x, g x)
    (s : Finset X) (closed : ∀ a ∈ s, ∀ b, E a b → b ∈ s) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    let t := univ.filter (E a)
    have ht : t ⊆ s := fun b hb => closed a ha b (mem_filter.mp hb).2
    have hs : s \ t ⊂ s := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨a,ha,fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hE.refl a⟩)⟩
    rw [← sum_sdiff (f := f) ht, ← sum_sdiff (f := g) ht]
    refine add_le_add (ih _ hs ?_) (cmp a)
    intro x hx y hxy
    refine mem_sdiff.mpr ⟨closed x (mem_sdiff.mp hx).1 y hxy,fun hy => ?_⟩
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,
      hE.trans (mem_filter.mp hy).2 (hE.symm hxy)⟩)

-- Two changes supported on disjoint palettes determine opposite sides of a
-- rectangle. Summing a product over this rectangle separates its factors.
lemma rectangle_sum (L R : X → X → Prop) [DecidableRel L] [DecidableRel R]
    (hl : Equivalence L) (hr : Equivalence R)
    (sep : ∀ x y, L x y → R x y → x = y)
    (mix : ∀ x y z, L x y → R x z → ∃ t, R y t ∧ L z t)
    (f g : X → ℤ) (hf : ∀ x y, R x y → f x = f y) (hg : ∀ x y, L x y → g x = g y)
    (a : X) :
    (∑ t with (∃ y, L a y ∧ R y t), f t * g t) =
      (∑ y with L a y, f y) * ∑ z with R a z, g z := by
  let s := univ.filter (L a)
  let t (y) := univ.filter (R y)
  have he : (univ.filter fun z => ∃ y, L a y ∧ R y z) = s.biUnion t := by
    ext z
    simp [s,t]
  have hd : (s : Set X).PairwiseDisjoint t := by
    intro x hx y hy hn
    refine disjoint_left.mpr fun z hxz hyz => hn ?_
    exact sep x y (hl.trans (hl.symm (mem_filter.mp hx).2) (mem_filter.mp hy).2)
      (hr.trans (mem_filter.mp hxz).2 (hr.symm (mem_filter.mp hyz).2))
  rw [he,sum_biUnion hd,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have h := (mem_filter.mp hy).2
  have ht : (∑ z ∈ t y, g z) = ∑ z ∈ t a, g z := by
    have hx : ∀ z ∈ t y, ∃ w, R a w ∧ L z w :=
      fun z hz => mix y a z (hl.symm h) (mem_filter.mp hz).2
    choose b hb hb' using hx
    refine sum_bij b (fun z hz => mem_filter.mpr ⟨mem_univ _,hb z hz⟩) ?_ ?_ ?_
    · intro z hz w hw hzw
      apply sep
      · exact hl.trans (hb' z hz) (hl.symm (hzw.symm ▸ hb' w hw))
      · exact hr.trans (hr.symm (mem_filter.mp hz).2) (mem_filter.mp hw).2
    · intro w hw
      obtain ⟨z,hz,hwz⟩ := mix a y w h (mem_filter.mp hw).2
      have hm : z ∈ t y := mem_filter.mpr ⟨mem_univ _,hz⟩
      exact ⟨z,hm,sep _ _ (hl.trans (hl.symm (hb' z hm)) (hl.symm hwz))
        (hr.trans (hr.symm (hb z hm)) (mem_filter.mp hw).2)⟩
    · exact fun z hz => hg _ _ (hb' z hz)
  change _ = f y * ∑ z ∈ t a, g z
  rw [← ht,mul_sum]
  exact sum_congr rfl fun z hz => by rw [hf _ _ (mem_filter.mp hz).2]

-- The weights on individual colourings may be signed. Nonnegativity is
-- required only after summing each of the factors over its own class.
lemma rectangle_le (L R : X → X → Prop) [DecidableRel L] [DecidableRel R]
    (hl : Equivalence L) (hr : Equivalence R)
    (sep : ∀ x y, L x y → R x y → x = y)
    (mix : ∀ x y z, L x y → R x z → ∃ t, R y t ∧ L z t)
    (f g F G : X → ℤ)
    (hf : ∀ x y, R x y → f x = f y ∧ F x = F y)
    (hg : ∀ x y, L x y → g x = g y ∧ G x = G y)
    (pl : ∀ x, 0 ≤ f x) (pr : ∀ x, 0 ≤ g x)
    (cl : ∀ x, (∑ y with L x y, f y) ≤ ∑ y with L x y, F y)
    (cr : ∀ x, (∑ y with R x y, g y) ≤ ∑ y with R x y, G y)
    (s : Finset X)
    (cls : ∀ x ∈ s, ∀ y, L x y ∨ R x y → y ∈ s) :
    (∑ x ∈ s, f x * g x) ≤ ∑ x ∈ s, F x * G x := by
  let E := fun x z => ∃ y, L x y ∧ R y z
  have eqv : Equivalence E := by
    refine ⟨fun x => ⟨x,hl.refl _,hr.refl _⟩,?_,?_⟩
    · rintro x z ⟨y,hxy,hyz⟩
      obtain ⟨w,hxw,hzw⟩ := mix y x z (hl.symm hxy) hyz
      exact ⟨w,hzw,hr.symm hxw⟩
    · rintro x z u ⟨y,hxy,hyz⟩ ⟨v,hzv,hvu⟩
      obtain ⟨w,hvw,hyw⟩ := mix z v y hzv (hr.symm hyz)
      exact ⟨w,hl.trans hxy hyw,hr.trans (hr.symm hvw) hvu⟩
  apply sum_on_classes E eqv
  · intro a
    refine (rectangle_sum L R hl hr sep mix f g
      (fun x y h => (hf x y h).1) (fun x y h => (hg x y h).1) a).trans_le ?_
    refine le_trans ?_ (rectangle_sum L R hl hr sep mix F G
      (fun x y h => (hf x y h).2) (fun x y h => (hg x y h).2) a).symm.le
    exact mul_le_mul (cl a) (cr a) (sum_nonneg fun x _ => pr x)
      ((sum_nonneg fun x _ => pl x).trans (cl a))
  · rintro x hx z ⟨y,hxy,hyz⟩
    exact cls y (cls x hx y (.inl hxy)) z (.inr hyz)
end

section
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]

-- The equivalence relation fixes all colours outside J, point by point.
omit [PartialOrder V] [Fintype V] in
lemma same_equiv {X : Type} (paint : X → V → Fin n) (J : Finset (Fin n)) :
    Equivalence (fun a c => ∀ x, paint a x = paint c x ∨
      (paint a x ∈ J ∧ paint c x ∈ J)) := by
  refine ⟨fun _ _ => Or.inl rfl,?_,?_⟩
  · intro x y h v
    exact (h v).imp Eq.symm And.symm
  · intro x y z h k v
    rcases h v with e|⟨hx,hy⟩
    · rw [e]; exact k v
    rcases k v with e|⟨_,hz⟩
    · exact .inr ⟨hx,e ▸ hy⟩
    exact .inr ⟨hx,hz⟩

lemma inv_sum (e : V ≃ Fin n) (c : V → Fin n) :
    coloringInv e c =
      ∑ p : V × V, if e p.1 < e p.2 ∧ Incomparable p.1 p.2 ∧ c p.2 < c p.1
        then 1 else 0 := by
  rw [coloringInv, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]

-- Combine a change on the left with a change on the right. Edges between
-- the two palettes always see the same order, in both directions.
lemma mix_colours (e : V ≃ Fin n) (k : ℕ) (L R : Finset (Fin n))
    (lr : ∀ i ∈ L, ∀ j ∈ R, i < j) :
    let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
    let rel := fun J : Finset (Fin n) => fun a c : X =>
      ∀ x, a.val x = c.val x ∨ (a.val x ∈ J ∧ c.val x ∈ J)
    ∀ a b c, rel L a b → rel R a c → ∃ t, rel R b t ∧ rel L c t := by
  intro X rel a b c ab ac
  let d := fun v => if a.val v ∈ L then b.val v else c.val v
  have side (v : V) :
      (d v = b.val v ∧ a.val v = c.val v ∧ a.val v ∈ L ∧ b.val v ∈ L) ∨
      (d v = c.val v ∧ a.val v = b.val v ∧
        (a.val v = c.val v ∨ (a.val v ∈ R ∧ c.val v ∈ R))) := by
    by_cases h : a.val v ∈ L
    · have h' := (ac v).resolve_right (fun hr => (lt_irrefl _) (lr _ h _ hr.1))
      exact .inl ⟨if_pos h,h',h,(ab v).elim (fun eq => eq ▸ h) And.right⟩
    · exact .inr ⟨if_neg h,(ab v).resolve_right (fun hl => h hl.1),ac v⟩
  have order (x y : V) :
      ((d x < d y ↔ b.val x < b.val y) ∧ (a.val x < a.val y ↔ c.val x < c.val y)) ∨
      ((d x < d y ↔ c.val x < c.val y) ∧ (a.val x < a.val y ↔ b.val x < b.val y)) := by
    rcases side x with ⟨hx,ax,lx,bx⟩|⟨hx,ax,rx⟩ <;>
      rcases side y with ⟨hy,ay,ly,by'⟩|⟨hy,ay,ry⟩
    · left; rw [hx,hy,ax,ay]; simp
    · left
      rcases ry with h|⟨r,s⟩
      · rw [hx,hy,← ax,← h,← ay]; simp
      · rw [hx,hy,← ax,← ay]
        exact ⟨iff_of_true (lr _ bx _ s) (lr _ bx _ r),iff_of_true (lr _ lx _ r) (lr _ lx _ s)⟩
    · left
      rcases rx with h|⟨r,s⟩
      · rw [hx,hy,← ay,← h,← ax]; simp
      · rw [hx,hy,← ay,← ax]
        exact ⟨iff_of_false (lr _ by' _ s).not_gt (lr _ by' _ r).not_gt,
          iff_of_false (lr _ ly _ r).not_gt (lr _ ly _ s).not_gt⟩
    · right; rw [hx,hy,ax,ay]; simp
  have proper (x y) (h : Incomparable x y) : d x ≠ d y := by
    by_contra he
    have ne (v w) (eq : d v = d w) :
        (¬b.val v < b.val w ∧ (a.val v < a.val w ↔ c.val v < c.val w)) ∨
        (¬c.val v < c.val w ∧ (a.val v < a.val w ↔ b.val v < b.val w)) := by
      simpa only [eq,lt_self_iff_false,false_iff] using order v w
    have ha := a.property.1 x y h
    have hb := b.property.1 x y h
    have hc := c.property.1 x y h
    have h1 := ne x y he
    have h2 := ne y x he.symm
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  have inv : coloringInv e d + coloringInv e a.val =
      coloringInv e b.val + coloringInv e c.val := by
    simp only [inv_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rcases order p.2 p.1 with h|h
    · simp only [h.1,h.2]
    · simp only [h.1,h.2,add_comm]
  rw [a.property.2,b.property.2,c.property.2] at inv
  refine ⟨⟨d,proper,Nat.add_right_cancel inv⟩,?_,?_⟩
  · intro v
    change b.val v = d v ∨ (b.val v ∈ R ∧ d v ∈ R)
    rcases side v with h|⟨h,h',r⟩
    · exact .inl h.1.symm
    rw [h,← h']
    exact r
  · intro v
    change c.val v = d v ∨ (c.val v ∈ L ∧ d v ∈ L)
    rcases side v with ⟨h,h',l⟩|h
    · rw [h,← h']; exact .inr l
    exact .inl h.1.symm

-- Local content and every internal matching test ignore changes on K.
lemma ignore_other (d : Fin n →₀ ℕ) (J K : Finset (Fin n)) (dj : Disjoint J K)
    (a b : V → Fin n) (ab : ∀ x, a x = b x ∨ (a x ∈ K ∧ b x ∈ K)) :
    let good := fun c : V → Fin n =>
      (∀ i ∈ J, (∑ x, Finsupp.single (c x) (1 : ℕ)) i = d i) ∧
      ∀ i ∈ J, ∀ j ∈ J, i.val + 1 = j.val →
        ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, Incomparable x.val (f x).val
    (good a ↔ good b) ∧
    (∑ x with a x ∈ J, Finsupp.single (a x) (1 : ℕ)) =
    ∑ x with b x ∈ J, Finsupp.single (b x) (1 : ℕ) := by
  intro good
  have eq (i) (hi : i ∈ J) : (fun x => a x = i) = (fun x => b x = i) := by
    funext x
    rcases ab x with h|⟨ha,hb⟩
    · rw [h]
    have h := disjoint_left.mp dj hi
    exact propext (iff_of_false (fun he => h (he ▸ ha)) (fun he => h (he ▸ hb)))
  have count (i) (hi : i ∈ J) :
      (∑ x, Finsupp.single (a x) (1 : ℕ)) i = (∑ x, Finsupp.single (b x) (1 : ℕ)) i := by
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
    apply sum_congr rfl
    intro x _
    simp only [show (a x = i) = (b x = i) from congrFun (eq i hi) x]
  constructor
  · unfold good
    apply and_congr
    · exact forall_congr' fun i => forall_congr' fun hi => by rw [count i hi]
    refine forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => ?_
    rw [eq j hj,eq i hi]
  · rw [sum_filter,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rcases ab x with h|⟨ha,hb⟩
    · simp [h]
    simp [disjoint_right.mp dj ha,disjoint_right.mp dj hb]

omit [PartialOrder V] [Fintype V] in
lemma halves_connected (I : Finset (Fin n)) (h : Set.OrdConnected (I : Set (Fin n)))
    (j : Fin n) :
    Set.OrdConnected (↑(I.filter (· ≤ j)) : Set (Fin n)) ∧
    Set.OrdConnected (↑(I.filter (j < ·)) : Set (Fin n)) := by
  constructor
  · constructor
    intro x hx y hy z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.out h1 h3 hz,le_trans hz.2 h4⟩
  · constructor
    intro x hx y hy z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.out h1 h3 hz,lt_of_lt_of_le h2 hz.1⟩

end

section
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]

-- Peel apart any cut that cannot exceed the prescribed prefix. The two
-- smaller estimates apply with every exterior colour fixed individually.
lemma all_intervals (prim : H2) (d : Fin n →₀ ℕ) (hd : Antitone d)
    (u : Finset (Fin n) → (Fin n →₀ ℕ) → ℤ)
    (norm : ∀ I : Finset (Fin n), ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
    (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ I ∧ (f r).card = b r,
      u I (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
    if ∀ i ∈ I, (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i then 1 else 0)
    (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e) (k : ℕ) :
  let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
  let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let W := fun (J : Finset (Fin n)) (c : X) =>
    ∑ x with c.val x ∈ J, Finsupp.single (c.val x) (1 : ℕ)
  let Good := fun (I : Finset (Fin n)) (c : X) => (∀ i ∈ I, C c i = d i) ∧
    ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
  (∀ I : Finset (Fin n), Set.OrdConnected (I : Set (Fin n)) →
  ∀ a : X, let S := univ.filter fun c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
  ∀ j ∈ I, (∃ i ∈ I, j < i) →
  let L := I.filter (· ≤ j)
  let R := I.filter (j < ·)
  (∀ c ∈ S, (∑ i ∈ L, C c i) ≤ ∑ i ∈ L, d i) →
  (∑ c ∈ S, u I (W I c)) = ∑ c ∈ S, u L (W L c) * u R (W R c)) →
  ∀ I : Finset (Fin n), Set.OrdConnected (I : Set (Fin n)) →
    ∀ a : X, let S := univ.filter fun c : X =>
      ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
    (∑ c ∈ S, if Good I c then (1 : ℤ) else 0) ≤ ∑ c ∈ S, u I (W I c) := by

  intro X C W Good split I
  let rel := fun J : Finset (Fin n) => fun a c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ J ∧ c.val x ∈ J)
  let G := fun J c => if Good J c then (1 : ℤ) else 0
  let F := fun J c => u J (W J c)
  have eqv (J) : Equivalence (rel J) := same_equiv (fun c : X => c.val) J
  have inv (J K) (hj : Disjoint J K) (x y : X) (h : rel K x y) :
      G J x = G J y ∧ F J x = F J y := by
    obtain ⟨hg,hw⟩ := ignore_other d J K hj x.val y.val h
    change Good J x ↔ Good J y at hg
    exact ⟨by simp only [G,hg],congrArg (u J) hw⟩
  have restrict {J I} (h : J ⊆ I) (x : X) (hs : Good I x) : Good J x :=
    ⟨fun i hi => hs.1 i (h hi),fun i hi j hj => hs.2 i (h hi) j (h hj)⟩
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hI a S
    by_cases active : ∀ j ∈ I, (∃ i ∈ I, j < i) →
        ∃ c ∈ S, (∑ i ∈ I.filter (· ≤ j), d i) < ∑ i ∈ I.filter (· ≤ j), C c i
    · exact prim n d hd I hI (u I) (norm I) V e he k a active
    push Not at active
    obtain ⟨j,hj,more,cut⟩ := active
    let L := I.filter (· ≤ j)
    let R := I.filter (j < ·)
    have lsub : L ⊆ I := filter_subset _ _
    have rsub : R ⊆ I := filter_subset _ _
    have sl : L ⊂ I := by
      obtain ⟨i,hi,hlt⟩ := more
      exact ssubset_iff_of_subset lsub |>.mpr ⟨i,hi,fun h => hlt.not_ge (mem_filter.mp h).2⟩
    have sr : R ⊂ I := ssubset_iff_of_subset rsub |>.mpr
      ⟨j,hj,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩
    have lr (i) (hi : i ∈ L) (v) (hv : v ∈ R) : i < v :=
      lt_of_le_of_lt (mem_filter.mp hi).2 (mem_filter.mp hv).2
    have dj : Disjoint L R := disjoint_left.mpr fun i hi hi' => (lt_irrefl _) (lr i hi i hi')
    have separate (x y : X) (h : rel L x y) (h' : rel R x y) : x = y := by
      apply Subtype.ext
      funext v
      exact (h v).elim id (fun hl => (h' v).resolve_right
        (fun hr => disjoint_left.mp dj hl.1 hr.1))
    have closed (x) (hx : x ∈ S) (y) (hy : rel L x y ∨ rel R x y) : y ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,(eqv I).trans (mem_filter.mp hx).2 ?_⟩
      intro v
      rcases hy with hl|hr
      · exact (hl v).imp_right fun h => ⟨lsub h.1,lsub h.2⟩
      exact (hr v).imp_right fun h => ⟨rsub h.1,rsub h.2⟩
    have nonneg (J) (x) : 0 ≤ G J x := by unfold G; split <;> simp
    rw [split I hI a j hj more cut]
    obtain ⟨hL,hR⟩ := halves_connected I hI j
    refine le_trans ?_ (rectangle_le (rel L) (rel R) (eqv L) (eqv R) separate
      (mix_colours e k L R lr) (G L) (G R) (F L) (F R)
      (inv L R dj) (inv R L dj.symm) (nonneg L) (nonneg R)
      (ih L sl hL) (ih R sr hR) S closed)
    refine sum_le_sum fun x _ => ?_
    by_cases hx : Good I x
    · simp [G,hx,restrict lsub x hx,restrict rsub x hx]
    rw [if_neg hx]
    exact mul_nonneg (nonneg _ _) (nonneg _ _)
end

section
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]

-- Equality at every content gives equality against an arbitrary integer
-- weight, by summing only over the finite union of the relevant images.
lemma integrate_histogram {A D ι : Type} [Fintype A] [Fintype ι]
    (B : ι → Type) [∀ i, Fintype (B i)]
    (a : A → D) (b : ∀ i, B i → D) (c : ι → ℤ) (u : D → ℤ)
    (h : ∀ d, (Nat.card {x // a x = d} : ℤ) =
      ∑ i, (Nat.card {x // b i x = d} : ℤ) * c i) :
    (∑ x, u (a x)) = ∑ i, (∑ x, u (b i x)) * c i := by
  let s := univ.image a ∪ univ.biUnion (fun i => univ.image (b i))
  have fiber {X : Type} [Fintype X] (g : X → D) (hg : ∀ x, g x ∈ s) :
      (∑ x, u (g x)) = ∑ d ∈ s, u d * (Nat.card {x // g x = d} : ℤ) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
      Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq, if_pos (hg x)]
  rw [fiber a (fun x => mem_union_left _ (mem_image_of_mem a (mem_univ _)))]
  simp_rw [h,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi (x) : b i x ∈ s := mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ x)⟩)
  rw [fiber (b i) hi,sum_mul]

lemma counts_of_rows (μ : n.Partition) (i : Fin n) :
    (univ.filter fun r : Fin (μ.parts.sort (· ≥ ·)).length =>
      i.val < (μ.parts.sort (· ≥ ·)).get r).card =
    μ.parts.countP (fun l => i.val < l) := by
  rw [← columns_eval μ i]
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,sum_ite_eq',
    mem_filter,mem_univ,true_and,card_filter]

lemma row_test (μ ν : n.Partition) (U : (Fin n →₀ ℕ) → ℤ)
    (h : ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ (univ : Finset (Fin n)).card) →
      (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ univ ∧ (f r).card = b r,
        U (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
      if ∀ i ∈ (univ : Finset (Fin n)),
        (univ.filter fun r => (univ.filter (· < i)).card < b r).card =
          μ.parts.countP (fun l => i.val < l) then 1 else 0) :
    (∑ f : {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
        ∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i},
        U (∑ r, ∑ i ∈ f.val r, Finsupp.single i 1)) =
      if ν = μ then 1 else 0 := by
  have hh := h _ (ν.parts.sort (· ≥ ·)).get
    (fun r => by rw [card_univ,Fintype.card_fin]; exact row_bound ν r)
  have size (i : Fin n) : (univ.filter (· < i)).card = i.val := by
    rw [show (univ.filter (· < i)) = Finset.Iio i by ext; simp,Fin.card_Iio]
  have iffν : (∀ i : Fin n, ν.parts.countP (fun l => i.val < l) =
      μ.parts.countP (fun l => i.val < l)) ↔ ν = μ :=
    ⟨columns_unique ν μ,by rintro rfl i; rfl⟩
  simp only [subset_univ,true_and,mem_univ,forall_const,size,counts_of_rows,iffν] at hh
  rw [← hh]
  symm
  exact sum_subtype _ (by intro x; simp) _

lemma read_weight (e : V ≃ Fin n) (k : ℕ) (μ : n.Partition)
    (c : n.Partition → Polynomial ℤ) (hc : chromaticPolynomial e =
      ∑ ν, MvPolynomial.C (c ν) * MvPolynomial.esymmPart _ (Polynomial ℤ) ν)
    (U : (Fin n →₀ ℕ) → ℤ)
    (h : ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ (univ : Finset (Fin n)).card) →
      (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ univ ∧ (f r).card = b r,
        U (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
      if ∀ i ∈ (univ : Finset (Fin n)),
        (univ.filter (fun r => (univ.filter (· < i)).card < b r)).card =
          μ.parts.countP (fun l => i.val < l) then 1 else 0) :
    (∑ x : {x : V → Fin n // (∀ i j, Incomparable i j → x i ≠ x j) ∧ coloringInv e x = k},
      U (∑ v, Finsupp.single (x.val v) 1)) = (c μ).coeff k := by
  let X := {x : V → Fin n // (∀ i j, Incomparable i j → x i ≠ x j) ∧ coloringInv e x = k}
  let B := fun ν : n.Partition => {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
        ∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i}
  let a := fun x : X => ∑ v, Finsupp.single (x.val v) (1 : ℕ)
  let b := fun (ν : n.Partition) (f : B ν) => ∑ r, ∑ i ∈ f.val r, Finsupp.single i (1 : ℕ)
  have hist (d : Fin n →₀ ℕ) : (Nat.card {x // a x = d} : ℤ) =
      ∑ ν, (Nat.card {x // b ν x = d} : ℤ) * (c ν).coeff k := by
    have ax : (Nat.card {x // a x = d} : ℤ) =
        (MvPolynomial.coeff d (chromaticPolynomial e)).coeff k := by
      rw [content_coeff]
      congr 1
      refine Nat.card_congr ⟨fun x => ⟨x.val.val,x.val.property.1,x.property,x.val.property.2⟩,
        fun x => ⟨⟨x.val,x.property.1,x.property.2.2⟩,x.property.2.1⟩,?_,?_⟩ <;> intro x <;> rfl
    rw [ax,hc,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro ν _
    rw [elem_coeff_degree]
    congr 2
    refine Nat.card_congr ⟨fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,
      fun f => ⟨f.val.val,f.val.property,f.property⟩,?_,?_⟩ <;> intro x <;> rfl
  refine (integrate_histogram B a b (fun ν => (c ν).coeff k) U hist).trans ?_
  have test (ν) : (∑ x, U (b ν x)) = if ν = μ then 1 else 0 := row_test μ ν U h
  simp [test]

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_02841_c2.main := by
  intro algebra prim V _ _ n e he
  obtain ⟨c,hc⟩ := expansion_of_symmetry e (chromatic_symmetric e he)
  refine ⟨c,hc,?_⟩
  intro μ k
  let d := fun i : Fin n => μ.parts.countP (fun l => i.val < l)
  let D := ∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
    ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j (1 : ℕ)
  have heq (i) : D i = d i := columns_eval μ i
  have hd : Antitone D := by
    intro i j hij
    rw [heq,heq]
    unfold d
    rw [← counts_of_rows,← counts_of_rows]
    apply card_le_card
    exact fun r hr => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt hij (mem_filter.mp hr).2⟩
  obtain ⟨u,norm,split⟩ := algebra n D hd
  let X := {x : V → Fin n // (∀ i j, Incomparable i j → x i ≠ x j) ∧ coloringInv e x = k}
  let C := fun (x : X) => ∑ v, Finsupp.single (x.val v) (1 : ℕ)
  let Good := fun x : X => (∀ i ∈ (univ : Finset (Fin n)), C x i = D i) ∧
    ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)), i.val + 1 = j.val →
      ∃ f : {v // x.val v = j} ↪ {v // x.val v = i}, ∀ v, Incomparable v.val (f v).val
  have read : (∑ x : X, u univ (C x)) = (c μ).coeff k := by
    refine read_weight e k μ c hc (u univ) ?_
    simpa only [heq,d] using norm univ
  have estimate : (∑ x, if Good x then (1 : ℤ) else 0) ≤ ∑ x, u univ (C x) := by
    by_cases h : IsEmpty X
    · simp
    let a : X := Classical.choice (not_isEmpty_iff.mp h)
    have hh := all_intervals prim D hd u norm e he k (split V e he k) univ
      (by rw [coe_univ]; exact Set.ordConnected_univ) a
    simpa only [mem_univ,and_self,or_true,implies_true,
      filter_true,Good,C] using hh
  refine le_trans ?_ (estimate.trans_eq read)
  rw [sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  apply Nat.cast_le.mpr
  refine le_trans (tableau_into_matched e μ k) ?_
  let A := {x : V → Fin n // (∀ i j, Incomparable i j → x i ≠ x j) ∧
    (∑ v, Finsupp.single (x v) 1) = D ∧ coloringInv e x = k}
  let matched := fun x : A => ∀ j : Fin n, ¬¬∃ f :
    {v // (x.val v).val = j.val + 1} ↪ {v // (x.val v).val = j.val},
      ∀ v, Incomparable v.val (f v).val
  have lift (x : {x : A // matched x}) :
      Good ⟨x.val.val,x.val.property.1,x.val.property.2.2⟩ := by
    refine ⟨fun i _ => DFunLike.congr_fun x.val.property.2.1 i,?_⟩
    intro i _ j _ hij
    have h := not_not.mp (x.property i)
    have hl : (fun v => (x.val.val v).val = i.val) = (fun v => x.val.val v = i) := by
      ext v; exact Fin.val_inj
    have hr : (fun v => (x.val.val v).val = i.val + 1) = (fun v => x.val.val v = j) := by
      ext v; rw [hij]; exact Fin.val_inj
    rw [hl,hr] at h
    exact h
  exact Nat.card_le_card_of_injective
    (fun x : {x : A // matched x} =>
      (⟨⟨x.val.val,x.val.property.1,x.val.property.2.2⟩,lift x⟩ : {x : X // Good x}))
    (by intro x y h; exact Subtype.ext (Subtype.ext
      (congrArg (fun z : {z : X // Good z} => z.val.val) h)))

end OMA.R_arxiv_2509_02841_c2_R2
