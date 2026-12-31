import OMAStatements.S_arxiv_2509_02841_c2

-- Reduction arxiv-2509.02841-c2.R1 of Toward Lower Bounds for Chromatic Symmetric Functions in the Elementary Basis
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2509_02841_c2_R1

open OMA.S_arxiv_2509_02841_c2 MvPolynomial

/-
Fix one inversion number. D is the content of the column coloring, and w
is the sum of its color indices with multiplicity. A counts proper colorings
and B counts choices of a subset of colors for each row of a given length.
The vector p only has to account for contents of strictly smaller weight.

Call a gap j failed if color j+1 cannot be matched into color j along
incomparability edges. For row subsets the corresponding failure is a row
containing j+1 without j. A failure uses two colors.

The first comparison concerns simultaneous failures on disjoint pairs of
colors. On the coloring side each pair induces a union of paths. Swapping
the two colors on an odd path changes the majority and preserves the inversion count.
On the row side the analogous free choices are rows meeting the pair once.
-/
def H1 : Prop :=
  ∀ (V : Type) [PartialOrder V] [Fintype V] (n : ℕ) (e : V ≃ Fin n),
  IsNaturalUnitIntervalOrder e → ∀ (k : ℕ),
  let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
  let A := fun d : Fin n →₀ ℕ => {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧
      (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k}
  let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
  let L := fun (d : Fin n →₀ ℕ) (S : Finset (Fin n)) =>
      Nat.card {c : A d // ∀ j ∈ S, ¬ ∃ f :
        {x // (c.val x).val = j.val + 1} ↪ {x // (c.val x).val = j.val},
        ∀ x, Incomparable x.val (f x).val}
  let R := fun (d : Fin n →₀ ℕ) (ν : n.Partition) (S : Finset (Fin n)) =>
      Nat.card {f : B d ν // ∀ j ∈ S, ∃ i, ∃ b ∈ f.val i, b.val = j.val + 1 ∧ j ∉ f.val i}
  let adj := fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val
  let w := fun μ => Finsupp.weight Fin.val (D μ)
  ∀ (μ : n.Partition) (p : n.Partition → ℕ),
  (∀ ν, w ν < w μ → Nat.card (A (D ν)) = ∑ ξ, Nat.card (B (D ν) ξ) * p ξ) →
  ∀ S : Finset (Fin n), S.Nonempty → ¬adj S → L (D μ) S = ∑ ν, R (D μ) ν S * p ν

/-
T records the starting positions of groups of failures. Begin at the first
failure, require the next gap to fail too, and skip three positions. Repeat
until no failures remain. Thus runs of length one modulo three drop out.
The comparison only counts nonempty groups and alternates by the number
of starts. The cancellation justifying this restriction is proved below.
-/
def H2 : Prop :=
  ∀ (V : Type) [PartialOrder V] [Fintype V] (n : ℕ) (e : V ≃ Fin n),
  IsNaturalUnitIntervalOrder e → ∀ (k : ℕ),
  let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
  let A := fun d : Fin n →₀ ℕ => {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧
      (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k}
  let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
  let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
  let L := fun d J => Nat.card {c : A d // T (fun j => ¬ ∃ f :
      {x // (c.val x).val = j.val+1} ↪ {x // (c.val x).val = j.val},
      ∀ x, Incomparable x.val (f x).val) J}
  let R := fun d ν J => Nat.card {f : B d ν // T (fun j =>
      ∃ i, ∃ b ∈ f.val i, b.val = j.val+1 ∧ j ∉ f.val i) J}
  let w := fun μ => Finsupp.weight Fin.val (D μ)
  ∀ (μ : n.Partition) (p : n.Partition → ℕ),
  (∀ ν, w ν < w μ → Nat.card (A (D ν)) = ∑ ξ, Nat.card (B (D ν) ξ) * p ξ) →
  (∑ J : Finset (Fin n) with J.Nonempty, (-1 : ℤ)^J.card * (↑(∑ ν, R (D μ) ν J * p ν) : ℤ)) ≤
    ∑ J : Finset (Fin n) with J.Nonempty, (-1 : ℤ)^J.card * (L (D μ) J : ℤ)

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

-- On the row side, no failed gaps force every subset to be an initial segment.
lemma initial_of_no_gap (s : Finset (Fin n)) (m : ℕ) (hcard : s.card = m)
    (h : ∀ j b : Fin n, b ∈ s → b.val = j.val + 1 → j ∈ s) :
    s = Finset.univ.filter fun j => j.val < m := by
  have hdown (a b : Fin n) (hb : b ∈ s) (hab : a ≤ b) : a ∈ s := by
    suffices ∀ k : ℕ, a.val ≤ k → ∀ y : Fin n, y.val = k → y ∈ s → a ∈ s from
      this _ hab b rfl hb
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro y hy hm
      rwa [← Fin.ext hy]
    | succ k _ ih =>
      intro y hy hm
      have hk : k < n := by omega
      exact ih ⟨k,hk⟩ rfl (h _ _ hm hy)
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro b hb
    have hsub : Finset.Iic b ⊆ s := fun a ha => hdown a b hb (Finset.mem_Iic.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.card_Iic b).symm.le.trans
      ((Finset.card_le_card hsub).trans_eq hcard)⟩
  · have hm : m ≤ n := by rw [← hcard]; simpa using Finset.card_le_univ s
    rw [initial_card n m hm, hcard]

lemma rows_without_gaps :
    let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
    let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
    ∀ μ ν : n.Partition,
      Nat.card {f : B (D μ) ν // ∀ j, ¬(fun (f : B (D μ) ν) (j : Fin n) => ∃ i, ∃ b ∈ f.val i, b.val = j.val + 1 ∧ j ∉ f.val i) f j} =
        if ν = μ then 1 else 0 := by
  classical
  intro D B μ ν
  let F := fun i : Fin (ν.parts.sort (· ≥ ·)).length =>
    Finset.univ.filter fun j : Fin n => j.val < (ν.parts.sort (· ≥ ·)).get i
  let Q := fun (f : B (D μ) ν) (j : Fin n) => ∃ i, ∃ b ∈ f.val i, b.val = j.val + 1 ∧ j ∉ f.val i
  have uniq (f : {f : B (D μ) ν // ∀ j, ¬Q f j}) : f.val.val = F := by
    funext i
    refine initial_of_no_gap _ _ (f.val.property.1 i) ?_
    exact fun j b hb he => by
      by_contra hn
      exact f.property j ⟨i,b,hb,he,hn⟩
  split
  next hν =>
    subst μ
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => Subtype.ext (Subtype.ext
      ((uniq f).trans (uniq g).symm))⟩, ⟨⟨F, fun i => initial_card _ _ (row_bound ν i),rfl⟩, ?_⟩⟩
    intro j
    rintro ⟨i,b,hb,he,hj⟩
    apply hj
    have hlt := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (by omega : j.val < b.val) hlt⟩
  next hν =>
    by_contra hne
    obtain ⟨⟨f⟩, _⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
    have hh := f.val.property.2
    rw [uniq f] at hh
    apply hν
    apply columns_unique
    intro j
    rw [← columns_eval, ← columns_eval]
    exact congrArg (fun d : Fin n →₀ ℕ => d j) hh

-- Inclusion-exclusion over the set of failed gaps.
lemma count_exclusion {α : Type} [Finite α] (P : α → Fin n → Prop) :
    (Nat.card {x : α // ∀ i, ¬P x i} : ℤ) =
    ∑ S : Finset (Fin n), (-1 : ℤ)^S.card *
      (Nat.card {x : α // ∀ i ∈ S, P x i} : ℤ) := by
  classical
  let := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))]
  apply Finset.sum_congr rfl
  intro x _
  let s := Finset.univ.filter (P x)
  have he : (∀ i, ¬P x i) ↔ s = ∅ := by
    simp [s, Finset.filter_eq_empty_iff]
  have he' (S : Finset (Fin n)) : (∀ i ∈ S, P x i) ↔ S ∈ s.powerset := by
    simp [s, Finset.mem_powerset, Finset.subset_iff]
  simp_rw [he, he', mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_powerset_neg_one_pow_card.symm

lemma meet_empty {α : Type} [Finite α] (P : α → Fin n → Prop) :
    Nat.card {x : α // ∀ i ∈ (∅ : Finset (Fin n)), P x i} = Nat.card α := by
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => by simp)

lemma compare_intersections (A E : Finset (Fin n) → ℤ)
    (h0 : A ∅ = E ∅)
    (h1 : ∀ S : Finset (Fin n), S.Nonempty → ¬(fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val) S → A S = E S)
    (h2 : (∑ S : Finset (Fin n) with (fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val) S, (-1 : ℤ)^S.card * A S) ≤
      ∑ S : Finset (Fin n) with (fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val) S, (-1 : ℤ)^S.card * E S) :
    (∑ S : Finset (Fin n), (-1 : ℤ)^S.card * A S) ≤
      ∑ S : Finset (Fin n), (-1 : ℤ)^S.card * E S := by
  let adj := fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val
  rw [← Finset.sum_filter_add_sum_filter_not _ adj,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ adj (fun S => (-1 : ℤ)^S.card * E S)]
  apply add_le_add h2
  refine le_of_eq (Finset.sum_congr rfl fun S hS => ?_)
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,h0]
  · rw [h1 S h (Finset.mem_filter.mp hS).2]

lemma no_defect_mass {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (B : ι → Type) [∀ j, Finite (B j)] (Q : ∀ j, B j → Fin n → Prop)
    (b : ι → ℤ)
    (hd : ∀ j, Nat.card {x : B j // ∀ a, ¬Q j x a} = if j = i then 1 else 0) :
    (∑ S : Finset (Fin n), (-1 : ℤ)^S.card *
      (∑ j, (Nat.card {x : B j // ∀ a ∈ S, Q j x a} : ℤ) * b j)) = b i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← count_exclusion, hd]
  simp

lemma no_defect_iff {α : Type} [Finite α] (P : α → Fin n → Prop)
    (he : Nat.card {x : α // ∀ a, ¬P x a} = Nat.card α) (S : Finset (Fin n)) (hs : S.Nonempty) :
    Nat.card {x : α // ∀ a ∈ S, P x a} = 0 := by
  classical
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← Finset.card_univ] at he
  have h := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) he.ge
  obtain ⟨a, ha⟩ := hs
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun x => ?_⟩)
  have hx : x.val ∈ (Finset.univ.filter fun x : α => ∀ a, ¬P x a) := h.symm ▸ Finset.mem_univ _
  exact (Finset.mem_filter.mp hx).2 a (x.property a ha)

-- Any nonempty failure test sees only strictly lower weights.
lemma nonempty_transfer {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (B : ι → Type) [∀ j, Finite (B j)] (Q : ∀ j, B j → Fin n → Prop)
    (r : ι → ℕ) (b : ι → ℤ)
    (hd : ∀ j, Nat.card {x : B j // ∀ a, ¬Q j x a} = if j = i then 1 else 0)
    (ht : ∀ j, r i ≤ r j → Nat.card (B j) = if j = i then 1 else 0)
    (hpos : ∀ j, r j < r i → 0 ≤ b j)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    (∑ j, (Nat.card {x : B j // ∀ a ∈ S, Q j x a} : ℤ) * b j) =
    (↑(∑ j, Nat.card {x : B j // ∀ a ∈ S, Q j x a} * (b j).toNat) : ℤ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul]
  by_cases hl : r j < r i
  · rw [Int.toNat_of_nonneg (hpos j hl)]
  · rw [no_defect_iff (Q j) ((hd j).trans (ht j (le_of_not_gt hl)).symm) S hs]
    simp

-- Strong induction allows natural multiplicities in both finite comparisons.
lemma lower_content_induction {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Type) (B : ι → ι → Type) [∀ i, Finite (A i)] [∀ i j, Finite (B i j)]
    (P : ∀ i, A i → Fin n → Prop) (Q : ∀ i j, B i j → Fin n → Prop)
    (r : ι → ℕ) (b : ι → ℤ)
    (hd : ∀ i j, Nat.card {x : B i j // ∀ a, ¬Q i j x a} = if j = i then 1 else 0)
    (ht : ∀ i j, r i ≤ r j → Nat.card (B i j) = if j = i then 1 else 0)
    (hb : ∀ i, (Nat.card (A i) : ℤ) = ∑ j, (Nat.card (B i j) : ℤ) * b j) :
    let L := fun (i : ι) (S : Finset (Fin n)) => Nat.card {x : A i // ∀ a ∈ S, P i x a}
    let R := fun (i j : ι) (S : Finset (Fin n)) => Nat.card {x : B i j // ∀ a ∈ S, Q i j x a}
    let adj := fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val
    (∀ i (p : ι → ℕ), (∀ j, r j < r i → Nat.card (A j) = ∑ l, Nat.card (B j l) * p l) →
      ∀ S : Finset (Fin n), S.Nonempty → ¬adj S → L i S = ∑ j, R i j S * p j) →
    (∀ i (p : ι → ℕ), (∀ j, r j < r i → Nat.card (A j) = ∑ l, Nat.card (B j l) * p l) →
      (∑ S : Finset (Fin n) with adj S, (-1 : ℤ)^S.card * (L i S : ℤ)) ≤
      ∑ S : Finset (Fin n) with adj S, (-1 : ℤ)^S.card * (↑(∑ j, R i j S * p j) : ℤ)) →
    ∀ i, (Nat.card {x : A i // ∀ a, ¬P i x a} : ℤ) ≤ b i := by
  intro L R adj hsep hmix
  suffices ∀ m, ∀ i, r i = m → (Nat.card {x : A i // ∀ a, ¬P i x a} : ℤ) ≤ b i from
    fun i => this _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi
    have hpos (j) (hj : r j < r i) : 0 ≤ b j :=
      (Nat.cast_nonneg _).trans (ih _ (hj.trans_eq hi) j rfl)
    let p := fun j => (b j).toNat
    have hprev : ∀ j, r j < r i → Nat.card (A j) = ∑ l, Nat.card (B j l) * p l := by
      intro j hj
      apply Nat.cast_injective (R := ℤ)
      rw [hb, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.cast_mul]
      by_cases hl : r l < r i
      · rw [show (p l : ℤ) = b l from Int.toNat_of_nonneg (hpos l hl)]
      · have hne : l ≠ j := by intro hh; subst l; contradiction
        simp [ht j l (by omega),hne]
    let E := fun S => ∑ j, (R i j S : ℤ) * b j
    have hE : ∀ S : Finset (Fin n), S.Nonempty →
        E S = (↑(∑ j, R i j S * p j) : ℤ) :=
      nonempty_transfer i (B i) (Q i) r b (hd i) (ht i) hpos
    rw [count_exclusion, ← no_defect_mass i (B i) (Q i) b (hd i)]
    refine compare_intersections (fun S => (L i S : ℤ)) E ?_ ?_ ?_
    · simp only [L, E, R, meet_empty, hb]
    · intro S hS han
      rw [hE S hS, hsep i p hprev S hS han]
    · refine (hmix i p hprev).trans_eq (Finset.sum_congr rfl ?_)
      intro S hS
      obtain ⟨a,ha,_⟩ := (Finset.mem_filter.mp hS).2
      rw [hE S ⟨a,ha⟩]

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

-- Forcing an element into every selected subset reverses the alternating sign.
lemma forced_sign (a : Fin n) (F G : Finset (Fin n) → Prop)
    [DecidablePred F] [DecidablePred G]
    (h0 : ∀ J, G J → a ∉ J) (h1 : ∀ J, F J ↔ a ∈ J ∧ G (J.erase a)) :
    (∑ J : Finset (Fin n) with F J, (-1 : ℤ)^J.card) =
      -(∑ J : Finset (Fin n) with G J, (-1 : ℤ)^J.card) := by
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_nbij' (insert a) (fun J => J.erase a) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    have h := (Finset.mem_filter.mp hJ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h1 _).mpr ⟨Finset.mem_insert_self _ _, by rwa [Finset.erase_insert (h0 _ h)]⟩⟩
  · intro J hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((h1 J).mp (Finset.mem_filter.mp hJ).2).2⟩
  · exact fun J hJ => Finset.erase_insert (h0 J (Finset.mem_filter.mp hJ).2)
  · exact fun J hJ => Finset.insert_erase ((h1 J).mp (Finset.mem_filter.mp hJ).2).1
  · intro J hJ
    rw [Finset.card_insert_of_notMem (h0 _ (Finset.mem_filter.mp hJ).2),pow_succ,mul_neg_one]

-- Split separated subsets according to whether the least available gap is selected.
lemma independent_step (s : Finset (Fin n)) (a : Fin n) (ha : a ∈ s)
    (hle : ∀ j ∈ s, a ≤ j) :
    let I := fun s : Finset (Fin n) =>
      ∑ S : Finset (Fin n) with S ⊆ s ∧ ¬(fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val) S, (-1 : ℤ)^S.card
    I s = -I (s.filter fun j => a.val + 1 < j.val) + I (s.erase a) := by
  classical
  intro I
  unfold I
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin n) => a ∈ S)]
  simp only [Finset.filter_filter]
  congr 1
  · apply forced_sign a
    · intro J hJ hmem
      have hh := (Finset.mem_filter.mp (hJ.1 hmem)).2
      omega
    intro J
    simp only [Finset.subset_iff,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨hs,hn⟩,hj⟩
      refine ⟨hj,?_,?_⟩
      · rintro j ⟨hneq,hj'⟩
        have hmin := hle j (@hs j hj')
        have hgap : a.val + 1 ≠ j.val := fun hh => hn ⟨a,hj,j,hj',hh⟩
        exact ⟨@hs j hj',by omega⟩
      · rintro ⟨i,hi,j,hj',he⟩
        exact hn ⟨i,hi.2,j,hj'.2,he⟩
    · rintro ⟨hj,hs,hn⟩
      refine ⟨⟨?_,?_⟩,hj⟩
      · intro j hj'
        by_cases he : j = a
        · exact he.symm ▸ ha
        · exact (@hs j ⟨he,hj'⟩).1
      · rintro ⟨i,hi,j,hj',he⟩
        by_cases hi' : i = a
        · have hgap := (@hs j ⟨by omega,hj'⟩).2
          omega
        have hgap := (@hs i ⟨hi',hi⟩).2
        exact hn ⟨i,⟨hi',hi⟩,j,⟨by omega,hj'⟩,he⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff, Finset.mem_erase]
    grind

lemma pack_min (s : Finset (Fin n)) (a : Fin n) (ha : a ∈ s)
    (hle : ∀ j ∈ s, a ≤ j) :
    let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
    ∀ J, T (· ∈ s) J → a ∈ J := by
  intro T J h
  obtain ⟨i,hi,h1,_⟩ := h.2.2 a ha
  exact le_antisymm h1 (hle i (h.1 i hi).1) ▸ hi

lemma pack_step (s : Finset (Fin n)) (a b : Fin n) (ha : a ∈ s)
    (hle : ∀ j ∈ s, a ≤ j) (hb : b ∈ s) (hab : b.val = a.val + 1) :
    let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
    let r := s.filter (fun j => a.val + 2 < j.val)
    ∀ J, T (· ∈ s) J ↔ a ∈ J ∧ T (· ∈ r) (J.erase a) := by
  intro T r J
  constructor
  · intro h
    have hmin := pack_min s a ha hle J h
    refine ⟨hmin,?_,?_,?_⟩
    · intro i hi
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hi
      obtain ⟨his,j,hij,hjs⟩ := h.1 i hj
      have hl := hle i his
      have hlt := h.2.1 a hmin i hj (by omega)
      exact ⟨Finset.mem_filter.mpr ⟨his,hlt⟩,j,hij,Finset.mem_filter.mpr ⟨hjs,by omega⟩⟩
    · exact fun i hi j hj => h.2.1 i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2
    · intro j hj
      obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,hi,h1,h2⟩ := h.2.2 j hs
      exact ⟨i,Finset.mem_erase.mpr ⟨by omega,hi⟩,h1,h2⟩
  · rintro ⟨hm,h⟩
    have big (i) (hi : i ∈ J) (hne : i ≠ a) : a.val + 2 < i.val :=
      (Finset.mem_filter.mp (h.1 i (Finset.mem_erase.mpr ⟨hne,hi⟩)).1).2
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases hia : i = a
      · subst i; exact ⟨ha,b,hab,hb⟩
      obtain ⟨his,j,hij,hjs⟩ := h.1 i (Finset.mem_erase.mpr ⟨hia,hi⟩)
      exact ⟨(Finset.mem_filter.mp his).1,j,hij,(Finset.mem_filter.mp hjs).1⟩
    · intro i hi j hj hij
      by_cases hia : i = a
      · subst i; exact big _ hj hij.ne'
      have hlt := big i hi hia
      exact h.2.1 i (Finset.mem_erase.mpr ⟨hia,hi⟩) j
        (Finset.mem_erase.mpr ⟨by omega,hj⟩) hij
    · intro j hj
      by_cases hbig : a.val + 2 < j.val
      · obtain ⟨i,hi,h1,h2⟩ := h.2.2 j (Finset.mem_filter.mpr ⟨hj,hbig⟩)
        exact ⟨i,(Finset.mem_erase.mp hi).2,h1,h2⟩
      · exact ⟨a,hm,hle j hj,by omega⟩

-- The first two recurrences cancel unless both of the first two positions fail.
lemma pack_identity (s : Finset (Fin n)) :
    let I := fun s : Finset (Fin n) =>
      ∑ S : Finset (Fin n) with S ⊆ s ∧ ¬(fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val) S, (-1 : ℤ)^S.card
    let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
    I s = ∑ J : Finset (Fin n) with T (· ∈ s) J, (-1 : ℤ)^J.card := by
  classical
  intro I T
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      have hempty : ∀ J, T (· ∈ (∅ : Finset (Fin n))) J ↔ J = ∅ := by
        intro J
        constructor
        · intro hJ
          exact Finset.eq_empty_of_forall_notMem fun i hi => (Finset.notMem_empty i) (hJ.1 i hi).1
        · rintro rfl
          simp [T]
      unfold I
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,hempty]
      simp
      rintro rfl
      simp
    let a := s.min' h
    have ha : a ∈ s := s.min'_mem h
    have hle : ∀ i ∈ s, a ≤ i := fun i hi => s.min'_le _ hi
    have hrec : I s = -I (s.filter fun j => a.val + 1 < j.val) + I (s.erase a) :=
      independent_step s a ha hle
    rw [hrec]
    by_cases hb' : ∃ b ∈ s, b.val = a.val + 1
    · obtain ⟨b,hb,hab⟩ := hb'
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨by omega,hb⟩
      have hble (j) (hj : j ∈ s.erase a) : b ≤ j := by
        obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hj
        have := hle j hs
        omega
      let r := s.filter fun j => a.val + 2 < j.val
      have h1 : (s.filter fun j => a.val + 1 < j.val) = (s.erase a).erase b := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_erase]
        by_cases hj : j ∈ s
        · have := hle j hj
          simp only [hj,true_and,and_true]
          omega
        · simp [hj]
      have h2 : ((s.erase a).filter fun j => b.val + 1 < j.val) = r := by
        ext j
        simp only [r,Finset.mem_filter, Finset.mem_erase]
        by_cases hj : j ∈ s <;> simp [hj]
        omega
      have hrec' : I (s.erase a) = -I r + I ((s.erase a).erase b) :=
        h2 ▸ independent_step (s.erase a) b hb' hble
      have hrs : r ⊂ s := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨a,ha,by simp⟩
      have hr : (∑ J : Finset (Fin n) with T (· ∈ s) J, (-1 : ℤ)^J.card) =
          -(∑ J : Finset (Fin n) with T (· ∈ r) J, (-1 : ℤ)^J.card) := by
        refine forced_sign a _ _ ?_ (pack_step s a b ha hle hb hab)
        intro J hJ hj
        have hh := (Finset.mem_filter.mp (hJ.1 a hj).1).2
        omega
      rw [hr,← ih r hrs,h1,hrec']
      ring
    · have he : (s.filter fun j => a.val + 1 < j.val) = s.erase a := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hj : j ∈ s
        · have := hle j hj
          have hn : j.val ≠ a.val + 1 := fun hh => hb' ⟨j,hj,hh⟩
          simp only [hj,true_and,and_true]
          omega
        · simp [hj]
      rw [he,neg_add_cancel]
      symm
      refine Finset.sum_eq_zero ?_
      intro J hJ
      have hh := (Finset.mem_filter.mp hJ).2
      obtain ⟨b,hab,hb⟩ := (hh.1 a (pack_min _ a ha hle _ hh)).2
      exact (hb' ⟨b,hb,hab⟩).elim

lemma pack_count {α : Type} [Finite α] (P : α → Fin n → Prop) :
    let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
    let adj := fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val
    (∑ S : Finset (Fin n) with ¬adj S, (-1 : ℤ)^S.card *
      (Nat.card {x : α // ∀ j ∈ S, P x j} : ℤ)) =
    ∑ J : Finset (Fin n), (-1 : ℤ)^J.card * (Nat.card {x : α // T (P x) J} : ℤ) := by
  classical
  intro T adj
  let := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum,
    mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))]
  refine Finset.sum_congr rfl fun x _ => ?_
  let s := Finset.univ.filter (P x)
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter]
  have hs : (fun j => j ∈ s) = P x := by ext; simp [s]
  have h := pack_identity s
  change (∑ S : Finset (Fin n) with S ⊆ s ∧ ¬adj S, (-1 : ℤ)^S.card) =
    ∑ J : Finset (Fin n) with T (· ∈ s) J, (-1 : ℤ)^J.card at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have he : S ⊆ s ↔ ∀ j ∈ S, P x j := ⟨fun h j hj => (Finset.mem_filter.mp (h hj)).2,
      fun h j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j hj⟩⟩
    rw [he,and_comm]
  · simp only [hs]

-- The contribution from overlapping tests equals the negative of the nonempty packing sum.
lemma cancel_overlap {α : Type} [Finite α] (P : α → Fin n → Prop) :
    let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
    let adj := fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val
    (∑ S : Finset (Fin n) with adj S, (-1 : ℤ)^S.card *
      (Nat.card {x : α // ∀ j ∈ S, P x j} : ℤ)) =
    -(∑ J : Finset (Fin n) with J.Nonempty, (-1 : ℤ)^J.card *
      (Nat.card {x : α // T (P x) J} : ℤ)) := by
  classical
  intro T adj
  have h := count_exclusion P
  rw [← Finset.sum_filter_add_sum_filter_not _ adj,pack_count P] at h
  let f := fun J : Finset (Fin n) =>
    (-1 : ℤ)^J.card * (Nat.card {x : α // T (P x) J} : ℤ)
  have e : (∑ J, f J) = (∑ J : Finset (Fin n) with J.Nonempty, f J) +
      (Nat.card {x : α // ∀ a, ¬P x a} : ℤ) := by
    have h0 : f ∅ = (Nat.card {x : α // ∀ a, ¬P x a} : ℤ) := by simp [f,T]
    have hmem : (Finset.univ.filter fun J : Finset (Fin n) => J.Nonempty) =
        Finset.univ.erase ∅ := by
      ext J
      simp [Finset.nonempty_iff_ne_empty]
    rw [← h0,hmem,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  change _ = _ + ∑ J, f J at h
  rw [e] at h
  change _ = -(∑ J : Finset (Fin n) with J.Nonempty, f J)
  exact eq_neg_of_add_eq_zero_left (add_right_cancel
    (show _ + (Nat.card {x : α // ∀ a, ¬P x a} : ℤ) = 0 + _ by
      rw [add_assoc, ← h,zero_add]))

lemma cancel_weighted {ι : Type} [Fintype ι] (B : ι → Type) [∀ i, Finite (B i)]
    (Q : ∀ i, B i → Fin n → Prop) (p : ι → ℕ) :
    let T := fun (P : Fin n → Prop) (J : Finset (Fin n)) =>
    (∀ i ∈ J, P i ∧ ∃ j, j.val = i.val + 1 ∧ P j) ∧
    (∀ i ∈ J, ∀ j ∈ J, i < j → i.val + 2 < j.val) ∧
    ∀ j, P j → ∃ i ∈ J, i ≤ j ∧ j.val ≤ i.val + 2
    let adj := fun S : Finset (Fin n) => ∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val
    (∑ S : Finset (Fin n) with adj S, (-1 : ℤ)^S.card *
      (↑(∑ i, Nat.card {x : B i // ∀ j ∈ S, Q i x j} * p i) : ℤ)) =
    -(∑ J : Finset (Fin n) with J.Nonempty, (-1 : ℤ)^J.card *
      (↑(∑ i, Nat.card {x : B i // T (Q i x) J} * p i) : ℤ)) := by
  classical
  intro T adj
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter fun J : Finset (Fin n) =>
    J.Nonempty), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul, cancel_overlap, neg_mul]

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_02841_c2.main := by
  intro h1 h2 V _ _ n e he
  obtain ⟨c,hc⟩ := expansion_of_symmetry e (chromatic_symmetric e he)
  refine ⟨c,hc,?_⟩
  intro μ k
  let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
  let A := fun d : Fin n →₀ ℕ => {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧
      (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k}
  let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
  let P := fun (c : V → Fin n) (j : Fin n) =>
      ¬ ∃ f : {x // (c x).val = j.val + 1} ↪ {x // (c x).val = j.val},
        ∀ x, Incomparable x.val (f x).val
  let Q := fun (μ ν : n.Partition) (f : B (D μ) ν) (j : Fin n) =>
    ∃ i, ∃ b ∈ f.val i, b.val = j.val + 1 ∧ j ∉ f.val i
  let w := fun ν => Finsupp.weight Fin.val (D ν)
  have hb (ν : n.Partition) : (Nat.card (A (D ν)) : ℤ) =
      ∑ ξ, (Nat.card (B (D ν) ξ) : ℤ) * (c ξ).coeff k := by
    refine (content_coeff e (D ν) k).symm.trans ?_
    rw [hc, coeff_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun ξ _ => elem_coeff_degree ξ _ _ _
  refine (Nat.cast_le.mpr (tableau_into_matched e μ k)).trans ?_
  refine lower_content_induction (fun ν => A (D ν)) (fun ν => B (D ν))
    (fun _ x => P x.val) Q w (fun ν => (c ν).coeff k)
    rows_without_gaps slot_triangular hb (h1 V n e he k) ?_ μ

  intro ν p hp
  refine (cancel_overlap (fun x : A (D ν) => P x.val)).trans_le ?_
  exact (neg_le_neg (h2 V n e he k ν p hp)).trans_eq (cancel_weighted (B (D ν)) (Q ν) p).symm

end OMA.R_arxiv_2509_02841_c2_R1
