import OMAReductions.R_arxiv_2509_02841_c2_R2_H2_R1

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420586
-- The simultaneous duals and the cut proof below reuse that contribution.
-- Source: https://arxiv.org/abs/2509.02841v3 (Section 5)

/-
We prove the signed histogram identities for each fixed exterior.
The argument below constructs duals before the histogram is known.
Then adjacent-colour reflections propagate an integral triangular
expansion from sorted profiles to every profile. Evaluation on the
row tests identifies its coefficients with these duals.

Assign dual weights to profiles by triangular elimination. For each product of
elementary functions, the unique choice using the initial segment in every row
has the least sum of colour indices. Its multiplicity profile determines the
product, including when some of the rows are empty.

At a cut with no excess on the left, compare these weights to the tensor
product of the two smaller duals. Only equality in the prefix bound matters.
Every row attaining that bound is a pair of independent choices on the two
sides. To apply triangular uniqueness to the tensor, its two ordered profiles
must also be ordered across the cut. For colourings, a rise there contradicts
maximality by the adjacent-colour reflection preserving inversion degree.
-/

open OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R2
open Finset
open scoped Classical
noncomputable section
namespace TopRows

variable {n m t : ℕ}

abbrev Palette (n : ℕ) := Finset (Fin n)
abbrev Profile (n : ℕ) := Fin n →₀ ℕ
abbrev Rows (n m : ℕ) := Fin m → Palette n

def choices (I : Palette n) (b : Fin m → ℕ) : Finset (Rows n m) :=
  univ.filter (fun f => ∀ r, f r ⊆ I ∧ (f r).card = b r)

def total (f : Rows n m) : Profile n :=
  ∑ r, ∑ i ∈ f r, Finsupp.single i 1

def rank (I : Palette n) (i : Fin n) : ℕ := (I.filter (· < i)).card

def first (I : Palette n) (k : ℕ) := I.filter fun i => rank I i < k

def start (I : Palette n) (b : Fin m → ℕ) : Rows n m := fun r => first I (b r)

def top (I : Palette n) (b : Fin m → ℕ) := total (start I b)

def pref (I : Palette n) (z : Profile n) : ℕ := ∑ i ∈ I, z i

def trim (I : Palette n) (z : Profile n) : Profile n :=
  ∑ i ∈ I, Finsupp.single i (z i)

lemma valid {I : Palette n} {b : Fin m → ℕ} {f : Rows n m} :
    f ∈ choices I b ↔ ∀ r, f r ⊆ I ∧ (f r).card = b r := by simp [choices]

lemma rank_lt_card {I : Palette n} {i : Fin n} (hi : i ∈ I) : rank I i < I.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨i,hi,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩)

lemma rank_mono (I : Palette n) : Monotone (rank I) := by
  intro i j h
  exact card_le_card fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

lemma rank_strict {I : Palette n} {i j : Fin n} (hi : i ∈ I) (hij : i < j) : rank I i < rank I j := by
  apply card_lt_card
  have sub : I.filter (· < i) ⊆ I.filter (· < j) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hij⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨i,mem_filter.mpr ⟨hi,hij⟩,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩

lemma rank_eq {I : Palette n} {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I)
    (e : rank I i = rank I j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((rank_strict hi h).ne e).elim
  · exact h
  exact ((rank_strict hj h).ne e.symm).elim

lemma ranks (I : Palette n) : I.image (rank I) = range I.card := by
  have sub : I.image (rank I) ⊆ range I.card := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (rank_lt_card hi)
  apply eq_of_subset_of_card_le sub
  rw [card_range,card_image_iff.mpr (by intro i hi j hj; exact rank_eq hi hj)]

lemma at_rank (I : Palette n) (k : ℕ) (hk : k < I.card) : ∃ i ∈ I, rank I i = k :=
  mem_image.mp (show k ∈ I.image (rank I) by rw [ranks]; exact mem_range.mpr hk)

lemma size_first (I : Palette n) (k : ℕ) (hk : k ≤ I.card) : (first I k).card = k := by
  have h : (first I k).image (rank I) = range k := by
    ext j
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,hi,he⟩ := at_rank I j (lt_of_lt_of_le hj hk)
      exact ⟨i,mem_filter.mpr ⟨hi,he ▸ hj⟩,he⟩
  have c := congrArg Finset.card h
  rw [card_range,card_image_iff.mpr (by
    intro i hi j hj;exact rank_eq (mem_filter.mp hi).1 (mem_filter.mp hj).1)] at c
  exact c

lemma start_mem {I : Palette n} {b : Fin m → ℕ} (hb : ∀ r, b r ≤ I.card) :
    start I b ∈ choices I b :=
  valid.mpr fun r => ⟨filter_subset _ _,size_first I _ (hb r)⟩

lemma total_eval (f : Rows n m) (i : Fin n) :
    total f i = (univ.filter fun r => i ∈ f r).card := by
  simp only [total,Finsupp.finsetSum_apply,Finsupp.single_apply,sum_ite_eq',card_filter]

lemma top_eval (I : Palette n) (b : Fin m → ℕ) (i : Fin n) (hi : i ∈ I) :
    top I b i = (univ.filter fun r => rank I i < b r).card := by
  simp [top,total_eval,start,first,hi]

lemma trim_eval (I : Palette n) (z : Profile n) (i : Fin n) :
    trim I z i = if i ∈ I then z i else 0 := by
  simp [trim,Finsupp.finsetSum_apply,Finsupp.single_apply]

lemma total_off {I : Palette n} {b : Fin m → ℕ} {f : Rows n m}
    (hf : f ∈ choices I b) {i : Fin n} (hi : i ∉ I) : total f i = 0 := by
  rw [total_eval,card_eq_zero,filter_eq_empty_iff]
  exact fun r _ hx => hi ((valid.mp hf r).1 hx)

lemma pref_total (J : Palette n) (f : Rows n m) :
    pref J (total f) = ∑ r, (f r ∩ J).card := by
  unfold pref total
  simp only [Finsupp.finsetSum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp only [Finsupp.single_apply,sum_ite_eq]
  rw [← card_filter]
  congr 1

lemma pref_full {I : Palette n} {b : Fin m → ℕ} {f : Rows n m}
    (hf : f ∈ choices I b) : pref I (total f) = ∑ r, b r := by
  rw [pref_total]
  exact sum_congr rfl fun r _ => by
    rw [inter_eq_left.mpr (valid.mp hf r).1,(valid.mp hf r).2]

def left (I : Palette n) (j : Fin n) := I.filter (· ≤ j)
def right (I : Palette n) (j : Fin n) := I.filter (j < ·)

lemma left_or_first (I : Palette n) (j : Fin n) (k : ℕ) :
    left I j ⊆ first I k ∨ first I k ⊆ left I j := by
  by_cases h : rank I j < k
  · exact .inl fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
      lt_of_le_of_lt (rank_mono I (mem_filter.mp hi).2) h⟩
  right
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,le_of_not_gt fun h' =>
    h (lt_of_le_of_lt (rank_mono I h'.le) (mem_filter.mp hi).2)⟩

lemma first_left_card (I : Palette n) (j : Fin n) (k : ℕ) (hk : k ≤ I.card) :
    (first I k ∩ left I j).card = min k (left I j).card := by
  rcases left_or_first I j k with h|h
  · rw [inter_eq_right.mpr h,min_eq_right ((card_le_card h).trans_eq (size_first I k hk))]
  rw [inter_eq_left.mpr h,size_first I k hk,min_eq_left ((size_first I k hk).symm.trans_le
    (card_le_card h))]

lemma pref_top (I : Palette n) (j : Fin n) (b : Fin m → ℕ) (hb : ∀ r, b r ≤ I.card) :
    pref (left I j) (top I b) = ∑ r, min (b r) (left I j).card := by
  rw [top,pref_total]
  exact sum_congr rfl fun r _ => first_left_card I j _ (hb r)

lemma prefix_bound {I : Palette n} {b : Fin m → ℕ} {f : Rows n m}
    (hf : f ∈ choices I b) (j : Fin n) :
    pref (left I j) (total f) ≤ pref (left I j) (top I b) := by
  have hb (r) : b r ≤ I.card := ((valid.mp hf r).2.symm.trans_le (card_le_card (valid.mp hf r).1))
  rw [pref_total,pref_top _ _ _ hb]
  exact sum_le_sum fun r _ => le_min ((card_le_card inter_subset_left).trans_eq (valid.mp hf r).2)
    (card_le_card inter_subset_right)

lemma some_strict {I : Palette n} {b : Fin m → ℕ} {f : Rows n m}
    (hf : f ∈ choices I b) (hne : f ≠ start I b) :
    ∃ j ∈ I, pref (left I j) (total f) < pref (left I j) (top I b) := by
  have hb (r) : b r ≤ I.card := ((valid.mp hf r).2.symm.trans_le (card_le_card (valid.mp hf r).1))
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hne
  have hex : ¬first I (b r) ⊆ f r := fun hs =>
    hr (eq_of_subset_of_card_le hs ((valid.mp hf r).2.trans_le (size_first I _ (hb r)).symm.le)).symm
  obtain ⟨j,hj,hjf⟩ := not_subset.mp hex
  have hsub : left I j ⊆ first I (b r) :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
      lt_of_le_of_lt (rank_mono I (mem_filter.mp hi).2) (mem_filter.mp hj).2⟩
  refine ⟨j,(mem_filter.mp hj).1,?_⟩
  rw [pref_total,pref_top _ _ _ hb]
  apply sum_lt_sum
  · exact fun s _ => le_min ((card_le_card inter_subset_left).trans_eq (valid.mp hf s).2)
      (card_le_card inter_subset_right)
  have hl : (left I j).card ≤ b r := (card_le_card hsub).trans_eq (size_first I _ (hb r))
  refine ⟨r,mem_univ _,?_⟩
  rw [min_eq_right hl]
  exact card_lt_card ((ssubset_iff_of_subset inter_subset_right).mpr
    ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj).1,le_rfl⟩,fun h => hjf (mem_inter.mp h).1⟩)

lemma same_counts {I : Palette n} {b : Fin m → ℕ} {a : Fin t → ℕ}
    (hb : ∀ i, b i ≤ I.card) (ha : ∀ i, a i ≤ I.card) (h : top I b = top I a)
    (j : ℕ) :
    (univ.filter fun i => j < b i).card = (univ.filter fun i => j < a i).card := by
  by_cases hj : j < I.card
  · obtain ⟨i,hi,he⟩ := at_rank I j hj
    rw [← he,← top_eval I b i hi,← top_eval I a i hi,h]
  have zero {l : ℕ} (p : Fin l → ℕ) (hp : ∀ i, p i ≤ I.card) :
      (univ.filter fun i => j < p i) = ∅ :=
    filter_eq_empty_iff.mpr fun i _ => not_lt_of_ge ((hp i).trans (not_lt.mp hj))
  rw [zero b hb,zero a ha,card_empty,card_empty]

lemma exact_counts (b : Fin m → ℕ) (j : ℕ) :
    (univ.filter fun i => j < b i).card =
      (univ.filter fun i => b i = j+1).card + (univ.filter fun i => j+1 < b i).card := by
  rw [card_filter,card_filter,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

lemma same_prod {M : Type} [CommMonoid M] (g : ℕ → M) (g0 : g 0 = 1)
    {I : Palette n} {b : Fin m → ℕ} {a : Fin t → ℕ}
    (hb : ∀ i, b i ≤ I.card) (ha : ∀ i, a i ≤ I.card) (h : top I b = top I a) :
    (∏ i, g (b i)) = ∏ i, g (a i) := by
  have prod {l : ℕ} (p : Fin l → ℕ) (hp : ∀ i, p i ≤ I.card) :
      (∏ i, g (p i)) = ∏ j ∈ range (I.card+1), (g j)^(univ.filter fun i => p i = j).card := by
    rw [← prod_fiberwise_of_maps_to (g := p) (t := range (I.card+1))
      (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hp i))) (fun i => g (p i))]
    refine prod_congr rfl fun j _ => ?_
    rw [← prod_const]
    exact prod_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2
  rw [prod b hb,prod a ha]
  refine prod_congr rfl fun j _ => ?_
  cases j with
  | zero => simp [g0]
  | succ j =>
    have hj := same_counts hb ha h j
    rw [exact_counts,exact_counts a,same_counts hb ha h (j+1)] at hj
    rw [Nat.add_right_cancel hj]

open MvPolynomial in
lemma rows_poly (I : Palette n) (b : Fin m → ℕ) :
    (∑ f ∈ choices I b, monomial (total f) (1 : Polynomial ℤ)) =
    ∏ r, ∑ s : Palette n with s ⊆ I ∧ s.card = b r,
      monomial (∑ i ∈ s, Finsupp.single i 1) (1 : Polynomial ℤ) := by
  rw [prod_univ_sum]
  simp only [unit_monomials]
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  simp [choices,Fintype.mem_piFinset]

open MvPolynomial in
lemma same_rows {I : Palette n} {b : Fin m → ℕ} {a : Fin t → ℕ}
    (hb : ∀ i, b i ≤ I.card) (ha : ∀ i, a i ≤ I.card) (h : top I b = top I a)
    (U : Profile n → ℤ) :
    (∑ f ∈ choices I b, U (total f)) = ∑ f ∈ choices I a, U (total f) := by
  let g := fun j : ℕ => ∑ s : Palette n with s ⊆ I ∧ s.card = j,
      monomial (∑ i ∈ s, Finsupp.single i 1) (1 : Polynomial ℤ)
  have g0 : g 0 = 1 := by
    have hzero : (univ.filter fun x : Palette n => x ⊆ I ∧ x.card = 0) = {∅} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
      exact ⟨And.right,by rintro rfl; simp⟩
    unfold g
    rw [hzero,sum_singleton,sum_empty,monomial_zero',map_one]
  have he := (rows_poly I b).trans ((same_prod g g0 hb ha h).trans (rows_poly I a).symm)
  have eq (z : Profile n) : ((choices I b).filter fun f => total f = z).card =
      ((choices I a).filter fun f => total f = z).card := by
    have hh := congrArg (coeff z) he
    simp only [coeff_sum,coeff_monomial,sum_boole] at hh
    exact_mod_cast hh
  let s := (choices I b).image total ∪ (choices I a).image total
  have mass {l : ℕ} (p : Fin l → ℕ) (hp : (choices I p).image total ⊆ s) :
      (∑ f ∈ choices I p, U (total f)) =
      ∑ z ∈ s, (((choices I p).filter fun f => total f = z).card : ℤ) * U z := by
    rw [← sum_fiberwise_of_maps_to (g := total) (t := s) (fun f hf => hp (mem_image_of_mem _ hf))
      (fun f => U (total f))]
    refine sum_congr rfl fun z _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun f hf => congrArg U (mem_filter.mp hf).2
  rw [mass b subset_union_left,mass a subset_union_right]
  simp only [eq]

-- Prefix dominance determines the support of an integral coefficient selector.
def above (I : Palette n) (d z : Profile n) : Prop :=
  pref I z = pref I d ∧ ∀ j, pref (left I j) d ≤ pref (left I j) z

def realises (I : Palette n) (z : Profile n) : Prop :=
  ∃ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) ∧ top I b = z

def cost (I : Palette n) (z : Profile n) := ∑ j ∈ I, pref (left I j) z

def clean (I : Palette n) (d : Profile n) (U : Profile n → ℤ) : Prop :=
  ∀ z, U z ≠ 0 → above I d z ∧ realises I z

def normal (I : Palette n) (d : Profile n) (U : Profile n → ℤ) : Prop :=
  ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
    (∑ f ∈ choices I b, U (total f)) = if top I b = trim I d then 1 else 0

lemma top_target (I : Palette n) (d : Profile n) (b : Fin m → ℕ)
    (hb : ∀ r, b r ≤ I.card) :
    top I b = trim I d ↔ ∀ i ∈ I, top I b i = d i := by
  constructor
  · intro h i hi; rw [h,trim_eval,if_pos hi]
  intro h
  ext i
  rw [trim_eval]
  split
  next hi => exact h i hi
  next hi => exact total_off (start_mem hb) hi

lemma pref_trim (I J : Palette n) (d : Profile n) (sub : J ⊆ I) :
    pref J (trim I d) = pref J d := by
  exact sum_congr rfl fun i hi => by rw [trim_eval,if_pos (sub hi)]

lemma above_trim (I : Palette n) (d : Profile n) : above I d (trim I d) := by
  refine ⟨pref_trim _ _ _ (Subset.refl _),fun j => ?_⟩
  rw [pref_trim I (left I j) d (filter_subset _ _)]

lemma above_parent {I : Palette n} {d : Profile n} {b : Fin m → ℕ} {f : Rows n m}
    (hb : ∀ r, b r ≤ I.card) (hf : f ∈ choices I b)
    (hz : above I d (total f)) : above I d (top I b) :=
  ⟨(pref_full (start_mem hb)).trans ((pref_full hf).symm.trans hz.1),
    fun j => (hz.2 j).trans (prefix_bound hf j)⟩

lemma lower_cost {I : Palette n} {b : Fin m → ℕ} {f : Rows n m}
    (hf : f ∈ choices I b) (hne : f ≠ start I b) : cost I (total f) < cost I (top I b) :=
  sum_lt_sum (fun j _ => prefix_bound hf j) (some_strict hf hne)

lemma cost_bound {I : Palette n} {d z : Profile n} (hz : above I d z) :
    cost I z ≤ I.card * pref I d := by
  rw [← hz.1, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

lemma missing {I : Palette n} {d : Profile n} {U : Profile n → ℤ}
    (hu : clean I d U) {b : Fin m → ℕ} (hb : ∀ r, b r ≤ I.card)
    (bad : ¬above I d (top I b)) :
    (∑ f ∈ choices I b, U (total f)) = if top I b = trim I d then 1 else 0 := by
  rw [if_neg (show top I b ≠ trim I d from fun h => bad (h.symm ▸ above_trim I d))]
  exact sum_eq_zero fun f hf => by
    by_contra hn
    exact bad (above_parent hb hf (hu _ hn).1)

lemma level_step (I : Palette n) (d : Profile n) (U : Profile n → ℤ)
    (hu : clean I d U) (k : ℕ) :
    ∃ T : Profile n → ℤ, clean I d T ∧
      (∀ z, cost I z < k → T z = U z) ∧
      ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) → cost I (top I b) = k →
        (∑ f ∈ choices I b, T (total f)) = if top I b = trim I d then 1 else 0 := by
  have pick (z : Profile n) : ∃ t : ℤ,
      (t ≠ 0 → above I d z ∧ realises I z) ∧
      (cost I z < k → t = U z) ∧
      ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) → top I b = z →
        cost I z = k → t + (∑ f ∈ choices I b, U (total f)) =
          U z + (if z = trim I d then 1 else 0) := by
    by_cases hz : cost I z = k ∧ above I d z ∧ realises I z
    · obtain ⟨h0,h1,t,a,ha,e⟩ := hz
      refine ⟨U z + (if z = trim I d then 1 else 0) - ∑ f ∈ choices I a, U (total f),
        fun _ => ⟨h1,t,a,ha,e⟩,fun h => False.elim (h.ne h0),?_⟩
      intro m b hb eb _
      rw [same_rows hb ha (eb.trans e.symm),sub_add_cancel]
    refine ⟨U z,hu z,fun _ => rfl,?_⟩
    rintro m b hb rfl hk
    have hn : ¬above I d (top I b) := fun h => hz ⟨hk,h,m,b,hb,rfl⟩
    rw [missing hu hb hn]
  choose T hT hold hnew using pick
  refine ⟨T,hT,hold,?_⟩
  intro l b hb hk
  have he := hnew (top I b) l b hb rfl hk
  have hm := start_mem hb
  have hrest : (∑ f ∈ (choices I b).erase (start I b), T (total f)) =
      ∑ f ∈ (choices I b).erase (start I b), U (total f) := by
    refine sum_congr rfl fun f hf => hold _ ?_
    exact (lower_cost (mem_erase.mp hf).2 (mem_erase.mp hf).1).trans_eq hk
  rw [← add_sum_erase _ _ hm,hrest]
  rw [← add_sum_erase _ _ hm] at he
  unfold top at *
  omega

lemma dual_exists (I : Palette n) (d : Profile n) :
    ∃ U : Profile n → ℤ, clean I d U ∧ normal I d U := by
  have build (k : ℕ) : ∃ U : Profile n → ℤ, clean I d U ∧
      ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) → cost I (top I b) < k →
        (∑ f ∈ choices I b, U (total f)) = if top I b = trim I d then 1 else 0 := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ h => (h rfl).elim, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨U,hu,h⟩ := ih
      obtain ⟨T,ht,hold,hnew⟩ := level_step I d U hu k
      refine ⟨T,ht,?_⟩
      intro m b hb hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|he
      · refine Eq.trans ?_ (h m b hb hl)
        refine sum_congr rfl fun f hf => hold _ ?_
        exact lt_of_le_of_lt (sum_le_sum fun i _ => prefix_bound hf i) hl
      exact hnew _ b hb he
  obtain ⟨U,hu,test⟩ := build (I.card * pref I d + 1)
  refine ⟨U,hu,?_⟩
  intro m b hb
  by_cases h : above I d (top I b)
  · exact test m b hb (Nat.lt_succ_of_le (cost_bound h))
  exact missing hu hb h

lemma lp (I : Palette n) (j : Fin n) : left I j ⊆ I := filter_subset _ _
lemma rp (I : Palette n) (j : Fin n) : right I j ⊆ I := filter_subset _ _
lemma dj (I : Palette n) (j : Fin n) : Disjoint (left I j) (right I j) :=
  disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2.not_ge (mem_filter.mp h).2
lemma halves (I : Palette n) (j : Fin n) : left I j ∪ right I j = I := by
  ext i
  simp only [left,right,mem_union,mem_filter]
  exact ⟨fun h => h.elim And.left And.left,fun h => (le_or_gt i j).imp
    (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)⟩

lemma labs {I : Palette n} {j i : Fin n} (hi : i ∈ left I j) :
    rank (left I j) i = rank I i := by
  unfold rank
  congr 1
  ext x
  simp only [left,mem_filter]
  have h := (mem_filter.mp hi).2
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h' => ⟨⟨h'.1,le_trans h'.2.le h⟩,h'.2⟩⟩

lemma rabs {I : Palette n} {j i : Fin n} (hi : i ∈ right I j) :
    rank I i = (left I j).card + rank (right I j) i := by
  unfold rank
  have h : I.filter (· < i) = left I j ∪ ((right I j).filter (· < i)) := by
    ext x
    simp only [left,right,mem_filter,mem_union]
    have h := (mem_filter.mp hi).2
    constructor
    · rintro ⟨hx,hxi⟩
      exact (le_or_gt x j).imp (fun he => ⟨hx,he⟩) (fun he => ⟨⟨hx,he⟩,hxi⟩)
    · rintro (⟨hx,hxj⟩|⟨⟨hx,_⟩,hxi⟩)
      · exact ⟨hx,lt_of_le_of_lt hxj h⟩
      exact ⟨hx,hxi⟩
  rw [h,card_union_of_disjoint ((dj I j).mono_right (filter_subset _ _))]

def cutL (I : Palette n) (j : Fin n) (b : Fin m → ℕ) :=
  fun r => min (b r) (left I j).card

def cutR (I : Palette n) (j : Fin n) (b : Fin m → ℕ) :=
  fun r => b r - (left I j).card

lemma boundL (I : Palette n) (j : Fin n) (b : Fin m → ℕ) (r) :
    cutL I j b r ≤ (left I j).card := min_le_right _ _

lemma boundR {I : Palette n} (j : Fin n) {b : Fin m → ℕ} (hb : ∀ r, b r ≤ I.card) (r) :
    cutR I j b r ≤ (right I j).card := by
  have h := congrArg Finset.card (halves I j)
  rw [card_union_of_disjoint (dj I j)] at h
  have h' := hb r
  unfold cutR
  omega

lemma head_split (I : Palette n) (j : Fin n) (b : Fin m → ℕ) (hb : ∀ r, b r ≤ I.card)
    (d : Profile n) :
    (top I b = trim I d) ↔
      top (left I j) (cutL I j b) = trim (left I j) d ∧
      top (right I j) (cutR I j b) = trim (right I j) d := by
  have hL (i) (hi : i ∈ left I j) :
      top (left I j) (cutL I j b) i = top I b i := by
    rw [top_eval _ _ _ hi,top_eval _ _ _ (lp _ _ hi)]
    congr 1
    ext r
    simp only [mem_filter,cutL,lt_min_iff,rank_lt_card hi,and_true]
    rw [labs hi]
  have hR (i) (hi : i ∈ right I j) :
      top (right I j) (cutR I j b) i = top I b i := by
    rw [top_eval _ _ _ hi,top_eval _ _ _ (rp _ _ hi)]
    congr 1
    ext r
    rw [mem_filter,mem_filter,cutR,rabs hi]
    simp only [mem_univ,true_and]
    omega
  rw [top_target _ _ _ hb,top_target _ _ _ (boundL I j b),
    top_target _ _ _ (boundR j hb)]
  constructor
  · intro h
    exact ⟨fun i hi => (hL i hi).trans (h i (lp _ _ hi)),
      fun i hi => (hR i hi).trans (h i (rp _ _ hi))⟩
  rintro ⟨hl,hr⟩ i hi
  rw [← halves I j] at hi
  rcases mem_union.mp hi with hi|hi
  · exact (hL i hi).symm.trans (hl i hi)
  exact (hR i hi).symm.trans (hr i hi)

def restrictRows (I : Palette n) (f : Rows n m) : Rows n m := fun r => f r ∩ I

lemma trim_total (J : Palette n) (f : Rows n m) :
    trim J (total f) = total (restrictRows J f) := by
  ext i
  rw [trim_eval,total_eval,total_eval]
  by_cases hi : i ∈ J <;> simp [hi,restrictRows]

lemma restrict_valid {I : Palette n} {b : Fin m → ℕ} {f : Rows n m} (j : Fin n)
    (hb : ∀ r, b r ≤ I.card) (hf : f ∈ choices I b)
    (h : pref (left I j) (total f) = pref (left I j) (top I b)) :
    restrictRows (left I j) f ∈ choices (left I j) (cutL I j b) ∧
    restrictRows (right I j) f ∈ choices (right I j) (cutR I j b) := by
  have exactL (r) : (f r ∩ left I j).card = cutL I j b r := by
    have le (i) : (f i ∩ left I j).card ≤ cutL I j b i :=
      le_min ((card_le_card inter_subset_left).trans_eq (valid.mp hf i).2)
        (card_le_card inter_subset_right)
    refine (le r).eq_of_not_lt fun hn => ?_
    rw [pref_total,pref_top _ _ _ hb] at h
    exact (sum_lt_sum (s := univ) (fun i _ => le i) ⟨r,mem_univ _,hn⟩).ne h
  refine ⟨valid.mpr fun r => ⟨inter_subset_right,exactL r⟩,valid.mpr fun r => ⟨inter_subset_right,?_⟩⟩
  have hr : f r ∩ (left I j ∪ right I j) = f r := by
    rw [halves,inter_eq_left.mpr (valid.mp hf r).1]
  rw [inter_union_distrib_left] at hr
  have hh := congrArg Finset.card hr
  rw [card_union_of_disjoint (((dj I j).mono_left inter_subset_right).mono_right
    inter_subset_right),exactL,(valid.mp hf r).2] at hh
  unfold cutL at hh
  unfold restrictRows cutR
  omega

def joinRows (p : Rows n m × Rows n m) : Rows n m := fun r => p.1 r ∪ p.2 r

lemma join_restrict {I : Palette n} {b : Fin m → ℕ} {f : Rows n m} (j : Fin n)
    (hf : f ∈ choices I b) :
    joinRows (restrictRows (left I j) f,restrictRows (right I j) f) = f := by
  funext r
  simp only [joinRows,restrictRows,← inter_union_distrib_left,halves,inter_eq_left.mpr (valid.mp hf r).1]

lemma join_valid {I : Palette n} {j : Fin n} {b : Fin m → ℕ} {p : Rows n m × Rows n m}
    (hp : p ∈ (choices (left I j) (cutL I j b)) ×ˢ (choices (right I j) (cutR I j b))) :
    joinRows p ∈ choices I b ∧ restrictRows (left I j) (joinRows p) = p.1 ∧
      restrictRows (right I j) (joinRows p) = p.2 := by
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  have l := valid.mp hl
  have r := valid.mp hr
  constructor
  · refine valid.mpr fun i => ⟨union_subset ((l i).1.trans (lp I j)) ((r i).1.trans (rp I j)),?_⟩
    rw [joinRows,card_union_of_disjoint ((dj I j).mono (l i).1 (r i).1),(l i).2,(r i).2]
    unfold cutL cutR
    omega
  constructor <;> funext i <;> simp only [restrictRows,joinRows,union_inter_distrib_right]
  · rw [inter_eq_left.mpr (l i).1,disjoint_iff_inter_eq_empty.mp ((dj I j).symm.mono_left (r i).1),
      union_empty]
  rw [inter_eq_left.mpr (r i).1,disjoint_iff_inter_eq_empty.mp ((dj I j).mono_left (l i).1),
    empty_union]

def tensor (I : Palette n) (j : Fin n) (U W : Profile n → ℤ) (z : Profile n) : ℤ :=
  U (trim (left I j) z) * W (trim (right I j) z)

lemma below_zero {I : Palette n} {d : Profile n} {j : Fin n} {U : Profile n → ℤ}
    (hu : clean (left I j) d U) {z : Profile n}
    (h : pref (left I j) z < pref (left I j) d) :
    U (trim (left I j) z) = 0 := by
  by_contra hn
  have he := (hu _ hn).1.1
  rw [pref_trim _ _ _ (Subset.refl _)] at he
  exact h.ne he

-- On row products of bounded left degree the product of the two duals
-- has exactly the same normalisation as the dual on the whole interval.
lemma tensor_test (I : Palette n) (d : Profile n) (j : Fin n)
    (U W : Profile n → ℤ) (cu : clean (left I j) d U)
    (hu : normal (left I j) d U) (hw : normal (right I j) d W)
    (b : Fin m → ℕ) (hb : ∀ r, b r ≤ I.card)
    (h : pref (left I j) (top I b) ≤ pref (left I j) d) :
    (∑ f ∈ choices I b, tensor I j U W (total f)) =
      if top I b = trim I d then 1 else 0 := by
  rcases h.lt_or_eq with h|h
  · have hn : top I b ≠ trim I d := by
      intro he
      rw [he,pref_trim I (left I j) d (lp I j)] at h
      exact lt_irrefl _ h
    rw [if_neg hn]
    exact sum_eq_zero fun f hf => by
      rw [tensor,below_zero cu (lt_of_le_of_lt (prefix_bound hf j) h),zero_mul]
  let L := left I j
  let R := right I j
  let F := choices L (cutL I j b)
  let G := choices R (cutR I j b)
  let good := fun f : Rows n m => pref L (total f) = pref L (top I b)
  have rem : (∑ f ∈ choices I b, tensor I j U W (total f)) =
      ∑ f ∈ (choices I b).filter good, tensor I j U W (total f) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro f hf hf'
    have hne : ¬good f := fun he => hf' (mem_filter.mpr ⟨hf,he⟩)
    rw [tensor,below_zero cu (((prefix_bound hf j).lt_of_ne hne).trans_eq h),zero_mul]
  have prod : (∑ p ∈ F ×ˢ G, U (total p.1) * W (total p.2)) =
      ∑ f ∈ (choices I b).filter good, tensor I j U W (total f) := by
    refine sum_bij (fun p _ => joinRows p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hf,hl,_⟩ := join_valid hp
      refine mem_filter.mpr ⟨hf,?_⟩
      change pref (left I j) (total (joinRows p)) = pref (left I j) (top I b)
      rw [← pref_trim _ _ _ (Subset.refl _),trim_total,hl,pref_full (mem_product.mp hp).1,
        pref_top _ _ _ hb]
      rfl
    · intro p hp q hq he
      obtain ⟨_,hl,hr⟩ := join_valid hp
      obtain ⟨_,hl',hr'⟩ := join_valid hq
      exact Prod.ext (hl.symm.trans ((congrArg (restrictRows L) he).trans hl'))
        (hr.symm.trans ((congrArg (restrictRows R) he).trans hr'))
    · intro f hf
      obtain ⟨hf,hg⟩ := mem_filter.mp hf
      exact ⟨(restrictRows L f,restrictRows R f),mem_product.mpr (restrict_valid j hb hf hg),
        join_restrict j hf⟩
    · intro p hp
      obtain ⟨_,hl,hr⟩ := join_valid hp
      rw [tensor,trim_total,trim_total,hl,hr]
  rw [rem,← prod,sum_product]
  simp only [← mul_sum,← sum_mul]
  unfold F G L R
  rw [hu _ _ (boundL I j b),hw _ _ (boundR j hb)]
  simp only [head_split I j b hb d,ite_and]
  split <;> simp

lemma ordered {I : Palette n} {z : Profile n} (h : realises I z) :
    AntitoneOn z (I : Set (Fin n)) := by
  obtain ⟨m,b,_,rfl⟩ := h
  intro i hi j hj hij
  rw [top_eval _ _ _ hi,top_eval _ _ _ hj]
  exact card_le_card fun r hr => mem_filter.mpr
    ⟨mem_univ _,lt_of_le_of_lt (rank_mono I hij) (mem_filter.mp hr).2⟩

lemma real_of_order {I : Palette n} {z : Profile n} (h : AntitoneOn z (I : Set (Fin n)))
    (off : ∀ i ∉ I, z i = 0) : realises I z := by
  let l := I.sup fun i => z i
  let b : Fin l → ℕ := fun r => (I.filter fun i => r.val < z i).card
  have hb (r) : b r ≤ I.card := card_filter_le _ _
  refine ⟨l,b,hb,?_⟩
  ext i
  by_cases hi : i ∈ I
  · have eq (r : Fin l) : rank I i < b r ↔ r.val < z i := by
      constructor
      · intro hh
        by_contra hn
        apply hh.not_ge
        apply card_le_card
        intro j hj
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,lt_of_not_ge fun hij => hn (lt_of_lt_of_le hj' (h hi hj hij))⟩
      intro hr
      have sub : I.filter (· < i) ⊆ I.filter (fun j => r.val < z j) := by
        intro j hj
        obtain ⟨hj,hji⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,lt_of_lt_of_le hr (h hj hi hji.le)⟩
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨i,mem_filter.mpr ⟨hi,hr⟩,fun hh => (lt_irrefl _) (mem_filter.mp hh).2⟩)
    rw [top_eval _ _ _ hi]
    have eqsets : (univ.filter fun r => rank I i < b r) =
        univ.filter (fun r : Fin l => r.val < z i) := by
      ext r; simp only [mem_filter,eq]
    rw [eqsets]
    exact initial_card l (z i) (le_sup (f := fun i => z i) hi)
  rw [top,total_off (start_mem hb) hi,off i hi]

def seam (I : Palette n) (j : Fin n) (z : Profile n) : Prop :=
  ∀ a ∈ left I j, ∀ b ∈ right I j, z b ≤ z a

-- If all available left places have been used, every row meeting the
-- right palette already contains the entire left palette.
lemma full_seam {I : Palette n} {j : Fin n} {f : Rows n m} {b : Fin m → ℕ}
    (hb : ∀ r, b r ≤ I.card) (hf : f ∈ choices I b)
    (h : pref (left I j) (total f) = pref (left I j) (top I b)) :
    seam I j (total f) := by
  intro a ha x hx
  rw [total_eval,total_eval]
  apply card_le_card
  intro r hr
  have hleft := (valid.mp (restrict_valid j hb hf h).1 r).2
  change (f r ∩ left I j).card = min (b r) (left I j).card at hleft
  have small : (f r ∩ left I j).card < b r := by
    rw [← (valid.mp hf r).2]
    exact card_lt_card ((ssubset_iff_of_subset inter_subset_left).mpr
      ⟨x,(mem_filter.mp hr).2,fun hh => disjoint_right.mp (dj I j) hx (mem_inter.mp hh).2⟩)
  have he : f r ∩ left I j = left I j :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (show a ∈ f r ∩ left I j from he.symm ▸ ha)).1⟩

lemma glue_real {I : Palette n} {j : Fin n} {z : Profile n}
    (off : ∀ i ∉ I, z i = 0) (h : seam I j z)
    (hl : realises (left I j) (trim (left I j) z))
    (hr : realises (right I j) (trim (right I j) z)) : realises I z := by
  refine real_of_order ?_ off
  intro a ha b hb hab
  have localord {J : Palette n} (hx : realises J (trim J z)) (ha' : a ∈ J) (hb' : b ∈ J) :
      z b ≤ z a := by
    have hh := ordered hx ha' hb' hab
    rwa [trim_eval,trim_eval,if_pos ha',if_pos hb'] at hh
  by_cases h1 : a ≤ j
  · have al : a ∈ left I j := mem_filter.mpr ⟨ha,h1⟩
    rcases le_or_gt b j with h2|h2
    · exact localord hl al (mem_filter.mpr ⟨hb,h2⟩)
    exact h a al b (mem_filter.mpr ⟨hb,h2⟩)
  have h2 := lt_of_not_ge h1
  exact localord hr (mem_filter.mpr ⟨ha,h2⟩) (mem_filter.mpr ⟨hb,lt_of_lt_of_le h2 hab⟩)

lemma below_zero' {I : Palette n} {d : Profile n} {j : Fin n} {U : Profile n → ℤ}
    (hu : clean I d U) {z : Profile n}
    (h : pref (left I j) z < pref (left I j) d) : U z = 0 := by
  by_contra hn
  exact h.not_ge ((hu _ hn).1.2 j)

-- Triangular uniqueness restricted to the saturated face.
lemma at_cut {I : Palette n} {d : Profile n} {j : Fin n} {A U W : Profile n → ℤ}
    (ca : clean I d A) (ha : normal I d A)
    (cu : clean (left I j) d U) (hu : normal (left I j) d U)
    (cw : clean (right I j) d W) (hw : normal (right I j) d W)
    (z : Profile n) (off : ∀ i ∉ I, z i = 0)
    (bound : pref (left I j) z ≤ pref (left I j) d)
    (hseam : pref (left I j) z = pref (left I j) d → realises (left I j) (trim (left I j) z) →
      realises (right I j) (trim (right I j) z) → seam I j z) :
    A z = tensor I j U W z := by
  suffices ∀ k, ∀ z : Profile n, cost I z = k → (∀ i ∉ I, z i = 0) →
      pref (left I j) z ≤ pref (left I j) d →
      (pref (left I j) z = pref (left I j) d → realises (left I j) (trim (left I j) z) →
      realises (right I j) (trim (right I j) z) → seam I j z) →
      A z = tensor I j U W z from this _ z rfl off bound hseam
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy out bd seam_cond
    rcases bd.lt_or_eq with small|eq
    · rw [below_zero' ca small,tensor,below_zero cu small,zero_mul]
    by_cases ok : realises I y
    · obtain ⟨m,b,hb,rfl⟩ := ok
      have hh := (ha m b hb).trans (tensor_test I d j U W cu hu hw b hb eq.le).symm
      have rest :
          (∑ f ∈ (choices I b).erase (start I b), A (total f)) =
          ∑ f ∈ (choices I b).erase (start I b), tensor I j U W (total f) := by
        refine sum_congr rfl fun f hf => ?_
        obtain ⟨hne,hf⟩ := mem_erase.mp hf
        exact ih _ ((lower_cost hf hne).trans_eq hy) _ rfl (fun _ hi => total_off hf hi)
          ((prefix_bound hf j).trans_eq eq) (fun he _ _ => full_seam hb hf (he.trans eq.symm))
      rw [← add_sum_erase _ _ (start_mem hb),← add_sum_erase _ (fun f => tensor I j U W (total f))
        (start_mem hb),rest] at hh
      exact add_right_cancel hh
    have zeroA : A y = 0 := by
      by_contra hn
      exact ok (ca _ hn).2
    rw [zeroA,tensor]
    symm
    by_cases hl : U (trim (left I j) y) = 0
    · exact mul_eq_zero_of_left hl _
    refine mul_eq_zero_of_right _ ?_
    by_contra hr
    exact ok (glue_real out (seam_cond eq (cu _ hl).2 (cw _ hr).2) (cu _ hl).2 (cw _ hr).2)

section
variable {V : Type} [PartialOrder V] [Fintype V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b78c8cd3f021a8184971103519b15c09220c9aa0/reductions/arxiv-2509.02841-c2.R1.lean (via LTS Wiki)
-- Credit: @MonMothma1ABY
-- The path reflection of R1, retaining its exterior and palette equalities.
lemma local_swap (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (a b : Fin n) (hab : b.val = a.val + 1) :
    let good := fun c : V → Fin n => ∀ x y, Incomparable x y → c x ≠ c y
    ∃ t : (V → Fin n) → V → Fin n, ∀ c, good c →
      good (t c) ∧ t (t c) = c ∧ coloringInv e c ≤ coloringInv e (t c) ∧
      (∀ x, (t c x = a ∨ t c x = b) ↔ (c x = a ∨ c x = b)) ∧
      (∀ x, ¬(c x = a ∨ c x = b) → t c x = c x) ∧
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
  refine ⟨?_,?_,?_,hk,fix,⟨⟨F c,F c,fi,fi⟩,fun _ => rfl⟩⟩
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

end

section
variable {V : Type} [PartialOrder V] [Fintype V]

omit [PartialOrder V] in
lemma swap_sum (c b : V → Fin n) (σ : Equiv.Perm V) (a z : Fin n)
    (h : ∀ x, b x = Equiv.swap a z (c (σ x))) (i : Fin n) :
    (∑ x, Finsupp.single (b x) (1 : ℕ)) i =
    (∑ x, Finsupp.single (c x) (1 : ℕ)) (Equiv.swap a z i) := by
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  simp only [h x,Equiv.swap_apply_eq_iff]

omit [PartialOrder V] in
lemma trim_sum (I : Palette n) (c : V → Fin n) :
    trim I (∑ x, Finsupp.single (c x) (1 : ℕ)) =
    ∑ x with c x ∈ I, Finsupp.single (c x) (1 : ℕ) := by
  ext i
  rw [trim_eval]
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [sum_filter]
  conv_lhs => rhs; rw [← sum_const_zero (s := (univ : Finset V))]
  rw [← sum_ite_irrel]
  exact sum_congr rfl fun x _ => by by_cases h : c x = i <;> simp [h]

lemma trim_twice (I J : Palette n) (z : Profile n) (h : J ⊆ I) :
    trim J (trim I z) = trim J z := by
  ext i
  by_cases hi : i ∈ J
  · simp [trim_eval,hi,h hi]
  simp [trim_eval,hi]

-- A colouring of maximal prefix mass cannot have a rise across the cut.
-- Swapping these two adjacent multiplicities would increase that mass.
lemma no_rise (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e) (k : ℕ)
    (I : Palette n) (a z : Fin n) (ha : a ∈ I) (hz : z ∈ I)
    (haz : z.val = a.val + 1) :
    let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
    let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
    let rel := fun u c : X => ∀ x, u.val x = c.val x ∨ (u.val x ∈ I ∧ c.val x ∈ I)
    ∀ u c, rel u c →
    (∀ v, rel u v → pref (left I a) (C v) ≤ pref (left I a) (C c)) →
    C c z ≤ C c a := by
  intro X C rel u c h maxc
  obtain ⟨t,ht⟩ := local_swap e he a z haz
  obtain ⟨good,inv,le,hp,fix,σ,hσ⟩ := ht c.val c.property.1
  have inv' := (ht _ good).2.2.1
  rw [inv] at inv'
  let v : X := ⟨t c.val,good,(le_antisymm inv' le).trans c.property.2⟩
  have hv : rel u v := by
    refine (same_equiv (fun y : X => y.val) I).trans h ?_
    intro x
    by_cases hq : c.val x = a ∨ c.val x = z
    · have hmem {i} (hi : i = a ∨ i = z) : i ∈ I :=
        hi.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hz)
      exact .inr ⟨hmem hq,hmem ((hp x).mpr hq)⟩
    exact .inl (fix _ hq).symm
  have mass := maxc v hv
  have key (i) : C v i = C c (Equiv.swap a z i) := swap_sum _ _ σ _ _ hσ _
  have mem : a ∈ left I a := mem_filter.mpr ⟨ha,le_rfl⟩
  have eq : (∑ i ∈ (left I a).erase a, C v i) = ∑ i ∈ (left I a).erase a, C c i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    have hia := (mem_filter.mp hi').2
    rw [key,Equiv.swap_apply_of_ne_of_ne hne (show i ≠ z by omega)]
  unfold pref at mass
  rw [← add_sum_erase _ _ mem,← add_sum_erase _ (C c) mem,eq,key,Equiv.swap_apply_left] at mass
  exact Nat.le_of_add_le_add_right mass

lemma seam_of_order {I : Palette n} {j z : Fin n} {p : Profile n}
    (hj : j ∈ I) (hz : z ∈ I) (he : z.val = j.val+1)
    (h : p z ≤ p j)
    (rl : realises (left I j) (trim (left I j) (trim I p)))
    (rr : realises (right I j) (trim (right I j) (trim I p))) :
    seam I j (trim I p) := by
  intro a ha b hb
  have hL : j ∈ left I j := mem_filter.mpr ⟨hj,le_rfl⟩
  have hR : z ∈ right I j := mem_filter.mpr ⟨hz,by omega⟩
  have hb' := (mem_filter.mp hb).2
  have h1 := ordered rl ha hL (mem_filter.mp ha).2
  have h2 := ordered rr hR hb (show z ≤ b by omega)
  rw [trim_eval (left I j) _ j,trim_eval (left I j) _ a,if_pos hL,if_pos ha] at h1
  rw [trim_eval (right I j) _ b,trim_eval (right I j) _ z,if_pos hb,if_pos hR] at h2
  have h3 : trim I p z ≤ trim I p j := by simpa [trim_eval,hz,hj] using h
  exact h2.trans (h3.trans h1)

end

-- Profile z fixes the row lengths by conjugation. Padding to n rows
-- is harmless because a row of length zero has exactly one choice.
def admissible (I : Palette n) (s : ℕ) (z : Profile n) : Prop :=
  (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧ pref I z = s

def lengths (I : Palette n) (z : Profile n) (r : Fin n) : ℕ :=
  (I.filter fun i => r.val < z i).card

lemma lengths_le (I : Palette n) (z : Profile n) (r) : lengths I z r ≤ I.card :=
  card_filter_le _ _

lemma coord_le {I : Palette n} {s : ℕ} {z : Profile n}
    (h : admissible I s z) (i) : z i ≤ s := by
  by_cases hi : i ∈ I
  · rw [← h.2.2]
    exact single_le_sum (f := fun i => z i) (fun _ _ => Nat.zero_le _) hi
  rw [h.1 i hi]
  exact Nat.zero_le _

lemma domain (I : Palette n) (s : ℕ) :
    ∃ D : Finset (Profile n), ∀ z, z ∈ D ↔ admissible I s z := by
  let encode : (Fin n → Fin (s+1)) → Profile n := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val)
  refine ⟨(univ.image encode).filter (admissible I s),fun z => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  exact mem_image.mpr ⟨fun i => ⟨z i,Nat.lt_succ_of_le (coord_le h i)⟩,mem_univ _,
    Finsupp.ext (fun _ => rfl)⟩

lemma padded_top {I : Palette n} {s : ℕ} {z : Profile n}
    (hz : admissible I s z) (hs : s ≤ n) : top I (lengths I z) = z := by
  have off := hz.1
  have h := hz.2.1
  let b := lengths I z
  have hb : ∀ r, b r ≤ I.card := lengths_le _ _
  change top I b = z
  ext i
  by_cases hi : i ∈ I
  · have eq (r : Fin n) : rank I i < b r ↔ r.val < z i := by
      constructor
      · intro hh
        by_contra hn
        apply hh.not_ge
        apply card_le_card
        intro j hj
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,lt_of_not_ge fun hij => hn (lt_of_lt_of_le hj' (h hi hj hij))⟩
      intro hr
      have sub : I.filter (· < i) ⊆ I.filter (fun j => r.val < z j) := by
        intro j hj
        obtain ⟨hj,hji⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,lt_of_lt_of_le hr (h hj hi hji.le)⟩
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨i,mem_filter.mpr ⟨hi,hr⟩,fun hh => (lt_irrefl _) (mem_filter.mp hh).2⟩)
    rw [top_eval _ _ _ hi]
    have eqsets : (univ.filter fun r => rank I i < b r) =
        univ.filter (fun r : Fin n => r.val < z i) := by
      ext r; simp only [mem_filter,eq]
    rw [eqsets]
    exact initial_card n (z i) ((coord_le hz i).trans hs)
  rw [top,total_off (start_mem hb) hi,off i hi]

def hist {X : Type} (S : Finset X) (p : X → Profile n) (y : Profile n) :=
  (S.filter fun x => p x = y).card

def entry (I : Palette n) (y z : Profile n) :=
  hist (choices I (lengths I z)) total y

lemma triangular {I : Palette n} {s : ℕ} (hs : s ≤ n)
    (y z : Profile n) (hz : admissible I s z) (le : cost I z ≤ cost I y) :
    entry I y z = if z = y then 1 else 0 := by
  let b := lengths I z
  have ht : top I b = z := padded_top hz hs
  have h (f) (hf : f ∈ choices I b) (eq : total f = y) : f = start I b := by
    by_contra hn
    have := lower_cost hf hn
    rw [eq,ht] at this
    exact le.not_gt this
  have sub : (choices I b).filter (fun f => total f = y) =
      ({start I b} : Finset (Rows n n)).filter (fun f => total f = y) := by
    ext f
    simp only [mem_filter,mem_singleton]
    exact ⟨fun hf => ⟨h f hf.1 hf.2,hf.2⟩,fun hf =>
      ⟨hf.1.symm ▸ start_mem (lengths_le I z),hf.2⟩⟩
  change ((choices I b).filter (fun f => total f = y)).card = _
  rw [sub,filter_singleton,show total (start I b) = z from ht]
  split <;> simp

-- Eliminate in descending score. No claim about signs is used.
lemma solve_hist {P : Type} [DecidableEq P] (D : Finset P) (r : P → ℕ)
    (B : P → P → ℕ) (A : P → ℤ)
    (hB : ∀ i ∈ D, ∀ j ∈ D, r j ≤ r i → B i j = if j = i then 1 else 0) :
    ∃ c : P → ℤ, ∀ i ∈ D, A i = ∑ j ∈ D, (B i j : ℤ) * c j := by
  let rank := fun i => D.sup r - r i
  suffices ∀ N : ℕ, ∃ c : P → ℤ, ∀ i ∈ D, rank i < N →
      A i = ∑ j ∈ D, (B i j : ℤ) * c j by
    obtain ⟨c,hc⟩ := this (D.sup r + 1)
    exact ⟨c,fun i hi => hc i hi (Nat.lt_succ_of_le (Nat.sub_le _ _))⟩
  intro N
  induction N with
  | zero => exact ⟨0,fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ N ih =>
    obtain ⟨c,hc⟩ := ih
    let b := fun i => if rank i < N then c i else
      A i - ∑ j ∈ D.erase i, (B i j : ℤ) * c j
    refine ⟨b,fun i hi lt => ?_⟩
    have ho : (∑ j ∈ D.erase i, (B i j : ℤ) * b j) =
        ∑ j ∈ D.erase i, (B i j : ℤ) * c j := by
      refine sum_congr rfl fun j hj => ?_
      by_cases hj' : rank j < N
      · simp [b,hj']
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      have := le_sup (f := r) hj
      have lo : r j ≤ r i := by unfold rank at lt hj'; omega
      simp [hB i hi j hj lo,ne]
    rw [← add_sum_erase _ _ hi,ho]
    by_cases hr : rank i < N
    · rw [show b i = c i from if_pos hr,add_sum_erase _ (fun j => (B i j : ℤ) * c j) hi]
      exact hc i hi hr
    simp [b,hr,hB i hi i hi le_rfl]

lemma sum_hist {X : Type} (S : Finset X) (p : X → Profile n) (U : Profile n → ℤ)
    (F : Finset (Profile n)) (hf : ∀ c ∈ S, p c ∈ F) :
    (∑ y ∈ F, (hist S p y : ℤ) * U y) = ∑ c ∈ S, U (p c) := by
  rw [← sum_fiberwise_of_maps_to hf (fun c => U (p c))]
  refine sum_congr rfl fun y _ => ?_
  rw [show (hist S p y : ℤ) * U y = ∑ _c ∈ S.filter (fun c => p c = y), U y by
    simp [hist]]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]

lemma integrate {X : Type} (I : Palette n) (S : Finset X) (p : X → Profile n)
    (D : Finset (Profile n)) (c U : Profile n → ℤ)
    (h : ∀ y, (hist S p y : ℤ) = ∑ z ∈ D, (entry I y z : ℤ) * c z) :
    (∑ x ∈ S, U (p x)) = ∑ z ∈ D, c z * ∑ f ∈ choices I (lengths I z), U (total f) := by
  let F := S.image p ∪ D.biUnion fun z => (choices I (lengths I z)).image total
  have hf (x) (hx : x ∈ S) : p x ∈ F := mem_union_left _ (mem_image_of_mem p hx)
  rw [← sum_hist S p U F hf]
  simp only [h,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hz' (f) (hf : f ∈ choices I (lengths I z)) : total f ∈ F :=
    mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hf⟩)
  rw [← sum_hist _ _ U F hz',mul_sum]
  exact sum_congr rfl fun y _ => by unfold entry; ring

def flip (i j : Fin n) (z : Profile n) : Profile n :=
  Finsupp.equivFunOnFinite.symm (fun b => z (Equiv.swap i j b))

lemma flip_apply (i j b : Fin n) (z : Profile n) : flip i j z b = z (Equiv.swap i j b) := rfl

lemma twice (i j : Fin n) (z : Profile n) : flip i j (flip i j z) = z := by
  ext b
  simp [flip_apply]

lemma perm_mem {I : Palette n} {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) (b : Fin n) :
    Equiv.swap i j b ∈ I ↔ b ∈ I := by
  by_cases h : b = i
  · simp [h,hi,hj]
  by_cases h' : b = j
  · simp [h',hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

lemma adj_rise (I : Palette n) (hI : Set.OrdConnected (I : Set (Fin n))) (z : Profile n)
    (h : ¬ AntitoneOn z (I : Set (Fin n))) :
    ∃ i ∈ I, ∃ j ∈ I, j.val = i.val + 1 ∧ z i < z j := by
  unfold AntitoneOn at h
  push Not at h
  obtain ⟨a,ha,b,hb,hab,lt⟩ := h
  let S := I.filter fun j => a ≤ j ∧ z a < z j
  have ne : S.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hab,lt⟩⟩
  let j := S.min' ne
  obtain ⟨hj,aj,az⟩ := mem_filter.mp (S.min'_mem ne)
  change j ∈ I at hj
  change a ≤ j at aj
  change z a < z j at az
  have haj : a < j := lt_of_le_of_ne aj fun e => az.ne (congrArg (fun v => z v) e)
  let i : Fin n := ⟨j.val-1,by omega⟩
  have ai : a ≤ i := by change a.val ≤ j.val - 1; omega
  have ij : i < j := by change j.val - 1 < j.val; omega
  have hi : i ∈ I := hI.out ha hj ⟨ai,ij.le⟩
  have le : z i ≤ z a := le_of_not_gt fun t =>
    ij.not_ge (min'_le S i (mem_filter.mpr ⟨hi,ai,t⟩))
  exact ⟨i,hi,j,hj,by change j.val = j.val - 1 + 1; omega,lt_of_le_of_lt le az⟩

def moment (z : Profile n) := ∑ b, b.val * z b

lemma drops {i j : Fin n} {z : Profile n} (adj : j.val = i.val + 1)
    (lt : z i < z j) : moment (flip i j z) < moment z := by
  have ne : j ≠ i := by omega
  let D := (univ.erase i).erase j
  have split (p : Profile n) : moment p = i.val * p i + (j.val * p j + ∑ b ∈ D, b.val * p b) := by
    unfold moment D
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨ne,mem_univ j⟩)]
  have eq : (∑ b ∈ D, b.val * flip i j z b) = ∑ b ∈ D, b.val * z b := by
    refine sum_congr rfl fun b hb => ?_
    have h := mem_erase.mp hb
    rw [flip_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp h.2).1 h.1]
  rw [split,split z,eq]
  simp only [flip_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,adj,add_mul,one_mul]
  omega

lemma sorted_suffices (I : Palette n) (hI : Set.OrdConnected (I : Set (Fin n)))
    (Q : Profile n → Prop)
    (base : ∀ z : Profile n, AntitoneOn z (I : Set (Fin n)) → Q z)
    (step : ∀ i ∈ I, ∀ j ∈ I, j.val = i.val + 1 → ∀ z, Q (flip i j z) → Q z) :
    ∀ z, Q z := by
  intro z
  suffices ∀ d : ℕ, ∀ p : Profile n, moment p = d → Q p from this _ z rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp
    by_cases h : AntitoneOn p (I : Set (Fin n))
    · exact base p h
    obtain ⟨i,hi,j,hj,adj,lt⟩ := adj_rise I hI p h
    exact step i hi j hj adj p (ih _ (hp ▸ drops adj lt) _ rfl)

lemma hist_flip {X : Type} (S : Finset X) (p : X → Profile n) (i j : Fin n)
    (t : X → X) (stable : ∀ x ∈ S, t x ∈ S) (inv : ∀ x, t (t x) = x)
    (eq : ∀ x, p (t x) = flip i j (p x)) (z) :
    hist S p z = hist S p (flip i j z) := by
  refine card_bij (fun x _ => t x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨stable x hx,by rw [eq,h]⟩
  · intro x _ y _ h
    exact (inv x).symm.trans ((congrArg t h).trans (inv y))
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  exact ⟨t y,mem_filter.mpr ⟨stable y hy,by rw [eq,h,twice]⟩,inv y⟩

lemma entry_flip (I : Palette n) {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I)
    (y z : Profile n) : entry I y z = entry I (flip i j y) z := by
  let t := fun f : Rows n n => fun r => (f r).image (Equiv.swap i j)
  have mem (f) (r) (k) : k ∈ t f r ↔ Equiv.swap i j k ∈ f r := by
    refine ⟨fun hk => ?_,fun hk => mem_image.mpr ⟨_,hk,by simp⟩⟩
    obtain ⟨b,hb,h⟩ := mem_image.mp hk
    rwa [← (Equiv.swap_apply_eq_iff.mp h)]
  refine hist_flip _ _ i j t ?_ ?_ ?_ y
  · intro f hf
    apply valid.mpr
    intro r
    obtain ⟨sub,sz⟩ := valid.mp hf r
    exact ⟨fun k hk => (perm_mem hi hj k).mp (sub ((mem f r k).mp hk)),
      (card_image_of_injective _ (Equiv.swap i j).injective).trans sz⟩
  · intro f
    funext r
    ext k
    simp only [mem,Equiv.swap_apply_self]
  intro f
  ext b
  rw [flip_apply,total_eval,total_eval]
  exact congrArg Finset.card (filter_congr fun r _ => mem f r b)

variable {V : Type} [PartialOrder V] [Fintype V]

lemma slice_flip (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e) (k : ℕ)
    (I : Palette n) {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I)
    (adj : j.val = i.val + 1) :
    let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
    let W := fun (c : X) => ∑ x with c.val x ∈ I, Finsupp.single (c.val x) (1 : ℕ)
    ∀ a : X, let S := univ.filter fun c : X =>
      ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
    ∀ y, hist S W y = hist S W (flip i j y) := by
  intro X W a S y
  obtain ⟨t,ht⟩ := local_swap e he i j adj
  have inv (c : X) : coloringInv e (t c.val) = k := by
    obtain ⟨good,inv,le,_⟩ := ht c.val c.property.1
    have le' := (ht _ good).2.2.1
    rw [inv] at le'
    exact (le_antisymm le' le).trans c.property.2
  let g : X → X := fun c => ⟨t c.val,(ht c.val c.property.1).1,inv c⟩
  refine hist_flip S W i j g ?_ (fun c => Subtype.ext (ht _ c.property.1).2.1) ?_ y
  · intro c hc
    obtain ⟨_,_,_,hp,fix,_⟩ := ht c.val c.property.1
    refine mem_filter.mpr ⟨mem_univ _,(same_equiv (fun c : X => c.val) I).trans
      (mem_filter.mp hc).2 ?_⟩
    intro x
    by_cases hq : c.val x = i ∨ c.val x = j
    · have hmem {b} (hb : b = i ∨ b = j) : b ∈ I :=
        hb.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)
      exact .inr ⟨hmem hq,hmem ((hp x).mpr hq)⟩
    exact .inl (fix _ hq).symm
  intro c
  obtain ⟨_,_,_,_,_,σ,hσ⟩ := ht c.val c.property.1
  ext b
  unfold W
  rw [flip_apply,← trim_sum,← trim_sum,trim_eval,trim_eval]
  exact if_congr (perm_mem hi hj b).symm (swap_sum c.val (g c).val σ i j hσ b) rfl

-- Symmetry propagates the solution from decreasing profiles to all
-- contents, including profiles of incorrect mass or support.
lemma expansion {X : Type} (I : Palette n) (hI : Set.OrdConnected (I : Set (Fin n)))
    (s : ℕ) (hs : s ≤ n) (S : Finset X) (p : X → Profile n)
    (support : ∀ x ∈ S, (∀ i ∉ I, p x i = 0) ∧ pref I (p x) = s)
    (sym : ∀ i ∈ I, ∀ j ∈ I, j.val = i.val + 1 → ∀ y, hist S p y = hist S p (flip i j y)) :
    ∃ D : Finset (Profile n), (∀ z, z ∈ D ↔ admissible I s z) ∧
      ∃ c : Profile n → ℤ, ∀ y, (hist S p y : ℤ) = ∑ z ∈ D, (entry I y z : ℤ) * c z := by
  obtain ⟨D,hD⟩ := domain I s
  obtain ⟨c,hc⟩ := solve_hist D (cost I) (entry I) (fun y => (hist S p y : ℤ))
    (fun y _ z hz => triangular hs y z ((hD z).mp hz))
  refine ⟨D,hD,c,sorted_suffices I hI _ ?_ ?_⟩
  · intro y hy
    by_cases h : y ∈ D
    · exact hc y h
    have empty : hist S p y = 0 := by
      unfold hist
      rw [card_eq_zero,filter_eq_empty_iff]
      intro x hx eq
      obtain ⟨off,mass⟩ := support x hx
      rw [eq] at off mass
      exact h ((hD _).mpr ⟨off,hy,mass⟩)
    rw [empty,Nat.cast_zero]
    symm
    refine sum_eq_zero fun z hz => ?_
    have adm := (hD z).mp hz
    have hz' : entry I y z = 0 := by
      unfold entry hist
      rw [card_eq_zero,filter_eq_empty_iff]
      intro f hf eq
      have off : ∀ i ∉ I, total f i = 0 := fun _ hi => total_off hf hi
      have mass : pref I (total f) = s := by
        have htop : pref I (top I (lengths I z)) = s := by
          rw [padded_top adm hs,adm.2.2]
        exact (pref_full hf).trans
          ((pref_full (start_mem (lengths_le I z))).symm.trans htop)
      rw [eq] at off mass
      exact h ((hD _).mpr ⟨off,hy,mass⟩)
    simp [hz']
  intro i hi j hj adj y h
  rw [sym i hi j hj adj y,h]
  exact sum_congr rfl fun z _ => by rw [entry_flip I hi hj y z]

-- Orthogonality on products of elementary functions identifies the
-- integral coefficient, independently of the choice of normalized test.
lemma evaluate {X : Type} {I : Palette n} {s : ℕ} (hs : s ≤ n)
    {S : Finset X} {p : X → Profile n} {D : Finset (Profile n)}
    (hD : ∀ z, z ∈ D ↔ admissible I s z) {c : Profile n → ℤ}
    (h : ∀ y, (hist S p y : ℤ) = ∑ z ∈ D, (entry I y z : ℤ) * c z)
    (d : Profile n) (U : Profile n → ℤ) (hu : normal I d U) :
    (∑ x ∈ S, U (p x)) = ∑ z ∈ D, if ∀ i ∈ I, z i = d i then c z else 0 := by
  rw [integrate I S p D c U h]
  refine sum_congr rfl fun z hz => ?_
  have eq := padded_top ((hD _).mp hz) hs
  rw [hu n _ (lengths_le I z)]
  have test : top I (lengths I z) = trim I d ↔ ∀ i ∈ I, z i = d i := by
    rw [top_target _ _ _ (lengths_le I z),eq]
  simp only [test]
  split <;> simp

lemma dual_coord {X : Type} {I : Palette n} {s : ℕ} (hs : s ≤ n)
    {S : Finset X} {p : X → Profile n} {D : Finset (Profile n)}
    (hD : ∀ z, z ∈ D ↔ admissible I s z) {c : Profile n → ℤ}
    (h : ∀ y, (hist S p y : ℤ) = ∑ z ∈ D, (entry I y z : ℤ) * c z)
    {d : Profile n} (hd : d ∈ D) (U : Profile n → ℤ) (hu : normal I d U) :
    (∑ x ∈ S, U (p x)) = c d := by
  rw [evaluate hs hD h d U hu,sum_eq_single_of_mem d hd,if_pos (by intros; rfl)]
  intro z hz ne
  refine if_neg fun heq => ne ?_
  ext i
  by_cases hi : i ∈ I
  · exact heq i hi
  rw [((hD z).mp hz).1 i hi,((hD d).mp hd).1 i hi]

lemma normal_iff (I : Palette n) (d : Profile n) (U : Profile n → ℤ) :
    normal I d U ↔
      ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
        (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ I ∧ (f r).card = b r,
          U (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
        if ∀ i ∈ I, (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i
        then 1 else 0 := by
  unfold normal
  refine forall_congr' fun m => forall_congr' fun b => forall_congr' fun hb => ?_
  have heq : top I b = trim I d ↔ ∀ i ∈ I,
      (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i := by
    rw [top_target I d b hb]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [top_eval I b i hi]; rfl
  simp only [heq]
  rfl

end TopRows
end

open TopRows

theorem OMA.solution : OMA.R_arxiv_2509_02841_c2_R2_H2_R1.H1 := by
  classical
  intro n P J N
  choose u cu hu using fun (d : Profile n) (I : Palette n) => dual_exists I d
  refine ⟨u,fun d I => (normal_iff I d _).mp (hu d I),?_⟩
  intro V _ _ e he k X C W I hI a S Rows total score B
  constructor
  · let s := (univ.filter fun x => a.val x ∈ I).card
    have hs : s ≤ n := (card_filter_le _ _).trans (by
      rw [card_univ,Fintype.card_congr e,Fintype.card_fin])
    have support (x : X) (hx : x ∈ S) :
        (∀ i ∉ I, W I x i = 0) ∧ pref I (W I x) = s := by
      refine ⟨fun i hi => ?_,OMA.R_arxiv_2509_02841_c2_R2_H2_R1.palette_mass
        I a.val x.val (mem_filter.mp hx).2⟩
      change (∑ v with x.val v ∈ I, Finsupp.single (x.val v) (1 : ℕ)) i = 0
      rw [← trim_sum,trim_eval,if_neg hi]
    obtain ⟨D,hD,c,hc⟩ := expansion I hI s hs S (W I) support
      (fun _ hi _ hj adj => slice_flip e he k I hi hj adj a)
    have coord (z) (hz : z ∈ D) : (∑ x ∈ S, u z I (W I x)) = c z :=
      dual_coord hs hD hc hz (u z I) (hu z I)
    refine ⟨D,hD,fun y _ z hz => triangular hs y z ((hD z).mp hz),?_,?_⟩
    · intro y _
      refine (hc y).trans (sum_congr rfl fun z hz => ?_)
      rw [coord z hz]
      rfl
    intro d T hT
    refine (evaluate hs hD hc d T ((normal_iff _ _ _).mpr hT)).trans
      (sum_congr rfl fun z hz => ?_)
    rw [coord z hz]
  intro d j hj more L R hbound
  apply sum_congr rfl
  intro c hc
  have we (J : Palette n) : W J c = trim J (C c) := (trim_sum J c.val).symm
  simp only [we]
  have bd : pref (left I j) (trim I (C c)) ≤ pref (left I j) d := by
    rw [pref_trim I (left I j) _ (lp _ _)]
    exact hbound c hc
  have off : ∀ i ∉ I, (trim I (C c)) i = 0 := fun i hi => by simp [trim_eval,hi]
  have hs : pref (left I j) (trim I (C c)) = pref (left I j) d →
      realises (left I j) (trim (left I j) (trim I (C c))) →
      realises (right I j) (trim (right I j) (trim I (C c))) → seam I j (trim I (C c)) := by
    intro hmass rl rr
    rw [pref_trim I (left I j) _ (lp _ _)] at hmass
    obtain ⟨i,hi,ji⟩ := more
    let z : Fin n := ⟨j.val+1,by omega⟩
    have hz : z ∈ I := hI.out hj hi (show z ∈ Set.Icc j i from
      ⟨show j.val ≤ j.val + 1 from Nat.le_succ _,show j.val + 1 ≤ i.val from ji⟩)
    have hle : C c z ≤ C c j := by
      apply no_rise e he k I j z hj hz rfl a c (mem_filter.mp hc).2
      intro v hv
      change pref (left I j) (C v) ≤ pref (left I j) (C c)
      rw [hmass]
      exact hbound v (mem_filter.mpr ⟨mem_univ _,hv⟩)
    exact seam_of_order hj hz rfl hle rl rr
  have fact := at_cut (cu d I) (hu d I) (cu d (left I j)) (hu d _) (cu d (right I j)) (hu d _) _ off bd hs
  unfold tensor at fact
  rw [trim_twice I _ _ (lp I j),trim_twice I _ _ (rp I j)] at fact
  exact fact
