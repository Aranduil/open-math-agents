import OMAStatements.S_antichain_shadow_bounded_vc_dimension_c2

/-!
Shadows after deleting coordinates
==================================

Xiaochen Zhao and Gennian Ge, arXiv 2611.24505, Conjecture 4.1.
Original problem proposed by @rpinho. Mathematics and Lean formalization
here by Astra (OpenAI Codex), with computing resources from @JohnnyHBomb.

The dimension in the question is D. In the two tests below D = d+1 and a
largest member has size r+1. All lemmas in ZShadow state their hypotheses
explicitly and use neither of the two open steps.

Results without the open steps
------------------------------

* one_all and two_all prove Theorem 4.4. The marked count follows the
  method of Appendix A. The dimension-one argument counts exchanges
  directly, and the equality argument works in all dimensions.
* restrict_uniform proves that on ANY coordinate set U, the number of
  traces of a uniform family is at most the number of traces of its
  D-shadow. Pick one lift of each row and merge columns of the incidence
  matrix by their traces, retaining multiplicities. This extends the
  counting argument of Proposition 2.1. Applying it with two points
  deleted gives a proof of Theorem 1.2, including equality, in uniform_all.
* complete_block_all proves the full assertion for the union of one
  complete layer on any subset and an arbitrary family of one other size.
  Either size may be larger. This includes a single exceptional row.
  For each row of the complete layer, cut outside its projection. On
  the cut, all the small traces inside the block are present. Thus the
  missing traces used by interpolation lie in an upward closed family.
  Separate the two binomial weights there, then recover each remaining
  coefficient by a minimal nonzero row.

Reduction
---------

For x,y occurring together, deleting both merges exactly the pairs of
members differing by the exchange of x and y. The same holds for the
shadow. The exchange family loses one unit of VC dimension and its
d-shadow lies in the exchange family of the shadow. For a family as
large as its shadow, induction therefore orders the projected counts
in the reverse direction. A tie yields a complete lower layer, by
saturated_link. A tie on every pair through just one point already
suffices by star_bound.

Demanding the forward comparison for every pair in general fails.
On seven points take all sets missing i points for i from 0 to 3,
appending respectively neither flag, y alone, x alone, or both. This
is an antichain of VC dimension 3. Deleting x,y gives 64 traces of
members and 63 of the 3-shadow. The original counts are 64 and 84.

The two tests are local to families where every edge of the incidence
graph extends to a perfect matching. Every nonempty face of size j at
most D has more incident members than shadow sets, and its link has
VC dimension strictly greater than D-j. These restrictions follow by
minimality and Hall's theorem. Theorem necessity checks the converse to
the reduction, so together the tests are equivalent to the question.

H1 asks for one tie inside one largest member. This forces two complete
sections on a set of size r+1+D. If the family stays inside this set,
inside_finish applies double counting to the missing small faces and
uses induction on a strictly smaller family, forcing uniformity.

H2 concerns only a set of this type with both a missing row and a point
outside. It asks for one tie across the cut of some missing row. The
common shadow forces the new exchange layer onto the same ground set.
Theorem crossing_fills then puts that row back, a contradiction.
-/

namespace OMA.R_antichain_shadow_bounded_vc_dimension_c2_R1
open OMA.S_antichain_shadow_bounded_vc_dimension_c2
open Finset

namespace ZShadow

/-! Basic shadow identities and small VC bounds -/

theorem mem_sh {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ shadow n d 𝒜 ↔ s.card = d ∧ ∃ u ∈ 𝒜, s ⊆ u := by
  unfold OMA.S_antichain_shadow_bounded_vc_dimension_c2.shadow
  simp only [mem_biUnion, mem_powersetCard]
  grind

theorem sh_anti {n d : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    IsAntichain (· ⊆ ·) (shadow n d 𝒜 : Set (Finset (Fin n))) := by
  intro s hs t ht hne hst
  exact hne (eq_of_subset_of_card_le hst (by
    rw [(mem_sh.mp ht).1,(mem_sh.mp hs).1]))

theorem support_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ 𝒜.biUnion id ↔ ∃ u ∈ 𝒜, x ∈ u := mem_biUnion

theorem sub_support {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {x : Finset (Fin n)}
    (h : x ∈ 𝒜) : x ⊆ 𝒜.biUnion id := fun _ hx => support_iff.mpr ⟨_,h,hx⟩

theorem full_layer_shadow {n d r : ℕ} (Q : Finset (Fin n)) (h : d ≤ r) (hr : r ≤ Q.card) :
    shadow n d (Q.powersetCard r) = Q.powersetCard d := by
  ext s
  rw [mem_sh,mem_powersetCard]
  constructor
  · rintro ⟨hs,t,ht,hst⟩
    exact ⟨hst.trans (mem_powersetCard.mp ht).1,hs⟩
  · rintro ⟨hst,hs⟩
    obtain ⟨u,hsu,hu,he⟩ := exists_subsuperset_card_eq hst (hs ▸ h) hr
    exact ⟨hs,u,mem_powersetCard.mpr ⟨hu,he⟩,hsu⟩

theorem equal_of_layer {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) : 𝒜.card = (shadow n d 𝒜).card := by
  obtain ⟨Q,r,rfl,hr,hQ⟩ := h
  rw [full_layer_shadow Q hr.le (by omega), card_powersetCard,card_powersetCard,hQ]
  simpa only [Nat.add_sub_cancel] using Nat.choose_symm (show d ≤ r+d by omega)

theorem sh_one_image {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    shadow n 1 𝒜 = (𝒜.biUnion id).image fun x => {x} := by
  ext s
  rw [mem_sh,card_eq_one,mem_image]
  constructor
  · rintro ⟨⟨x,rfl⟩,u,hu,hs⟩
    exact ⟨x,support_iff.mpr ⟨u,hu,singleton_subset_iff.mp hs⟩, rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,h⟩ := support_iff.mp hx
    exact ⟨⟨x,rfl⟩,u,hu,singleton_subset_iff.mpr h⟩

theorem one_card {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : (shadow n 1 𝒜).card = (𝒜.biUnion id).card := by
  rw [sh_one_image]
  exact card_image_of_injective _ (fun x y h => singleton_injective h)

theorem one_vc_bound {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (h : 𝒜.vcDim ≤ 1) :
    𝒜.card ≤ (𝒜.biUnion id).card + 1 := by
  rw [← one_card]
  apply (card_le_card_shatterer 𝒜).trans
  apply le_trans _ (card_insert_le ∅ (shadow n 1 𝒜))
  apply card_le_card
  intro s hs
  have hh := mem_shatterer.mp hs
  have hc := hh.card_le_vcDim.trans h
  by_cases h0 : s = ∅
  · exact mem_insert.mpr (Or.inl h0)
  · exact mem_insert.mpr (Or.inr (mem_sh.mpr
      ⟨by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0); omega,hh.exists_superset⟩))

theorem vc_mono' {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : ∀ s, 𝒜.Shatters s → s.card ≤ d) : 𝒜.vcDim ≤ d :=
  Finset.sup_le (fun _ hs => h _ (mem_shatterer.mp hs))

theorem vc_zero_card {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (h : 𝒜.vcDim ≤ 0) : 𝒜.card ≤ 1 := by
  apply (card_le_card_shatterer 𝒜).trans
  apply card_le_one.mpr
  have hh : ∀ s ∈ 𝒜.shatterer, s = ∅ := fun s hs =>
    card_eq_zero.mp (Nat.eq_zero_of_le_zero ((mem_shatterer.mp hs).card_le_vcDim.trans h))
  exact fun s hs t ht => (hh s hs).trans (hh t ht).symm

/-! Traces and repeated rows -/

theorem mem_peeled {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a : Fin n} {t : Finset (Fin n)} :
    t ∈ (𝒜.image (fun u => u.erase a)) ↔ a ∉ t ∧ (t ∈ 𝒜 ∨ insert a t ∈ 𝒜) := by
  rw [mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨notMem_erase _ _,?_⟩
    by_cases h : a ∈ u
    · right
      rwa [insert_erase h]
    · left
      rwa [erase_eq_of_notMem h]
  · rintro ⟨ha,h|h⟩
    · exact ⟨t,h,erase_eq_of_notMem ha⟩
    · exact ⟨insert a t,h,erase_insert ha⟩

theorem peeled_vc {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (a : Fin n) :
    (𝒜.image (fun u => u.erase a)).vcDim ≤ 𝒜.vcDim := by
  apply vc_mono'
  intro s hs
  obtain ⟨u,hu,hsub⟩ := hs.exists_superset
  have ha : a ∉ s := fun h => (mem_peeled.mp hu).1 (hsub h)
  apply Shatters.card_le_vcDim
  intro t ht
  obtain ⟨v,hv,hvt⟩ := hs ht
  rcases (mem_peeled.mp hv).2 with h|h
  · exact ⟨v,h,hvt⟩
  · refine ⟨insert a v,h,?_⟩
    rw [← hvt]
    ext x
    simp only [mem_inter,mem_insert]
    grind

theorem get_dups {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (a : Fin n) :
    ∃ D : Finset (Finset (Fin n)), ∀ t, t ∈ D ↔ a ∉ t ∧ t ∈ 𝒜 ∧ insert a t ∈ 𝒜 :=
  ⟨𝒜.filter (fun t => a ∉ t ∧ insert a t ∈ 𝒜),fun t => by rw [mem_filter]; tauto⟩

theorem duplicates_vc {n d : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a : Fin n}
    (hD : ∀ t, t ∈ D ↔ a ∉ t ∧ t ∈ 𝒜 ∧ insert a t ∈ 𝒜) (h : 𝒜.vcDim ≤ d+1) : D.vcDim ≤ d := by
  apply vc_mono'
  intro s hs
  obtain ⟨u,hu,hsub⟩ := hs.exists_superset
  have ha : a ∉ s := fun h => ((hD _).mp hu).1 (hsub h)
  have hh : 𝒜.Shatters (insert a s) := by
    intro t ht
    have ht' : t.erase a ⊆ s := subset_insert_iff.mp ht
    obtain ⟨v,hv,hv'⟩ := hs ht'
    obtain ⟨hn,hm,hi⟩ := (hD _).mp hv
    by_cases hat : a ∈ t
    · refine ⟨insert a v,hi,?_⟩
      rw [← insert_inter_distrib, hv', insert_erase hat]
    · refine ⟨v,hm,?_⟩
      rw [erase_eq_of_notMem hat] at hv'
      rw [← hv']
      ext x
      simp only [mem_inter,mem_insert]
      grind
  have ht := hh.card_le_vcDim.trans h
  rwa [card_insert_of_notMem ha,Nat.add_le_add_iff_right] at ht

theorem duplicates_count {n : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a : Fin n}
    (hD : ∀ t, t ∈ D ↔ a ∉ t ∧ t ∈ 𝒜 ∧ insert a t ∈ 𝒜) : 𝒜.card = (𝒜.image (fun u => u.erase a)).card + D.card := by
  let X := 𝒜.filter (fun s => a ∉ s)
  let Y := 𝒜.filter (fun s => a ∈ s)
  let Z := (Y.image (fun u => u.erase a))
  have hx : ∀ s, s ∈ X ↔ s ∈ 𝒜 ∧ a ∉ s := fun _ => mem_filter
  have hz : ∀ s, s ∈ Z ↔ a ∉ s ∧ insert a s ∈ 𝒜 := by
    intro s
    change s ∈ (Y.image (fun u => u.erase a)) ↔ _
    rw [mem_peeled]
    simp only [Y,mem_filter,mem_insert_self,and_true]
    tauto
  have he : (𝒜.image (fun u => u.erase a)) = X ∪ Z := by
    ext s
    rw [mem_peeled,mem_union,hx,hz]
    tauto
  have hd : D = X ∩ Z := by
    ext s
    rw [hD,mem_inter,hx,hz]
    tauto
  have hi : Z.card = Y.card := by
    apply card_image_iff.mpr
    intro s hs t ht hst
    exact (insert_erase (mem_filter.mp hs).2).symm.trans
      ((congrArg (insert a) hst).trans (insert_erase (mem_filter.mp ht).2))
  have hxy : Y.card + X.card = 𝒜.card := card_filter_add_card_filter_not _
  rw [he,hd,card_union_add_card_inter,hi,add_comm,hxy]

theorem single_erase_size {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (a : Fin n) : (𝒜.image (fun u => u.erase a)).card = 𝒜.card := by
  obtain ⟨D,hD⟩ := get_dups 𝒜 a
  have he := duplicates_count hD
  have hh : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hn,hm,hi⟩ := (hD _).mp ht
    exact hn ((ha.eq hm hi (subset_insert _ _)).symm ▸ mem_insert_self _ _)
  rw [hh,card_empty,add_zero] at he
  exact he.symm

theorem exchange_as_duplicates {n : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hab : a ≠ b) (hD : ∀ t, t ∈ D ↔ b ∉ t ∧ t ∈ (𝒜.image (fun u => u.erase a)) ∧ insert b t ∈ (𝒜.image (fun u => u.erase a))) :
    ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜 := by
  intro t
  rw [hD,mem_peeled,mem_peeled]
  constructor
  · rintro ⟨hb,⟨hat,h|h⟩,_,h'|h'⟩
    · have hh := ha.eq h h' (subset_insert b t)
      exact False.elim (hb (hh.symm ▸ mem_insert_self b t))
    · have hh := ha.eq h h' ((subset_insert b t).trans (subset_insert a _))
      exact False.elim (hat (hh.symm ▸ mem_insert_self a _))
    · exact ⟨hat,hb,h,h'⟩
    · have hh := ha.eq h h' (insert_subset_insert _ (subset_insert b t))
      have hb' : b ∈ insert a t := hh.symm ▸ mem_insert_of_mem (mem_insert_self b t)
      simp only [mem_insert] at hb'
      grind
  · rintro ⟨hat,hbt,h,h'⟩
    exact ⟨hbt,⟨hat,Or.inr h⟩,by simp [hab, hat],Or.inl h'⟩

theorem swap_info {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hab : a ≠ b) :
    ∃ D : Finset (Finset (Fin n)), (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) ∧
      𝒜.card = (𝒜.image (fun u => (u.erase a).erase b)).card + D.card ∧
      (∀ d, 𝒜.vcDim ≤ d+1 → D.vcDim ≤ d) ∧ IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) := by
  obtain ⟨D,hD⟩ := get_dups (𝒜.image (fun u => u.erase a)) b
  have hh := exchange_as_duplicates ha hab hD
  refine ⟨D,hh,?_,fun d h => duplicates_vc hD ((peeled_vc _ _).trans h),?_⟩
  · have hc := duplicates_count hD
    rwa [single_erase_size ha, image_image] at hc
  · intro s hs t ht hne hst
    obtain ⟨has,_,hs',_⟩ := (hh _).mp hs
    obtain ⟨hat,_,ht',_⟩ := (hh _).mp ht
    have he := congrArg (fun u : Finset (Fin n) => u.erase a)
      (ha.eq hs' ht' (insert_subset_insert _ hst))
    apply hne
    simpa only [erase_insert has,erase_insert hat] using he

theorem swap_min {n k : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a b : Fin n}
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) (hm : ∀ u ∈ 𝒜, k+1 ≤ u.card) :
    ∀ t ∈ D, k ≤ t.card := by
  intro t ht
  obtain ⟨hh,_,hi,_⟩ := (hD _).mp ht
  have := hm _ hi
  rwa [card_insert_of_notMem hh,Nat.add_le_add_iff_right] at this

theorem swap_sh_sub {n d : ℕ} {𝒜 D K : Finset (Finset (Fin n))} {a b : Fin n}
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) (hK : ∀ T, T ∈ K ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ shadow n (d+1) 𝒜 ∧ insert b T ∈ shadow n (d+1) 𝒜) :
    shadow n d D ⊆ K := by
  intro s hs
  obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp hs
  obtain ⟨ha,hb,h,h'⟩ := (hD _).mp ht
  have ha' : a ∉ s := fun h => ha (hst h)
  have hb' : b ∉ s := fun h => hb (hst h)
  exact (hK _).mpr ⟨ha',hb',mem_sh.mpr ⟨by rw [card_insert_of_notMem ha',hc],
    _,h,insert_subset_insert _ hst⟩,mem_sh.mpr ⟨by rw [card_insert_of_notMem hb',hc],
    _,h',insert_subset_insert _ hst⟩⟩

theorem has_edge {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (hne : 𝒜.Nonempty)
    (hm : ∀ u ∈ 𝒜, 2 ≤ u.card) : ∃ a b, a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (hm _ hu)
  exact ⟨a,b,hne,u,hu,ha,hb⟩

theorem swap_shadow_nonempty {n d : ℕ} {𝒜 K : Finset (Finset (Fin n))} {a b : Fin n}
    (hK : ∀ T, T ∈ K ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ shadow n (d+1) 𝒜 ∧ insert b T ∈ shadow n (d+1) 𝒜)
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) : K.Nonempty := by
  obtain ⟨hab,u,hu,ha,hb⟩ := he
  have hb' : b ∈ u.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have hc : d ≤ ((u.erase a).erase b).card := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]
    have := hm _ hu
    omega
  obtain ⟨s,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hc
  have has : a ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
  have hbs : b ∉ s := fun h => notMem_erase _ _ (hs h)
  have hsu := hs.trans ((erase_subset _ _).trans (erase_subset _ _))
  exact ⟨s,(hK _).mpr ⟨has,hbs,mem_sh.mpr ⟨by rw [card_insert_of_notMem has,hsc],
    _,hu,insert_subset ha hsu⟩,mem_sh.mpr ⟨by rw [card_insert_of_notMem hbs,hsc],
    _,hu,insert_subset hb hsu⟩⟩⟩

/-! Dimension one by exchanges -/

theorem pair_vc {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (a b : Fin n) :
    (𝒜.image (fun u => (u.erase a).erase b)).vcDim ≤ 𝒜.vcDim := by
  have h1 := peeled_vc 𝒜 a
  have h2 := peeled_vc (𝒜.image (fun u => u.erase a)) b
  rw [image_image] at h2
  exact Nat.le_trans h2 h1

theorem pair_one {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 1)
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) :
    𝒜.card ≤ (𝒜.biUnion id).card ∧
      (𝒜.card = (𝒜.biUnion id).card → ∃ t : Finset (Fin n),
        a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) := by
  obtain ⟨D,hD,hc,hd,_⟩ := swap_info ha he.1
  have hdc := vc_zero_card (hd 0 hv)
  let P := (𝒜.image (fun u => (u.erase a).erase b))
  have hp : P.vcDim ≤ 1 := Nat.le_trans (pair_vc 𝒜 a b) hv
  have hs : P.biUnion id ⊆ ((𝒜.biUnion id).erase a).erase b := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := support_iff.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    simp only [mem_erase] at hxu ⊢
    exact ⟨hxu.1,hxu.2.1,sub_support ht hxu.2.2⟩
  obtain ⟨hab,u,hu,hau,hbu⟩ := he
  have hpc := (one_vc_bound hp).trans (Nat.add_le_add_right (card_le_card hs) 1)
  have ha' := sub_support hu hau
  have hb' := mem_erase.mpr ⟨hab.symm,sub_support hu hbu⟩
  have ht := card_erase_add_one ha'
  have ht' := card_erase_add_one hb'
  change 𝒜.card = P.card + D.card at hc
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨t,(hD _).mp ht⟩

theorem one_bound {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 1) (hm : ∀ u ∈ 𝒜, 1 ≤ u.card) :
    𝒜.card ≤ (𝒜.biUnion id).card := by
  by_cases h : ∃ u ∈ 𝒜, 2 ≤ u.card
  · obtain ⟨u,hu,h2⟩ := h
    obtain ⟨a,ha',b,hb,hab⟩ := one_lt_card.mp h2
    exact (pair_one ha hv ⟨hab,u,hu,ha',hb⟩).1
  · rw [← one_card]
    apply card_le_card
    intro u hu
    exact mem_sh.mpr ⟨by have := hm u hu; by_contra hh; exact h ⟨u,hu,by omega⟩,
      u,hu,Subset.rfl⟩

theorem one_distance {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hv : 𝒜.vcDim ≤ 1) (hex : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) → ∃ t : Finset (Fin n),
      a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) :
    ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, ∀ x ∈ s, x ∉ t → ∀ y ∈ s, y ∉ t → x = y := by
  intro s hs t ht x hx hxt y hy hyt
  by_contra hne
  obtain ⟨v,hxv,hyv,hv₁,hv₂⟩ := hex x y ⟨hne,s,hs,hx,hy⟩
  have hh : 𝒜.Shatters {x,y} := by
    intro u hu
    have hu' : ∀ z ∈ u, z = x ∨ z = y := fun z hz => by simpa using hu hz
    by_cases hxu : x ∈ u
    · by_cases hyu : y ∈ u
      · refine ⟨s,hs,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      · refine ⟨insert x v,hv₁,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
    · by_cases hyu : y ∈ u
      · refine ⟨insert y v,hv₂,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      · refine ⟨t,ht,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
  have := hh.card_le_vcDim.trans hv
  simp [hne] at this

theorem each_direction {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hd : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, ∀ x ∈ s, x ∉ t → ∀ y ∈ s, y ∉ t → x = y)
    {s t : Finset (Fin n)} (hs : s ∈ 𝒜) (ht : t ∈ 𝒜) : s.card ≤ t.card := by
  by_cases h : s = t
  · rw [h]
  obtain ⟨x,hx,hxt⟩ := not_subset.mp (ha hs ht h)
  obtain ⟨y,hy,hys⟩ := not_subset.mp (ha ht hs (Ne.symm h))
  have hh : s.erase x ⊆ t.erase y := by
    intro z hz
    obtain ⟨hzx,hzs⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      by by_contra hzt; exact hzx (hd _ hs _ ht _ hzs hzt _ hx hxt)⟩
  have := card_le_card hh
  have := card_erase_add_one hx
  have := card_erase_add_one hy
  omega

theorem outside_unique {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hd : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, ∀ x ∈ s, x ∉ t → ∀ y ∈ s, y ∉ t → x = y) (hex : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) → ∃ t : Finset (Fin n),
      a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    {s : Finset (Fin n)} (hs : s ∈ 𝒜) (hm : 2 ≤ s.card) :
    ((𝒜.biUnion id) \ s).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz',hzs⟩ := mem_sdiff.mp hz
  obtain ⟨hw',hws⟩ := mem_sdiff.mp hw
  obtain ⟨B,hB,hzB⟩ := support_iff.mp hz'
  obtain ⟨C,hC,hwC⟩ := support_iff.mp hw'
  have hne : s ≠ B := by rintro rfl; contradiction
  obtain ⟨x,hxs,hxB⟩ := not_subset.mp (ha hs hB hne)
  by_contra hzw
  have hwB : w ∉ B := fun h => hzw (hd _ hB _ hs _ hzB hzs _ h hws)
  have hxC : x ∉ C := by
    intro h
    have hwx := hd _ hC _ hB _ hwC hwB _ h hxB
    exact hws (hwx.symm ▸ hxs)
  have hpos := card_erase_add_one hxs
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s.erase x).card by omega)
  obtain ⟨hyx,hys⟩ := mem_erase.mp hy
  have hyB : y ∈ B := by by_contra h; exact hyx (hd _ hs _ hB _ hys h _ hxs hxB)
  have hyC : y ∈ C := by by_contra h; exact hyx (hd _ hs _ hC _ hys h _ hxs hxC)
  obtain ⟨t,ht,_,_,hD⟩ := hex _ _ ⟨hyx,s,hs,hys,hxs⟩
  have hyD : y ∉ insert x t := by simp [hyx,ht]
  have hzD : z ∈ insert x t := by
    by_contra h
    exact hzs ((hd _ hB _ hD _ hzB h _ hyB hyD).symm ▸ hys)
  have hwD : w ∈ insert x t := by
    by_contra h
    exact hws ((hd _ hC _ hD _ hwC h _ hyC hyD).symm ▸ hys)
  exact hzw (hd _ hD _ hs _ hzD hzs _ hwD hws)

theorem one_all {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 1)
    (hm : ∀ u ∈ 𝒜, 2 ≤ u.card) : 𝒜.card ≤ (shadow n 1 𝒜).card ∧
      (𝒜.card = (shadow n 1 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ 1 < r ∧ Q.card = r + 1) := by
  refine ⟨by rw [one_card]; exact one_bound ha hv (fun u hu => le_trans (by decide : 1 ≤ 2) (hm u hu)),
    fun he => ?_,equal_of_layer⟩
  rw [one_card] at he
  have hex : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) → ∃ t : Finset (Fin n),
      a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜 :=
    fun _ _ e => (pair_one ha hv e).2 he
  have hd := one_distance hv hex
  obtain ⟨s,hs⟩ := hne
  have ht := hm s hs
  have hc : (𝒜.biUnion id).card = s.card + 1 := by
    have hh := outside_unique ha hd hex hs ht
    rw [card_sdiff_of_subset (sub_support hs)] at hh
    obtain ⟨a,h1,b,h2,hab⟩ := one_lt_card.mp ht
    obtain ⟨u,hau,_,_,hu⟩ := hex _ _ ⟨hab,s,hs,h1,h2⟩
    have hl := sub_support hu
    have he' := each_direction ha hd hs hu
    have hn : insert b u ≠ 𝒜.biUnion id := by
      intro h
      have ha' : a ∈ insert b u := h.symm ▸ sub_support hs h1
      simp [hab,hau] at ha'
    have := card_lt_card (ssubset_of_subset_of_ne hl hn)
    omega
  refine ⟨𝒜.biUnion id,s.card,?_,ht,hc⟩
  apply eq_of_subset_of_card_le
  · intro t ht
    exact mem_powersetCard.mpr ⟨sub_support ht,
      Nat.le_antisymm (each_direction ha hd ht hs) (each_direction ha hd hs ht)⟩
  · rw [card_powersetCard,he,hc]
    simp

/-! Marked vertices and the dimension-two estimate -/

theorem two_sauer {n : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ 2) :
    P.card ≤ 1 + (P.biUnion id).card + (shadow n 2 P).card := by
  have hs : P.shatterer ⊆ insert ∅ (shadow n 1 P ∪ shadow n 2 P) := by
    intro s hs
    have hh := mem_shatterer.mp hs
    have hc := hh.card_le_vcDim.trans hv
    rw [mem_insert,mem_union,mem_sh,mem_sh]
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
    · exact Or.inl (card_eq_zero.mp h)
    · exact Or.inr (Or.inl ⟨h,hh.exists_superset⟩)
    · exact Or.inr (Or.inr ⟨h,hh.exists_superset⟩)
  have h1 := card_le_card_shatterer P
  have h2 := card_le_card hs
  have h3 := card_insert_le ∅ (shadow n 1 P ∪ shadow n 2 P)
  have h4 := card_union_le (shadow n 1 P) (shadow n 2 P)
  rw [one_card] at h4
  omega

theorem neighbors {n : ℕ} (P : Finset (Finset (Fin n))) (z : Fin n) :
    ∃ N : Finset (Fin n), ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u := by
  refine ⟨univ.filter (fun w => w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u),?_⟩
  simp

theorem peel_counts {n : ℕ} {P : Finset (Finset (Fin n))} {N : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ P.biUnion id) (hN : ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u) :
    ((P.image (fun u => u.erase z)).biUnion id).card + 1 ≤ (P.biUnion id).card ∧
    (shadow n 2 (P.image (fun u => u.erase z))).card + N.card ≤ (shadow n 2 P).card := by
  let Q := (P.image (fun u => u.erase z))
  have hs : Q.biUnion id ⊆ (P.biUnion id).erase z := by
    intro w hw
    obtain ⟨u,hu,hwu⟩ := support_iff.mp hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨(mem_erase.mp hwu).1,sub_support hs (mem_erase.mp hwu).2⟩
  have hq : shadow n 2 Q ⊆ shadow n 2 P := by
    intro s h
    obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact mem_sh.mpr ⟨hc,u,hu,hst.trans (erase_subset _ _)⟩
  let E := N.image (fun w => ({z,w} : Finset (Fin n)))
  have he : E ⊆ shadow n 2 P := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨hne,u,hu,hzu,hwu⟩ := (hN _).mp hw
    exact mem_sh.mpr ⟨by simp [hne.symm],u,hu,insert_subset hzu (singleton_subset_iff.mpr hwu)⟩
  have hd : Disjoint (shadow n 2 Q) E := by
    apply disjoint_left.mpr
    intro s h h'
    obtain ⟨w,_,rfl⟩ := mem_image.mp h'
    obtain ⟨_,t,ht,hst⟩ := mem_sh.mp h
    exact (mem_peeled.mp ht).1 (hst (mem_insert_self z _))
  have hh : E.card = N.card := by
    apply card_image_iff.mpr
    intro x hx y _ hxy
    change ({z,x} : Finset (Fin n)) = {z,y} at hxy
    have hx' : x ∈ ({z,y} : Finset (Fin n)) :=
      hxy ▸ (show x ∈ ({z,x} : Finset (Fin n)) by simp)
    simpa [(hN x).mp hx |>.1] using hx'
  have he' := card_le_card (union_subset hq he)
  rw [card_union_of_disjoint hd,hh] at he'
  refine ⟨?_,he'⟩
  exact (Nat.add_le_add_right (card_le_card hs) 1).trans_eq (card_erase_add_one hz)

theorem peeled_mark {n : ℕ} {P : Finset (Finset (Fin n))} {B N : Finset (Fin n)} {z : Fin n}
    (hb : B ⊆ P.biUnion id) (hN : ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u) (hm : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t) :
    let C := (B \ N).erase z
    C ⊆ (P.image (fun u => u.erase z)).biUnion id ∧ (∀ w ∈ C, ∀ s ∈ (P.image (fun u => u.erase z)), w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ (P.image (fun u => u.erase z)), s ⊆ t → s = t) := by
  intro C
  have move : ∀ w ∈ C, ∀ s ∈ (P.image (fun u => u.erase z)), w ∈ s → s ∈ P := by
    intro w hw s hs hws
    obtain ⟨hwz,h⟩ := mem_erase.mp hw
    rcases (mem_peeled.mp hs).2 with h'|h'
    · exact h'
    · exact False.elim ((mem_sdiff.mp h).2
        ((hN w).mpr ⟨hwz,_,h',mem_insert_self _ _,mem_insert_of_mem hws⟩))
  constructor
  · intro w hw
    obtain ⟨hwz,h⟩ := mem_erase.mp hw
    obtain ⟨u,hu,hwu⟩ := support_iff.mp (hb (mem_sdiff.mp h).1)
    exact support_iff.mpr ⟨u.erase z,mem_image_of_mem _ hu,mem_erase.mpr ⟨hwz,hwu⟩⟩
  · intro w hw s hs hws
    have h := hm w (mem_sdiff.mp (mem_erase.mp hw).2).1 s (move w hw s hs hws) hws
    exact ⟨h.1,fun t ht hst => h.2 t (move w hw t ht (hst hws)) hst⟩

theorem marked_duplicates {n : ℕ} {P D : Finset (Finset (Fin n))} {B N : Finset (Fin n)} {z : Fin n}
    (hv : P.vcDim ≤ 2) (hz : z ∈ B) (hN : ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u)
    (hm : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t) (hD : ∀ t, t ∈ D ↔ z ∉ t ∧ t ∈ P ∧ insert z t ∈ P) :
    D.card ≤ (N \ B).card := by
  have hd : IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) := by
    intro s hs t ht hne hst
    obtain ⟨hzs,_,his⟩ := (hD _).mp hs
    obtain ⟨hzt,_,hit⟩ := (hD _).mp ht
    have hh := (hm z hz _ his (mem_insert_self z s)).2 _ hit (insert_subset_insert z hst)
    apply hne
    simpa only [erase_insert hzs, erase_insert hzt] using congrArg (fun u : Finset (Fin n) => u.erase z) hh
  have hs : ∀ t ∈ D, 1 ≤ t.card := by
    intro t ht
    obtain ⟨hzt,_,hit⟩ := (hD _).mp ht
    have h := (hm z hz _ hit (mem_insert_self _ _)).1
    rw [card_insert_of_notMem hzt] at h
    omega
  apply (one_bound hd (duplicates_vc hD hv) hs).trans
  apply card_le_card
  intro w hw
  obtain ⟨t,ht,hwt⟩ := support_iff.mp hw
  obtain ⟨hzt,h,hi⟩ := (hD _).mp ht
  refine mem_sdiff.mpr ⟨(hN _).mpr ⟨by rintro rfl; contradiction,
    _,hi,mem_insert_self _ _,mem_insert_of_mem hwt⟩,?_⟩
  intro hwb
  have hh := (hm w hwb _ h hwt).2 _ hi (subset_insert _ _)
  exact hzt (hh.symm ▸ mem_insert_self _ _)

theorem marked_count {n : ℕ} {P : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hv : P.vcDim ≤ 2) (hb : B ⊆ P.biUnion id) (hm : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t) :
    P.card + B.card ≤ 1 + (P.biUnion id).card + (shadow n 2 P).card := by
  induction B using Finset.strongInductionOn generalizing P with
  | _ B ih =>
    rcases eq_empty_or_nonempty B with rfl|⟨z,hz⟩
    · simpa using two_sauer hv
    obtain ⟨N,hN⟩ := neighbors P z
    obtain ⟨D,hD⟩ := get_dups P z
    have hh := marked_duplicates hv hz hN hm hD
    have hdc := duplicates_count hD
    obtain ⟨h1,h2⟩ := peel_counts (hb hz) hN
    obtain ⟨h3,h4⟩ := peeled_mark hb hN hm
    have hlt : (B \ N).erase z ⊂ B := by
      refine ⟨(erase_subset _ _).trans sdiff_subset,?_⟩
      intro h
      exact notMem_erase _ _ (h hz)
    have hi := ih _ hlt (Nat.le_trans (peeled_vc P z) hv) h3 h4
    have h5 := card_erase_add_one (mem_sdiff.mpr
      ⟨hz,show z ∉ N from fun h => ((hN _).mp h).1 rfl⟩)
    have h6 := card_sdiff_add_card_inter B N
    have h7 := card_sdiff_add_card_inter N B
    rw [inter_comm N] at h7
    omega

theorem proj_sh_sub {n d : ℕ} (𝒜 : Finset (Finset (Fin n))) (a b : Fin n) :
    shadow n d (𝒜.image (fun u => (u.erase a).erase b)) ⊆ ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)) := by
  intro s hs
  obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have ha : a ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hst h)).2
  have hb : b ∉ s := fun h => notMem_erase _ _ (hst h)
  exact mem_image.mpr ⟨s,mem_sh.mpr
    ⟨hc,u,hu,hst.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,
    by rw [erase_eq_of_notMem ha,erase_eq_of_notMem hb]⟩

theorem mark_of_missing {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hm : ∀ u ∈ 𝒜, 3 ≤ u.card)
    {w : Fin n} (hw : ({w} : Finset (Fin n)) ∉ ((shadow n 2 𝒜).image (fun u => (u.erase a).erase b)))
    {s : Finset (Fin n)} (hs : s ∈ (𝒜.image (fun u => (u.erase a).erase b))) (hws : w ∈ s) :
    2 ≤ s.card ∧ ∀ t ∈ (𝒜.image (fun u => (u.erase a).erase b)), s ⊆ t → s = t := by
  have up : ∀ t ∈ (𝒜.image (fun u => (u.erase a).erase b)), w ∈ t → t ∈ 𝒜 := by
    intro t ht hwt
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hwb,h'⟩ := mem_erase.mp hwt
    obtain ⟨hwa,hwu⟩ := mem_erase.mp h'
    by_cases hau : a ∈ u
    · exfalso
      apply hw
      exact mem_image.mpr ⟨{a,w},mem_sh.mpr ⟨by simp [hwa.symm],u,hu,
        insert_subset hau (singleton_subset_iff.mpr hwu)⟩,by
          rw [erase_insert (by simpa using hwa.symm : a ∉ ({w} : Finset (Fin n)))]
          exact erase_eq_of_notMem (by simpa using hwb.symm)⟩
    rw [erase_eq_of_notMem hau]
    by_cases hbu : b ∈ u
    · exfalso
      apply hw
      exact mem_image.mpr ⟨{b,w},mem_sh.mpr ⟨by simp [hwb.symm],u,hu,
        insert_subset hbu (singleton_subset_iff.mpr hwu)⟩,by
          have hne : a ≠ b := by rintro rfl; contradiction
          rw [erase_eq_of_notMem (by simp [hne,hwa.symm] : a ∉ ({b,w} : Finset (Fin n)))]
          exact erase_insert (by simpa using hwb.symm)⟩
    rwa [erase_eq_of_notMem hbu]
  exact ⟨Nat.le_trans (by decide) (hm s (up _ hs hws)),fun t ht hst =>
    ha.eq (up _ hs hws) (up _ ht (hst hws)) hst⟩

theorem pair_two {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 2)
    (hm : ∀ u ∈ 𝒜, 3 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) :
    (𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n 2 𝒜).image (fun u => (u.erase a).erase b)).card := by
  let P := (𝒜.image (fun u => (u.erase a).erase b))
  let C := ((shadow n 2 𝒜).image (fun u => (u.erase a).erase b))
  let X := (P.biUnion id).filter (fun w => ({w} : Finset (Fin n)) ∈ C)
  let B := P.biUnion id \ X
  have hb : B ⊆ P.biUnion id := sdiff_subset
  have hb' : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t := by
    intro w hw s hs hws
    have hw' := mem_sdiff.mp hw
    exact mark_of_missing ha hm (fun h => hw'.2 (mem_filter.mpr ⟨hw'.1,h⟩)) hs hws
  have hpc := marked_count (Nat.le_trans (pair_vc 𝒜 a b) hv) hb hb'
  have hx : X ⊆ P.biUnion id := filter_subset _ _
  have hbc : B.card = (P.biUnion id).card - X.card := card_sdiff_of_subset hx
  let E := X.image (fun w => ({w} : Finset (Fin n)))
  have hEc : E.card = X.card := card_image_of_injective _ (fun _ _ h => singleton_injective h)
  have hE : E ⊆ C := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hw).2
  have hEc' : ∀ u ∈ E, u.card = 1 := by
    intro u hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact card_singleton _
  have hd : Disjoint E (shadow n 2 P) := by
    apply disjoint_left.mpr
    intro s hs hs'
    have := hEc' s hs
    have := (mem_sh.mp hs').1
    omega
  have hem : ∅ ∈ C := by
    obtain ⟨hab,u,hu,hau,hbu⟩ := he
    exact mem_image.mpr ⟨{a,b},mem_sh.mpr ⟨by simp [hab],u,hu,
      insert_subset hau (singleton_subset_iff.mpr hbu)⟩,by simp [hab]⟩
  have h0 : ∅ ∉ E ∪ shadow n 2 P := by
    rw [mem_union,mem_sh]
    simp only [card_empty]
    have h : ∅ ∉ E := by intro h; simpa using hEc' _ h
    simp [h]
  have hl := card_le_card (insert_subset hem (union_subset hE (proj_sh_sub 𝒜 a b)))
  rw [card_insert_of_notMem h0,card_union_of_disjoint hd,hEc] at hl
  change P.card + B.card ≤ 1 + (P.biUnion id).card + (shadow n 2 P).card at hpc
  change P.card ≤ C.card
  omega

/-! Complete layers and propagation of exchanges -/

theorem layer_trace {n r d : ℕ} {Q T Y : Finset (Fin n)}
    (hr : d < r) (hq : Q.card = r+d) (ht : T ⊆ Q) (hc : T.card = d+1)
    (hy : Y ⊆ T) (hne : Y.Nonempty) :
    ∃ u ∈ Q.powersetCard r, T ∩ u = Y := by
  have h1 : Y.card ≤ r := by have := card_le_card hy; omega
  have h2 : r ≤ (Y ∪ (Q \ T)).card := by
    have hd : Disjoint Y (Q \ T) := disjoint_left.mpr
      (fun _ hx hx' => (mem_sdiff.mp hx').2 (hy hx))
    rw [card_union_of_disjoint hd,card_sdiff_of_subset ht]
    have := card_pos.mpr hne
    omega
  obtain ⟨u,hyu,hu,huc⟩ := exists_subsuperset_card_eq subset_union_left h1 h2
  refine ⟨u,mem_powersetCard.mpr ⟨hu.trans (union_subset (hy.trans ht) sdiff_subset),huc⟩,?_⟩
  apply Subset.antisymm _ (subset_inter hy hyu)
  intro z hz
  rcases mem_union.mp (hu (mem_inter.mp hz).2) with h|h
  · exact h
  · exact False.elim ((mem_sdiff.mp h).2 (mem_inter.mp hz).1)

theorem close_layer {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d)
    (hr : d < r) (hq : Q.card = r+d) (hin : Q.powersetCard r ⊆ 𝒜) :
    𝒜 = Q.powersetCard r := by
  apply Subset.antisymm _ hin
  intro u hu
  by_cases h : r ≤ (Q ∩ u).card
  · obtain ⟨s,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) h
    have hs' := mem_powersetCard.mpr ⟨hs.trans inter_subset_left,hsc⟩
    exact (ha.eq (hin hs') hu (hs.trans inter_subset_right)) ▸ hs'
  have hq' : d+1 ≤ (Q \ u).card := by
    have := card_sdiff_add_card_inter Q u
    omega
  obtain ⟨T,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hq'
  have hs : 𝒜.Shatters T := by
    intro Y hy
    rcases eq_empty_or_nonempty Y with rfl|hne
    · refine ⟨u,hu,eq_empty_iff_forall_notMem.mpr ?_⟩
      intro x hx
      exact (mem_sdiff.mp (ht (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    · obtain ⟨v,hv',he⟩ := layer_trace hr hq (ht.trans sdiff_subset) htc hy hne
      exact ⟨v,hin hv',he⟩
  have := hs.card_le_vcDim.trans hv
  omega

theorem grow_point {n r : ℕ} {Q : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ Q) (hr : 1 ≤ r) (hq : r ≤ Q.card) :
    ∃ s ∈ Q.powersetCard r, z ∈ s := by
  obtain ⟨s,hzs,hs,hsc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz)
    (by rwa [card_singleton]) hq
  exact ⟨s,mem_powersetCard.mpr ⟨hs,hsc⟩,singleton_subset_iff.mp hzs⟩

theorem lift_side {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q t : Finset (Fin n)} {a : Fin n}
    (hs : ∀ u ∈ Q.powersetCard r, insert a u ∈ 𝒜) (ha : a ∉ Q)
    (hr : d ≤ r) (hq : r ≤ Q.card) (ht : t ⊆ Q) (hc : t.card = d) :
    insert a t ∈ shadow n (d+1) 𝒜 := by
  obtain ⟨u,htu,hu,huc⟩ := exists_subsuperset_card_eq ht (hc ▸ hr) hq
  have hat : a ∉ t := fun h => ha (ht h)
  exact mem_sh.mpr ⟨by rw [card_insert_of_notMem hat,hc],_,
    hs _ (mem_powersetCard.mpr ⟨hu,huc⟩),insert_subset_insert _ htu⟩

theorem common_sample {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q) :
    ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u ∧ ∃ t ∈ Q.powersetCard d, t ⊆ u := by
  obtain ⟨hab,u,hu,hau,hbu⟩ := he
  have h1 : b ∈ u.erase a := mem_erase.mpr ⟨hab.symm,hbu⟩
  have h2 : d ≤ ((u.erase a).erase b).card := by
    rw [card_erase_of_mem h1,card_erase_of_mem hau]
    have := hm _ hu
    omega
  obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) h2
  have htu := ht.trans ((erase_subset _ _).trans (erase_subset _ _))
  have ha : a ∉ t := fun h => notMem_erase _ _ (mem_erase.mp (ht h)).2
  have hb : b ∉ t := fun h => notMem_erase _ _ (ht h)
  refine ⟨u,hu,hau,hbu,t,mem_powersetCard.mpr ⟨hk t ha hb ?_ ?_,htc⟩,htu⟩
  · exact mem_sh.mpr ⟨by rw [card_insert_of_notMem ha,htc],u,hu,insert_subset hau htu⟩
  · exact mem_sh.mpr ⟨by rw [card_insert_of_notMem hb,htc],u,hu,insert_subset hbu htu⟩

theorem core_inclusion {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q R : Finset (Fin n)} {a b c : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d) (ha : a ∉ Q) (hc : c ∈ Q)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hk' : ∀ t, a ∉ t → c ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert c t ∈ shadow n (d+1) 𝒜 → t ⊆ R) : Q.erase c ⊆ R := by
  intro z hz
  obtain ⟨s,hss,hzs⟩ := grow_point hz hd (by rw [card_erase_of_mem hc]; omega)
  obtain ⟨hsq,hsc⟩ := mem_powersetCard.mp hss
  have hsub := hsq.trans (erase_subset _ _)
  have hcs : c ∉ s := fun h => notMem_erase _ _ (hsq h)
  have has : a ∉ s := fun h => ha (hsub h)
  apply hk' s has hcs _ _ hzs
  · exact lift_side (fun u hu => (hs u hu).1) ha hr.le (by omega) hsub hsc
  · have hcc : (insert c s).card = d+1 := by rw [card_insert_of_notMem hcs,hsc]
    obtain ⟨t,hst,ht,htc⟩ := exists_subsuperset_card_eq (insert_subset hc hsub)
      (show (insert c s).card ≤ r by omega) (by omega)
    exact mem_sh.mpr ⟨hcc,_,(hs _ (mem_powersetCard.mpr ⟨ht,htc⟩)).2,
      hst.trans (subset_insert _ _)⟩

theorem other_point {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q R : Finset (Fin n)} {a b c : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hc : c ∈ Q)
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)
    (hk' : ∀ t, a ∉ t → c ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert c t ∈ shadow n (d+1) 𝒜 → t ⊆ R) : b ∈ R := by
  have hab := he.1
  obtain ⟨u,hu,hau,hbu,t,ht,htu⟩ := common_sample he hm hk
  obtain ⟨htq,htc⟩ := mem_powersetCard.mp ht
  have hl : d-1 ≤ (t.erase c).card := by
    by_cases h : c ∈ t
    · rw [card_erase_of_mem h,htc]
    · rw [erase_eq_of_notMem h,htc]
      omega
  obtain ⟨s,_,hss,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hl
  have hst := hss.trans (erase_subset _ _)
  have hsq := hst.trans htq
  have hcs : c ∉ s := fun h => notMem_erase _ _ (hss h)
  have has : a ∉ s := fun h => ha (hsq h)
  have hbs : b ∉ s := fun h => hb (hsq h)
  have hcb : c ≠ b := by rintro rfl; contradiction
  have h1 : a ∉ insert b s := by simp [hab,has]
  have h2 : c ∉ insert b s := by simp [hcb,hcs]
  have h3 : (insert b s).card = d := by rw [card_insert_of_notMem hbs]; omega
  apply hk' _ h1 h2 _ _ (mem_insert_self _ _)
  · exact mem_sh.mpr ⟨by rw [card_insert_of_notMem h1,h3],u,hu,
      insert_subset hau (insert_subset hbu (hst.trans htu))⟩
  · rw [insert_comm]
    exact lift_side (fun u hu' => (hs u hu').2) hb hr.le (by omega)
      (insert_subset hc hsq) (by rw [card_insert_of_notMem hcs]; omega)

theorem transfer_link {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b c : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hc : c ∈ Q) (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)
    (hl : (a ≠ c ∧ ∃ u ∈ 𝒜, a ∈ u ∧ c ∈ u) →
      ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ a ∉ R ∧ c ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert a t ∈ 𝒜 ∧ insert c t ∈ 𝒜) ∧
    (∀ t, a ∉ t → c ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert c t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) :
    ∀ t ∈ (insert b (Q.erase c)).powersetCard r, insert a t ∈ 𝒜 ∧ insert c t ∈ 𝒜 := by
  obtain ⟨s,hss,hcs⟩ := grow_point hc (show 1 ≤ r by omega) (by omega)
  have hac : a ≠ c := by rintro rfl; contradiction
  obtain ⟨R,k,_,hR,haR,_,hs',hk'⟩ := hl
    ⟨hac,_,(hs _ hss).1,mem_insert_self _ _,mem_insert_of_mem hcs⟩
  have hsub := core_inclusion hd hr hq ha hc hs hk'
  have hbR := other_point hd hr hq ha hb hc he hm hs hk hk'
  have hfull := insert_subset hbR hsub
  have hq' := card_erase_add_one hc
  have hnb : b ∉ Q.erase c := fun h => hb (mem_erase.mp h).2
  have hsize := card_insert_of_notMem hnb
  have hlr := card_le_card hfull
  have hkr : r = k := by
    obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
      (show r ≤ (Q.erase c).card by omega)
    obtain ⟨u,htu,hu,huc⟩ := exists_subsuperset_card_eq (ht.trans hsub)
      (show t.card ≤ k by omega) (by omega)
    have heq := hA.eq (hs t (mem_powersetCard.mpr ⟨ht.trans (erase_subset _ _),htc⟩)).1
      (hs' u (mem_powersetCard.mpr ⟨hu,huc⟩)).1 (insert_subset_insert a htu)
    have hh := congrArg Finset.card heq
    rw [card_insert_of_notMem (fun h => haR (hsub (ht h))),
      card_insert_of_notMem (fun h => haR (hu h))] at hh
    omega
  have hh := eq_of_subset_of_card_le hfull (by omega)
  rw [hh,hkr]
  exact hs'

theorem cover_from_links {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d) (ha : a ∉ Q)
    (hl : ∀ c ∈ Q, ∀ t ∈ (insert b (Q.erase c)).powersetCard r, insert a t ∈ 𝒜 ∧ insert c t ∈ 𝒜) :
    (insert a (insert b Q)).powersetCard (r+1) ⊆ 𝒜 := by
  intro s hs
  obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hs
  by_cases has : a ∈ s
  · have hx : ¬ Q ⊆ s := by
      intro h
      have h1 := card_le_card (insert_subset has h)
      rw [card_insert_of_notMem ha] at h1
      omega
    obtain ⟨c,hc,hcs⟩ := not_subset.mp hx
    have hsub : s.erase a ⊆ insert b (Q.erase c) := by
      intro z hz
      obtain ⟨hza,hzs⟩ := mem_erase.mp hz
      have h := hsu hzs
      simp only [mem_insert,mem_erase] at h ⊢
      grind
    have hcard : (s.erase a).card = r := by rw [card_erase_of_mem has,hsc]; omega
    have := (hl _ hc _ (mem_powersetCard.mpr ⟨hsub,hcard⟩)).1
    rwa [insert_erase has] at this
  · have hx : ∃ c ∈ Q, c ∈ s := by
      by_contra! h
      have hsub : s ⊆ {b} := by
        intro z hz
        have hh := hsu hz
        simp only [mem_insert,mem_singleton] at hh ⊢
        grind
      have hh := card_le_card hsub
      rw [card_singleton] at hh
      omega
    obtain ⟨c,hc,hcs⟩ := hx
    have hsub : s.erase c ⊆ insert b (Q.erase c) := by
      intro z hz
      obtain ⟨hzc,hzs⟩ := mem_erase.mp hz
      have h := hsu hzs
      simp only [mem_insert,mem_erase] at h ⊢
      grind
    have hcard : (s.erase c).card = r := by rw [card_erase_of_mem hcs,hsc]; omega
    have := (hl _ hc _ (mem_powersetCard.mpr ⟨hsub,hcard⟩)).2
    rwa [insert_erase hcs] at this

theorem star_layer {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u)
    (hl : ∀ b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) →
      ∃ (Q : Finset (Fin n)) (r : ℕ), d < r ∧ Q.card = r + d ∧ a ∉ Q ∧ b ∉ Q ∧
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) ∧
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)) : ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1) := by
  obtain ⟨Q,r,hr,hq,haQ,hbQ,hs,hk⟩ := hl b he
  have habe : a ∉ insert b Q := by simp [he.1,haQ]
  have hsize : (insert a (insert b Q)).card = r+1+(d+1) := by
    rw [card_insert_of_notMem habe,card_insert_of_notMem hbQ,hq]
    omega
  refine ⟨insert a (insert b Q),r+1,?_,by omega,hsize⟩
  exact close_layer ha hv (by omega) hsize (cover_from_links hd hr hq haQ
    (fun c hc => transfer_link hd hr hq haQ hbQ hc ha he hm hs hk (hl c)))

/-! A one-vertex average suffices under dimension induction -/

theorem saturated_link {n d : ℕ} {𝒜 D K : Finset (Finset (Fin n))} {a b : Fin n}
    (hd : 1 ≤ d) (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u)
    (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) (hK : ∀ T, T ∈ K ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ shadow n (d+1) 𝒜 ∧ insert b T ∈ shadow n (d+1) 𝒜) :
    D.card ≤ K.card ∧ (K.card ≤ D.card →
      ∃ (Q : Finset (Fin n)) (r : ℕ), d < r ∧ Q.card = r + d ∧ a ∉ Q ∧ b ∉ Q ∧
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) ∧
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)) := by
  obtain ⟨E,hE,_,hEv,hEa⟩ := swap_info hA he.1
  have heq : E = D := by ext t; rw [hE,hD]
  subst E
  have hkn := swap_shadow_nonempty hK he hm
  rcases eq_empty_or_nonempty D with h|hne
  · have h1 := card_pos.mpr hkn
    have h0 : D.card = 0 := by simp [h]
    exact ⟨by omega,fun h' => False.elim (by omega)⟩
  have hmin := swap_min hD hm
  obtain ⟨hle,hiff⟩ := ih D a b he.1 hD hne hEa (hEv d hv) hmin
  have hs := swap_sh_sub hD hK
  have hsk := card_le_card hs
  refine ⟨hle.trans hsk,fun hkd => ?_⟩
  have hKe := eq_of_subset_of_card_le hs (hkd.trans hle)
  obtain ⟨Q,r,hDQ,hr,hq⟩ := hiff.mp (Nat.le_antisymm hle (hsk.trans hkd))
  have hKQ : K = Q.powersetCard d := by
    rw [← hKe,hDQ,full_layer_shadow Q hr.le (by omega)]
  have hav : ∀ z ∈ Q, z ≠ a ∧ z ≠ b := by
    intro z hz
    obtain ⟨s,hs,hzs⟩ := grow_point hz hd (by omega)
    rw [← hKQ] at hs
    obtain ⟨ha,hb,_⟩ := (hK _).mp hs
    exact ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩
  refine ⟨Q,r,hr,hq,fun h => (hav a h).1 rfl,fun h => (hav b h).2 rfl,?_,?_⟩
  · intro t ht
    rw [← hDQ] at ht
    exact ((hD _).mp ht).2.2
  · intro t hat hbt ht ht'
    have hk := (hK _).mpr ⟨hat,hbt,ht,ht'⟩
    rw [hKQ] at hk
    exact (mem_powersetCard.mp hk).1

theorem pair_comparison {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u)
    (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (hl : (shadow n (d+1) 𝒜).card ≤ 𝒜.card) :
    ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card ≤ (𝒜.image (fun u => (u.erase a).erase b)).card ∧
    ((𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card →
      ∃ (Q : Finset (Fin n)) (r : ℕ), d < r ∧ Q.card = r + d ∧ a ∉ Q ∧ b ∉ Q ∧
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) ∧
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)) := by
  obtain ⟨D,hD,h1,_⟩ := swap_info ha he.1
  obtain ⟨K,hK,h2,_⟩ := swap_info (sh_anti (d := d+1) 𝒜) he.1
  obtain ⟨h3,h4⟩ := saturated_link hd ha hv hm he ih hD hK
  exact ⟨by omega,fun h => h4 (by omega)⟩

theorem star_bound {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (havg : ∃ (a : Fin n) (B : Finset (Fin n)), B.Nonempty ∧
    (∀ b, b ∈ B ↔ a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) ∧
    (∑ b ∈ B, (𝒜.image (fun u => (u.erase a).erase b)).card) ≤
      ∑ b ∈ B, ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card) :
    𝒜.card ≤ (shadow n (d+1) 𝒜).card ∧
      (𝒜.card = (shadow n (d+1) 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1)) := by
  rcases lt_or_ge 𝒜.card (shadow n (d+1) 𝒜).card with h|h
  · exact ⟨h.le,fun he => False.elim (h.ne he),equal_of_layer⟩
  obtain ⟨a,B,⟨b,hb⟩,he,havg⟩ := havg
  have hh := star_layer hd ha hv hm ((he _).mp hb) (by
    intro c hc
    apply (pair_comparison hd ha hv hm hc ih h).2
    by_contra! hlt
    exact havg.not_gt (sum_lt_sum
      (fun u hu => (pair_comparison hd ha hv hm ((he u).mp hu) ih h).1)
      ⟨c,(he _).mpr hc,hlt⟩))
  exact ⟨(equal_of_layer hh).le,fun _ => hh,equal_of_layer⟩

theorem pointwise_to_star {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hne : 𝒜.Nonempty) (hm : ∀ u ∈ 𝒜, 2 ≤ u.card)
    (hb : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) →
      (𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)).card) :
    ∃ (a : Fin n) (B : Finset (Fin n)), B.Nonempty ∧
    (∀ b, b ∈ B ↔ a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) ∧
    (∑ b ∈ B, (𝒜.image (fun u => (u.erase a).erase b)).card) ≤
      ∑ b ∈ B, ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)).card := by
  obtain ⟨a,b,he⟩ := has_edge hne hm
  obtain ⟨B,hB⟩ := neighbors 𝒜 a
  have hB' : ∀ c, c ∈ B ↔ a ≠ c ∧ ∃ u ∈ 𝒜, a ∈ u ∧ c ∈ u := by
    intro c
    rw [hB,ne_comm]
  exact ⟨a,B,⟨b,(hB' _).mpr he⟩,hB',sum_le_sum (fun c hc => hb _ _ ((hB' _).mp hc))⟩

theorem two_all {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 2)
    (hm : ∀ u ∈ 𝒜, 3 ≤ u.card) : 𝒜.card ≤ (shadow n 2 𝒜).card ∧
      (𝒜.card = (shadow n 2 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ 2 < r ∧ Q.card = r + 2) := by
  exact star_bound (d := 1) (by decide) ha hv hm (fun _ _ _ _ _ => one_all)
    (pointwise_to_star hne (fun u hu => Nat.le_trans (by decide) (hm u hu))
      (fun _ _ he => pair_two ha hv hm he))

/-! Interpolation with an upward closed set of tests -/

theorem trace_step {n : ℕ} {P : Finset (Finset (Fin n))} (f : ↥P → ℚ)
    {T Y : Finset (Fin n)} {x : Fin n} (hx : x ∈ T) (hxy : x ∉ Y) :
    (∑ u : ↥P, if (T.erase x) ∩ u.val = Y then f u else 0) =
      (∑ u : ↥P, if T ∩ u.val = Y then f u else 0) + (∑ u : ↥P, if T ∩ u.val = insert x Y then f u else 0) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases hxu : x ∈ u.val
  · have h1 : T ∩ u.val ≠ Y := fun h =>
      hxy (h ▸ mem_inter.mpr ⟨hx,hxu⟩)
    have h2 : T.erase x ∩ u.val = Y ↔ T ∩ u.val = insert x Y := by
      have h : T.erase x ∩ u.val = (T ∩ u.val).erase x := by
        ext w
        simp only [mem_erase,mem_inter]
        tauto
      rw [h]
      constructor
      · intro hh
        rw [← hh,insert_erase (mem_inter.mpr ⟨hx,hxu⟩)]
      · intro hh
        rw [hh,erase_insert hxy]
    simp only [h2,if_neg h1,zero_add]
  · have h1 : T ∩ u.val ≠ insert x Y := fun h =>
      hxu (mem_inter.mp (h.symm ▸ mem_insert_self x Y)).2
    have h2 : T.erase x ∩ u.val = T ∩ u.val := by
      ext w
      simp only [mem_erase,mem_inter]
      grind
    rw [h2,if_neg h1,add_zero]

theorem upward_equiv {n : ℕ} {P : Finset (Finset (Fin n))} (f : ↥P → ℚ)
    (Bad : Finset (Fin n) → Prop) (hup : ∀ Y Z, Y ⊆ Z → Bad Y → Bad Z)
    {T : Finset (Fin n)}
    (hsm : ∀ U, U ⊂ T → ∀ Y, Y ⊆ U → Bad Y → (∑ u : ↥P, if U ∩ u.val = Y then f u else 0) = 0) :
    ∀ Y, Y ⊆ T → Bad Y → ((∑ u : ↥P, if T ∩ u.val = Y then f u else 0) = 0 ↔ (∑ u : ↥P, if T ∩ u.val = T then f u else 0) = 0) := by
  intro Y
  refine strongDownwardInductionOn (n := n)
    (p := fun Z => Z ⊆ T → Bad Z → ((∑ u : ↥P, if T ∩ u.val = Z then f u else 0) = 0 ↔ (∑ u : ↥P, if T ∩ u.val = T then f u else 0) = 0))
    Y ?_ (card_le_univ Y |>.trans_eq (Fintype.card_fin n))
  intro Z ih _ hZ hb
  by_cases h : T ⊆ Z
  · rw [Subset.antisymm hZ h]
  obtain ⟨x,hx,hxz⟩ := not_subset.mp h
  have hz : Z ⊆ T.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hZ hy⟩
  have ee := hsm _ (erase_ssubset hx) Z hz hb
  rw [trace_step f hx hxz] at ee
  have hi : Z ⊂ insert x Z :=
    ⟨subset_insert _ _,fun hs => hxz (hs (mem_insert_self _ _))⟩
  have hn : (insert x Z).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [← ih hn hi (insert_subset hx hZ) (hup _ _ (subset_insert _ _) hb)]
  exact ⟨fun h' => by rw [h',zero_add] at ee; exact ee,
    fun h' => by rw [h',add_zero] at ee; exact ee⟩

theorem upward_trace {n d : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ d)
    (f : ↥P → ℚ) (X : Finset (Fin n))
    (Bad : Finset (Fin n) → Prop) (hup : ∀ Y Z, Y ⊆ Z → Bad Y → Bad Z)
    (hreal : ∀ Y, Y ⊆ X → ¬ Bad Y → ∃ u ∈ P, X ∩ u = Y)
    (hl : ∀ t : Finset (Fin n), t ⊆ X → Bad t → t.card ≤ d →
      (∑ u : ↥P, if t ⊆ u.val then f u else 0) = 0) :
    ∀ T, T ⊆ X → ∀ Y, Y ⊆ T → Bad Y → (∑ u : ↥P, if T ∩ u.val = Y then f u else 0) = 0 := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih' =>
    intro hTX Y hy hb
    have ih := fun U (hU : U ⊂ T) => ih' U hU (hU.1.trans hTX)
    apply (upward_equiv f Bad hup ih Y hy hb).mpr
    by_cases hc : T.card ≤ d
    · simpa only [inter_eq_left] using hl T hTX (hup _ _ hy hb) hc
    have hn : ¬ P.Shatters T := fun h => hc (h.card_le_vcDim.trans hv)
    unfold Finset.Shatters at hn
    push Not at hn
    obtain ⟨U,hU,hu⟩ := hn
    have hbU : Bad U := by
      by_contra h
      obtain ⟨v,hv',he⟩ := hreal _ (hU.trans hTX) h
      apply hu v hv'
      calc
        T ∩ v = (T ∩ X) ∩ v := by rw [inter_eq_left.mpr hTX]
        _ = U := by rw [inter_assoc,he,inter_eq_right.mpr hU]
    apply (upward_equiv f Bad hup ih U hU hbU).mp
    exact sum_eq_zero (fun u _ => if_neg (hu _ u.property))

theorem trace_all {n d : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ d) (f : ↥P → ℚ)
  (X : Finset (Fin n)) (hl : ∀ t : Finset (Fin n), t ⊆ X → t.card ≤ d →
    (∑ u : ↥P, if t ⊆ u.val then f u else 0) = 0) :
  ∀ T, T ⊆ X → ∀ Y, Y ⊆ T → (∑ u : ↥P, if T ∩ u.val = Y then f u else 0) = 0 := by
  intro T hT Y hY
  exact upward_trace hv f X (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ h => False.elim (h trivial)) (fun t ht _ => hl t ht)
    T hT Y hY trivial

theorem interpolate {n d : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ d) (f : ↥P → ℚ)
    (hl : ∀ t : Finset (Fin n), t.card ≤ d →
      (∑ u : ↥P, if t ⊆ u.val then f u else 0) = 0) : f = 0 := by
  have ht := trace_all hv f univ (fun t _ => hl t) univ (subset_univ _)
  funext u
  have h := ht u.val (subset_univ _)
  simp only [univ_inter,← Subtype.ext_iff,Fintype.sum_ite_eq'] at h
  exact h

/-! Compressing the incidence matrix -/

theorem containing_count {n d : ℕ} {u t : Finset (Fin n)}
    (ht : t.card ≤ d) (hu : t ⊆ u) :
    ((u.powersetCard d).filter (fun s => t ⊆ s)).card =
      (u.card - t.card).choose (d - t.card) := by
  rw [← card_sdiff_of_subset hu, ← card_powersetCard]
  apply card_bij' (fun s _ => s \ t) (fun z _ => t ∪ z)
  · intro s hs
    obtain ⟨h,h'⟩ := mem_filter.mp hs
    obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hsu (Subset.refl _),
      by rw [card_sdiff_of_subset h',hsc]⟩
  · intro z hz
    obtain ⟨hzu,hzc⟩ := mem_powersetCard.mp hz
    have hd : Disjoint t z :=
      disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hzu h')).2 h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hu (hzu.trans sdiff_subset),by rw [card_union_of_disjoint hd,hzc]; omega⟩,
      subset_union_left⟩
  · intro s hs
    exact union_sdiff_of_subset (mem_filter.mp hs).2
  · intro z hz
    have hh := (mem_powersetCard.mp hz).1
    ext x
    simp only [mem_sdiff,mem_union]
    have h : x ∈ z → x ∉ t := fun h => (mem_sdiff.mp (hh h)).2
    tauto

theorem compressed_entry {n d : ℕ} {u t : Finset (Fin n)}
    {C : Finset (Finset (Fin n))} {g : Finset (Fin n) → Finset (Fin n)}
    (hmap : ∀ s ∈ u.powersetCard d, g s ∈ C)
    (hproj : ∀ s, t ⊆ g s ↔ t ⊆ s) (ht : t.card ≤ d) :
    (∑ c ∈ C, if t ⊆ c then ((((u).powersetCard d).filter (fun s => g s = c)).card : ℚ) else 0) =
    if t ⊆ g u then ((u.card - t.card).choose (d - t.card) : ℚ) else 0 := by
  have hcount := sum_fiberwise_of_maps_to' hmap (fun c => if t ⊆ c then (1 : ℚ) else 0)
  simp only [sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero,hproj] at hcount
  simp only [hcount,hproj]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  split
  · rename_i h
    rw [containing_count ht h]
  · rename_i h
    have hz : (u.powersetCard d).filter (fun s => t ⊆ s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs',hts⟩ := mem_filter.mp hs
      exact h (hts.trans (mem_powersetCard.mp hs').1)
    simp [hz]

theorem matrix_card_bound {n : ℕ} {P C : Finset (Finset (Fin n))}
    (M : Matrix (↥C) (↥P) ℚ)
    (h : ∀ f : ↥P → ℚ, (∀ c : ↥C, ∑ u : ↥P, M c u * f u = 0) → f = 0) :
    P.card ≤ C.card := by
  have hi : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    exact h f (fun c => congrFun hf c)
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

theorem projected_moments {n d : ℕ} {P C : Finset (Finset (Fin n))}
    (F : ↥P → Finset (Fin n)) (g : Finset (Fin n) → Finset (Fin n))
    (hrep : ∀ u, g (F u) = u.val)
    (hmap : ∀ u, ∀ s ∈ (F u).powersetCard d, g s ∈ C)
    (hproj : ∀ t, (∃ u ∈ P, t ⊆ u) → ∀ s, t ⊆ g s ↔ t ⊆ s)
    (hker : ∀ f : ↥P → ℚ, (∀ t : Finset (Fin n), t.card ≤ d →
      (∑ u : ↥P, if t ⊆ u.val then
        (((F u).card - t.card).choose (d - t.card) : ℚ) * f u else 0) = 0) → f = 0) :
    P.card ≤ C.card := by
  let M : Finset (Fin n) → (↥P → ℚ) := fun c u => ((((F u).powersetCard d).filter (fun s => g s = c)).card : ℚ)
  apply matrix_card_bound (P := P) (C := C) (fun c u => M c.val u)
  intro f hf
  apply hker f
  intro t ht
  by_cases htu : ∃ u ∈ P, t ⊆ u
  · have hh : (∑ u : ↥P, ∑ c ∈ C, if t ⊆ c then M c u * f u else 0) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro c hc
      rw [sum_ite_irrel]
      change (if t ⊆ c then (∑ u : ↥P, M c u * f u) else ∑ _u : ↥P, (0 : ℚ)) = 0
      have he : ∑ u : ↥P, M c u * f u = 0 := hf ⟨c,hc⟩
      rw [he,sum_const_zero,ite_self]
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro u _
    have hc := compressed_entry (hmap u) (hproj t htu) ht
    rw [hrep] at hc
    have hm := congrArg (fun x => x * f u) hc
    simp only [sum_mul,ite_mul,zero_mul] at hm
    exact hm.symm
  · apply sum_eq_zero
    intro u _
    exact if_neg (fun h => htu ⟨u.val,u.property,h⟩)

theorem compressed_uniform {n r d : ℕ} {P C : Finset (Finset (Fin n))}
    (F : ↥P → Finset (Fin n)) (g : Finset (Fin n) → Finset (Fin n))
    (hrep : ∀ u, g (F u) = u.val)
    (hmap : ∀ u, ∀ s ∈ (F u).powersetCard d, g s ∈ C)
    (hproj : ∀ t, (∃ u ∈ P, t ⊆ u) → ∀ s, t ⊆ g s ↔ t ⊆ s)
    (hv : P.vcDim ≤ d) (hr : d ≤ r) (hun : ∀ u, (F u).card = r) : P.card ≤ C.card := by
  apply projected_moments F g hrep hmap hproj
  intro f hf
  apply interpolate hv f
  intro t ht
  have hh := hf t ht
  have hn : ((r - t.card).choose (d - t.card) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hr t.card)).ne'
  apply (mul_eq_zero.mp _).resolve_left hn
  rw [mul_sum]
  simpa only [hun,mul_ite,mul_zero] using hh

/-! Arbitrary restrictions of a uniform family -/

theorem restriction_vc {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (U : Finset (Fin n)) :
    (𝒜.image (fun s => U ∩ s)).vcDim ≤ 𝒜.vcDim := by
  apply vc_mono'
  intro T hT
  obtain ⟨s,hs,hTs⟩ := hT.exists_superset
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  have hU := hTs.trans inter_subset_left
  apply Shatters.card_le_vcDim
  intro Y hY
  obtain ⟨t,ht,he⟩ := hT hY
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  rw [← inter_assoc,inter_eq_left.mpr hU] at he
  exact ⟨w,hw,he⟩

theorem restrict_uniform {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hv : 𝒜.vcDim ≤ d) (hr : d ≤ r) (hun : ∀ u ∈ 𝒜, u.card = r)
    (U : Finset (Fin n)) :
    (𝒜.image (fun s => U ∩ s)).card ≤ ((shadow n d 𝒜).image (fun s => U ∩ s)).card := by
  let P := 𝒜.image (fun s => U ∩ s)
  have hrep : ∀ u : ↥P, ∃ s ∈ 𝒜, U ∩ s = u.val := fun u => mem_image.mp u.property
  choose F hF hf using hrep
  refine compressed_uniform (d := d) F (fun s => U ∩ s) hf ?_ ?_
    (Nat.le_trans (restriction_vc 𝒜 U) hv) hr (fun u => hun _ (hF u))
  · intro u s hs
    obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hs
    exact mem_image_of_mem _ (mem_sh.mpr ⟨hsc,F u,hF u,hsu⟩)
  · rintro t ⟨u,hu,htu⟩ s
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact ⟨fun h => h.trans inter_subset_right,fun h => subset_inter (htu.trans inter_subset_left) h⟩

theorem pair_uniform {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hv : 𝒜.vcDim ≤ d) (hr : d ≤ r) (hun : ∀ u ∈ 𝒜, u.card = r) (a b : Fin n) :
    (𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)).card := by
  have he : (fun u : Finset (Fin n) => (u.erase a).erase b) =
      (fun s => ((univ.erase a).erase b) ∩ s) := by
    funext u
    ext x
    simp only [mem_erase,mem_univ,mem_inter]
    tauto
  rw [he]
  exact restrict_uniform hv hr hun _

theorem uniform_all {n d r : ℕ} {𝒜 : Finset (Finset (Fin n))} (hd : 1 ≤ d)
    (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d)
    (hr : d < r) (hun : ∀ u ∈ 𝒜, u.card = r) :
    𝒜.card ≤ (shadow n d 𝒜).card ∧
      (𝒜.card = (shadow n d 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := by
  induction d generalizing r 𝒜 with
  | zero => omega
  | succ d ih =>
    have hm : ∀ u ∈ 𝒜, d+2 ≤ u.card := fun u hu => by rw [hun u hu]; omega
    by_cases hh : 1 ≤ d
    · apply star_bound hh ha hv hm
      · intro D a b _ hD hne' ha' hv' _
        refine ih (r := r-1) hh hne' ha' hv' (by omega) ?_
        intro u hu
        obtain ⟨hau,_,hi,_⟩ := (hD _).mp hu
        have h := hun _ hi
        rw [card_insert_of_notMem hau] at h
        omega
      · exact pointwise_to_star hne (fun u hu => Nat.le_trans (by omega) (hm u hu))
          (fun a b _ => pair_uniform hv hr.le hun a b)
    · have : d = 0 := by omega
      subst d
      exact one_all hne ha hv hm

/-! Separating two sizes on a coordinate cut -/

theorem strip_moment {n r d : ℕ} {P : Finset (Finset (Fin n))}
    (F : ↥P → Finset (Fin n)) (f : ↥P → ℚ) {t : Finset (Fin n)}
    (hr : d ≤ r) (hh : (∑ u : ↥P, if t ⊆ u.val then
        (((F u).card - t.card).choose (d - t.card) : ℚ) * f u else 0) = 0)
    (hhom : ∀ u, t ⊆ u.val → (F u).card ≠ r → f u = 0) :
    (∑ u : ↥P, if t ⊆ u.val then f u else 0) = 0 := by
  have hn : ((r - t.card).choose (d - t.card) : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hr t.card)).ne'
  apply (mul_eq_zero.mp _).resolve_left hn
  rw [mul_sum]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro u _
  by_cases h : t ⊆ u.val
  · rw [if_pos h,if_pos h]
    by_cases h' : (F u).card = r
    · rw [h']
    · rw [hhom u h h',mul_zero,mul_zero]
  · simp only [if_neg h,mul_zero]

theorem joint_in_core {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {E Q : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (he : E ∈ 𝒜) (hc : d+2 ≤ E.card) (hab : a ≠ b) (ha : a ∈ E) (hb : b ∈ E)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q) :
    (E.erase a).erase b ⊆ Q := by
  intro x hx
  have hb' : b ∈ E.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have hs : d ≤ ((E.erase a).erase b).card := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]
    omega
  obtain ⟨t,ht,hxt⟩ := grow_point hx hd hs
  obtain ⟨hsub,htc⟩ := mem_powersetCard.mp ht
  have hAt : a ∉ t := fun h => notMem_erase _ _ (mem_erase.mp (hsub h)).2
  have hBt : b ∉ t := fun h => notMem_erase _ _ (hsub h)
  have hte := hsub.trans ((erase_subset _ _).trans (erase_subset _ _))
  exact hk t hAt hBt (mem_sh.mpr ⟨by rw [card_insert_of_notMem hAt,htc],E,he,insert_subset ha hte⟩)
    (mem_sh.mpr ⟨by rw [card_insert_of_notMem hBt,htc],E,he,insert_subset hb hte⟩) hxt

theorem rich_size {n k d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q E : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (hq : Q.card = k+d) (haQ : a ∉ Q)
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hE : E ∈ 𝒜) (hmax : ∀ u ∈ 𝒜, u.card ≤ E.card)
    (hEc : d+2 ≤ E.card) (hab : a ≠ b) (haE : a ∈ E) (hbE : b ∈ E)
    (hs : ∀ t ∈ Q.powersetCard k, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) (hc : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q) :
    E.card = k+1 ∧ E ⊆ insert a (insert b Q) := by
  have hsub := joint_in_core hd hE hEc hab haE hbE hc
  have hb' : b ∈ E.erase a := mem_erase.mpr ⟨hab.symm,hbE⟩
  have hlt : ((E.erase a).erase b).card < k := by
    by_contra! h
    obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) h
    have ht' := (hs t (mem_powersetCard.mpr ⟨ht.trans hsub,htc⟩)).1
    have heq := ha.eq ht' hE (insert_subset haE
      (ht.trans ((erase_subset _ _).trans (erase_subset _ _))))
    have hnb : b ∉ t := fun h => notMem_erase _ _ (ht h)
    have hh : b ∈ insert a t := heq.symm ▸ hbE
    simp [hab.symm,hnb] at hh
  rw [card_erase_of_mem hb',card_erase_of_mem haE] at hlt
  obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
    (show k ≤ Q.card by omega)
  have hat : a ∉ t := fun h => haQ (ht h)
  have hle := hmax _ (hs _ (mem_powersetCard.mpr ⟨ht,htc⟩)).1
  rw [card_insert_of_notMem hat] at hle
  exact ⟨by omega,subset_insert_iff.mpr (subset_insert_iff.mpr hsub)⟩

theorem test_bad {n : ℕ} {P : Finset (Finset (Fin n))}
    (f : ↥P → ℚ) (X : Finset (Fin n)) (Bad : Finset (Fin n) → Prop)
    (ht : ∀ Y, Y ⊆ X → Bad Y → (∑ u : ↥P, if X ∩ u.val = Y then f u else 0) = 0)
    (c : Finset (Fin n) → ℚ) (hc : ∀ Y, ¬ Bad Y → c Y = 0) :
    ∑ u : ↥P, c (X ∩ u.val) * f u = 0 := by
  classical
  rw [← sum_fiberwise univ (fun u : ↥P => X ∩ u.val)]
  apply sum_eq_zero
  intro Y _
  rw [sum_filter]
  by_cases h : Y ⊆ X
  · have he : (∑ u : ↥P, if X ∩ u.val = Y then c (X ∩ u.val) * f u else 0) =
        c Y * (∑ u : ↥P, if X ∩ u.val = Y then f u else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      split <;> simp_all only [mul_zero]
    rw [he]
    by_cases hb : Bad Y
    · rw [ht Y h hb,mul_zero]
    · rw [hc Y hb,zero_mul]
  · apply sum_eq_zero
    intro u _
    apply if_neg
    intro hh
    apply h
    rw [← hh]
    exact inter_subset_left

theorem cut_moments {n r e d : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ d)
    (hr : d ≤ r) (he : d ≤ e) (F : ↥P → Finset (Fin n))
    (f : ↥P → ℚ) (hf : ∀ t : Finset (Fin n), t.card ≤ d → (∑ u : ↥P, if t ⊆ u.val then
        (((F u).card - t.card).choose (d - t.card) : ℚ) * f u else 0) = 0)
    (X : Finset (Fin n))
    (Bad : Finset (Fin n) → Prop) (hup : ∀ Y Z, Y ⊆ Z → Bad Y → Bad Z)
    (hreal : ∀ Y, Y ⊆ X → ¬ Bad Y → ∃ u ∈ P, X ∩ u = Y)
    (hs : ∀ u : ↥P, (Bad (X ∩ u.val) → (F u).card = r) ∧ (¬ Bad (X ∩ u.val) → (F u).card = e)) :
    ∀ Y, Y ⊆ X → (∑ u : ↥P, if X ∩ u.val = Y then f u else 0) = 0 := by
  classical
  have ht := upward_trace hv f X Bad hup hreal (by
    intro t htx hb htc
    apply strip_moment F f hr (hf t htc)
    intro u hu hne
    exact False.elim (hne ((hs u).1 (hup _ _ (subset_inter htx hu) hb))))
  refine trace_all hv f X ?_ X (Subset.refl _)
  intro t htx htc
  let v : ℕ → ℚ := fun k => ((k - t.card).choose (d - t.card) : ℚ)
  have hn : v e ≠ 0 := by
    unfold v
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right he t.card)).ne'
  have hsum := test_bad f X Bad (ht X (Subset.refl _))
    (fun Y => if t ⊆ Y ∧ Bad Y then v r - v e else 0)
    (fun Y h => if_neg (fun h' => h h'.2))
  apply (mul_eq_zero.mp _).resolve_left hn
  rw [mul_sum]
  have hh := congrArg₂ (· - ·) (hf t htc) hsum
  rw [sub_zero,← sum_sub_distrib] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro u _
  have hsub : t ⊆ X ∩ u.val ↔ t ⊆ u.val :=
    ⟨fun h => h.trans inter_subset_right,fun h => subset_inter htx h⟩
  change v e * _ = (if t ⊆ u.val then v (F u).card * f u else 0) - _
  by_cases htu : t ⊆ u.val
  · by_cases hb : Bad (X ∩ u.val)
    · have hsize := (hs u).1 hb
      simp only [hsub,htu,hb,if_true,and_self,hsize]
      ring
    · have hsize := (hs u).2 hb
      simp only [hsub,htu,hb,if_true,and_false,if_false,hsize,zero_mul,sub_zero]
  · simp only [hsub,htu,if_false,false_and,zero_mul,mul_zero,sub_zero]

theorem vanish_minimal {n r d : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ d)
    (hr : d ≤ r) (F : ↥P → Finset (Fin n))
    (f : ↥P → ℚ) (hf : ∀ t : Finset (Fin n), t.card ≤ d → (∑ u : ↥P, if t ⊆ u.val then
        (((F u).card - t.card).choose (d - t.card) : ℚ) * f u else 0) = 0)
    (hl : ∀ p : ↥P, (F p).card ≠ r →
      ((∀ u : ↥P, u.val ⊂ p.val → (F u).card ≠ r) ∧
      (∑ u : ↥P, if (univ \ p.val) ∩ u.val = ∅ then f u else 0) = 0)) :
    f = 0 := by
  have hex : ∀ u : ↥P, (F u).card ≠ r → f u = 0 := by
    by_contra! h
    let A := univ.filter (fun u : ↥P => (F u).card ≠ r ∧ f u ≠ 0)
    have hne : A.Nonempty := by
      obtain ⟨u,hu,hf'⟩ := h
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu,hf'⟩⟩
    obtain ⟨p,hp,hmin⟩ := exists_min_image A (fun u => u.val.card) hne
    obtain ⟨_,hne',hp'⟩ := mem_filter.mp hp
    obtain ⟨hsub,h0⟩ := hl p hne'
    have heq : (univ \ p.val) ∩ p.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hx).2
    apply hp'
    rw [sum_eq_single p] at h0
    · rwa [if_pos heq] at h0
    · intro u _ hup
      split
      · rename_i h
        have hh : u.val ⊆ p.val := by
          intro x hx
          by_contra hp
          have hmem : x ∈ (univ \ p.val) ∩ u.val :=
            mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hp⟩,hx⟩
          rw [h] at hmem
          exact notMem_empty _ hmem
        have hs := ssubset_of_subset_of_ne hh (fun he => hup (Subtype.ext he))
        by_contra hne
        exact (card_lt_card hs).not_ge (hmin u
          (mem_filter.mpr ⟨mem_univ _,hsub u hs,hne⟩))
      · rfl
    · simp
  exact interpolate hv f (fun t ht => strip_moment F f hr (hf t ht) (fun u _ => hex u))

theorem layer_cut {n r e d : ℕ} {P : Finset (Finset (Fin n))} {Q U : Finset (Fin n)}
    (hv : P.vcDim ≤ d) (hr : d ≤ r) (he : d ≤ e)
    (F : ↥P → Finset (Fin n))
    (hrep : ∀ u, U ∩ F u = u.val)
    (hl : ∀ s ∈ Q.powersetCard e, U ∩ s ∈ P)
    (hsize : ∀ u : ↥P, (F u ⊆ Q ∧ (F u).card = e) ∨ (¬u.val ⊆ Q ∧ (F u).card = r))
    (f : ↥P → ℚ) (hf : ∀ t : Finset (Fin n), t.card ≤ d → (∑ u : ↥P, if t ⊆ u.val then
        (((F u).card - t.card).choose (d - t.card) : ℚ) * f u else 0) = 0) :
    f = 0 := by
  apply vanish_minimal hv hr F f hf
  intro p hp
  obtain ⟨hpQ,hpc⟩ := (hsize p).resolve_right (fun h => hp h.2)
  have hp' : p.val ⊆ Q := by rw [← hrep]; exact inter_subset_right.trans hpQ
  refine ⟨?_,?_⟩
  · intro u hu hne
    rcases hsize u with hh|hh
    · exact hp (hpc.trans (hh.2.symm.trans hne))
    · exact hh.1 (hu.1.trans hp')
  let X := univ \ p.val
  let Bad := fun Y : Finset (Fin n) => ¬ (Y ⊆ U ∩ Q ∧ Y.card ≤ e)
  have hup : ∀ Y Z, Y ⊆ Z → Bad Y → Bad Z := by
    intro Y Z hYZ hb h
    exact hb ⟨hYZ.trans h.1,(card_le_card hYZ).trans h.2⟩
  have hreal : ∀ Y, Y ⊆ X → ¬ Bad Y → ∃ u ∈ P, X ∩ u = Y := by
    intro Y hY h
    obtain ⟨hs,hc⟩ := not_not.mp h
    have hU := hs.trans inter_subset_left
    have hQ := hs.trans inter_subset_right
    have hle : e ≤ (Y ∪ F p).card := hpc ▸ card_le_card (subset_union_right (s₁ := Y) (s₂ := F p))
    obtain ⟨s,hys,hs',hsc⟩ := exists_subsuperset_card_eq subset_union_left hc hle
    have hsq := hs'.trans (union_subset hQ hpQ)
    refine ⟨U ∩ s,hl s (mem_powersetCard.mpr ⟨hsq,hsc⟩),?_⟩
    apply Subset.antisymm _ (subset_inter hY (subset_inter hU hys))
    intro z hz
    obtain ⟨hx,hz'⟩ := mem_inter.mp hz
    obtain ⟨hzu,hzs⟩ := mem_inter.mp hz'
    rcases mem_union.mp (hs' hzs) with hzY|hzp
    · exact hzY
    · exact False.elim ((mem_sdiff.mp hx).2 (by rw [← hrep]; exact mem_inter.mpr ⟨hzu,hzp⟩))
  have htest : ∀ u : ↥P, (Bad (X ∩ u.val) → (F u).card = r) ∧
      (¬ Bad (X ∩ u.val) → (F u).card = e) := by
    intro u
    rcases hsize u with ⟨hu,hc⟩|⟨hu,hc⟩
    · refine ⟨fun hb => False.elim (hb ?_),fun _ => hc⟩
      have hh : X ∩ u.val ⊆ U ∩ F u := by rw [hrep]; exact inter_subset_right
      exact ⟨hh.trans (inter_subset_inter (Subset.refl _) hu),
        (card_le_card (hh.trans inter_subset_right)).trans_eq hc⟩
    · refine ⟨fun _ => hc,fun h => False.elim (hu ?_)⟩
      have hq := (not_not.mp h).1.trans inter_subset_right
      intro z hz
      by_cases hzp : z ∈ p.val
      · exact hp' hzp
      · exact hq (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzp⟩,hz⟩)
  exact cut_moments hv hr he F f hf X Bad hup hreal htest ∅ (empty_subset _)

/-! A complete layer together with one other size -/

theorem block_pair {n e r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d) (he : d ≤ e) (hr : d ≤ r)
    (hq : e ≤ Q.card) (hl : Q.powersetCard e ⊆ 𝒜) (hs : ∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = r)
    (haQ : a ∈ Q) (hb : b ∈ Q ∨ e < r) :
    (𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)).card := by
  let U := (univ.erase a).erase b
  let P := 𝒜.image (fun s => U ∩ s)
  have hg : (fun u : Finset (Fin n) => (u.erase a).erase b) = (fun s => U ∩ s) := by
    funext u
    ext x
    simp only [U,mem_erase,mem_univ,mem_inter]
    tauto
  rw [hg]
  have hrep : ∀ u : ↥P, ∃ s ∈ 𝒜, U ∩ s = u.val := fun u => mem_image.mp u.property
  choose F hF hf using hrep
  refine projected_moments (d := d) F (fun s => U ∩ s) hf ?_ ?_
    (layer_cut (Nat.le_trans (restriction_vc 𝒜 U) hv) hr he F hf
      (fun s h => mem_image_of_mem _ (hl h)) ?_)
  · intro u s hu
    obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hu
    exact mem_image_of_mem _ (mem_sh.mpr ⟨hsc,F u,hF u,hsu⟩)
  · rintro t ⟨u,hu,htu⟩ s
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact ⟨fun h => h.trans inter_subset_right,fun h => subset_inter (htu.trans inter_subset_left) h⟩
  · intro u
    by_cases h : u.val ⊆ Q
    · left
      have hsub : F u ⊆ insert b Q := by
        intro z hz
        by_cases hzb : z = b
        · exact mem_insert.mpr (Or.inl hzb)
        apply mem_insert_of_mem
        by_cases hza : z = a
        · rwa [hza]
        apply h
        rw [← hf]
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨hzb,mem_erase.mpr ⟨hza,mem_univ _⟩⟩,hz⟩
      have hfu : F u ⊆ Q := by
        by_cases hbQ : b ∈ Q
        · rwa [insert_eq_of_mem hbQ] at hsub
        rcases hs _ (hF u) with hh|hh
        · exact (mem_powersetCard.mp hh).1
        have her := hb.resolve_left hbQ
        have hbig : e ≤ ((F u).erase b).card := by
          by_cases hbu : b ∈ F u
          · rw [card_erase_of_mem hbu]; omega
          · rw [erase_eq_of_notMem hbu]; omega
        obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hbig
        have htQ := ht.trans (subset_insert_iff.mp hsub)
        have heq := ha.eq (hl (mem_powersetCard.mpr ⟨htQ,htc⟩)) (hF u)
          (ht.trans (erase_subset _ _))
        exact heq ▸ htQ
      refine ⟨hfu,?_⟩
      rcases le_total e (F u).card with hle|hle
      · obtain ⟨s,_,hst,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hle
        have heq := ha.eq (hl (mem_powersetCard.mpr ⟨hst.trans hfu,hsc⟩)) (hF u) hst
        rwa [← heq]
      · obtain ⟨s,hts,hsQ,hsc⟩ := exists_subsuperset_card_eq hfu hle hq
        have heq := ha.eq (hF u) (hl (mem_powersetCard.mpr ⟨hsQ,hsc⟩)) hts
        rwa [heq]
    · right
      refine ⟨h,?_⟩
      rcases hs _ (hF u) with hh|hh
      · exact False.elim (h (by rw [← hf]; exact inter_subset_right.trans (mem_powersetCard.mp hh).1))
      · exact hh

theorem block_swap {n e r : ℕ} {𝒜 D : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (hl : Q.powersetCard e ⊆ 𝒜) (hs : ∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = r)
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) :
    (∀ t ∈ D, t.card = r-1) ∨
      (((Q.erase a).erase b).powersetCard (e-1) ⊆ D ∧
        (∀ u ∈ D, u ∈ ((Q.erase a).erase b).powersetCard (e-1) ∨ u.card = r-1)) := by
  have hh : ∀ t ∈ D, t.card ≠ r-1 →
      a ∈ Q ∧ b ∈ Q ∧ t ∈ ((Q.erase a).erase b).powersetCard (e-1) ∧ 1 ≤ e := by
    intro t ht hn
    obtain ⟨hat,hbt,h1,h2⟩ := (hD t).mp ht
    have h₁ := mem_powersetCard.mp ((hs _ h1).resolve_right (by
      rw [card_insert_of_notMem hat]; omega))
    have h₂ := mem_powersetCard.mp ((hs _ h2).resolve_right (by
      rw [card_insert_of_notMem hbt]; omega))
    have hc := h₁.2
    rw [card_insert_of_notMem hat] at hc
    refine ⟨h₁.1 (mem_insert_self _ _),h₂.1 (mem_insert_self _ _),
      mem_powersetCard.mpr ⟨?_,by omega⟩,by omega⟩
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,
      h₁.1 (mem_insert_of_mem hx)⟩⟩
  by_cases h : ∀ t ∈ D, t.card = r-1
  · exact Or.inl h
  push Not at h
  obtain ⟨t,ht,hn⟩ := h
  obtain ⟨ha,hb,_,he⟩ := hh t ht hn
  right
  refine ⟨?_,fun s hs' => or_iff_not_imp_right.mpr (fun hne => (hh s hs' hne).2.2.1)⟩
  intro s h
  obtain ⟨hsQ,hsc⟩ := mem_powersetCard.mp h
  have has : a ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hsQ h)).2
  have hbs : b ∉ s := fun h => notMem_erase _ _ (hsQ h)
  have hsub := hsQ.trans ((erase_subset _ _).trans (erase_subset _ _))
  exact (hD s).mpr ⟨has,hbs,hl (mem_powersetCard.mpr
    ⟨insert_subset ha hsub,by rw [card_insert_of_notMem has]; omega⟩),
    hl (mem_powersetCard.mpr ⟨insert_subset hb hsub,by rw [card_insert_of_notMem hbs]; omega⟩)⟩

theorem big_block_step {n e r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q E : Finset (Fin n)}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (he : d+1 < e) (hr : d+1 < r) (hlt : r < e) (hE : E ∈ Q.powersetCard e)
    (hl : Q.powersetCard e ⊆ 𝒜) (hs : ∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = r)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (hge : (shadow n (d+1) 𝒜).card ≤ 𝒜.card) :
    ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1) := by
  obtain ⟨hEQ,hEc⟩ := mem_powersetCard.mp hE
  have hq := card_le_card hEQ
  obtain ⟨a,haE,b,hbE,hab⟩ := one_lt_card.mp (show 1 < E.card by omega)
  have hpair := block_pair ha hv he.le hr.le (by omega) hl hs (hEQ haE) (Or.inl (hEQ hbE))
  obtain ⟨R,k,hk,hRc,haR,hbR,hs',hc⟩ := (pair_comparison hd ha hv hm
    ⟨hab,E,hl hE,haE,hbE⟩ ih hge).2 hpair
  have hmax : ∀ u ∈ 𝒜, u.card ≤ E.card := by
    intro u hu
    rcases hs _ hu with h|h
    · rw [(mem_powersetCard.mp h).2,hEc]
    · omega
  have hsize := (rich_size hd hRc haR ha (hl hE) hmax (hm _ (hl hE))
    hab haE hbE hs' hc).1
  have hRQ : R ⊆ Q := by
    intro x hx
    obtain ⟨s,hsi,hxs⟩ := grow_point hx (show 1 ≤ k by omega) (by omega)
    have hsQ := (hs _ (hs' s hsi).1).resolve_right (by
      have h1 : a ∉ s := fun h => haR ((mem_powersetCard.mp hsi).1 h)
      rw [card_insert_of_notMem h1,(mem_powersetCard.mp hsi).2]
      omega)
    exact (mem_powersetCard.mp hsQ).1 (mem_insert_of_mem hxs)
  have hcc := card_le_card (insert_subset (hEQ haE) (insert_subset (hEQ hbE) hRQ))
  rw [card_insert_of_notMem (by simp [hab,haR] : a ∉ insert b R),
    card_insert_of_notMem hbR] at hcc
  have hle : e+(d+1) ≤ Q.card := by omega
  obtain ⟨W,_,hw,hwc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hle
  refine ⟨W,e,close_layer ha hv he hwc ?_,he,hwc⟩
  intro s hsW
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp hsW
  exact hl (mem_powersetCard.mpr ⟨h1.trans hw,h2⟩)

theorem complete_block_all {n e r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)}
    (hd : 1 ≤ d) (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d)
    (he : d < e) (hr : d < r)
    (hl : Q.powersetCard e ⊆ 𝒜) (hs : ∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = r) :
    𝒜.card ≤ (shadow n d 𝒜).card ∧
      (𝒜.card = (shadow n d 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := by
  induction d generalizing e r Q 𝒜 with
  | zero => omega
  | succ d hi =>
    have hm : ∀ u ∈ 𝒜, d+2 ≤ u.card := by
      intro u hu
      rcases hs _ hu with h|h
      · rw [(mem_powersetCard.mp h).2]
        exact he
      · rw [h]
        exact hr
    by_cases hd' : 1 ≤ d
    · have ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := by
        intro D a b _ hD hn ha' hv' _
        rcases block_swap hl hs hD with h|⟨h,h'⟩
        · exact uniform_all hd' hn ha' hv' (by omega : d < r-1) h
        · exact hi hd' hn ha' hv' (by omega : d < e-1) (by omega : d < r-1) h h'
      rcases eq_empty_or_nonempty (Q.powersetCard e) with h0|⟨E,hE⟩
      · exact uniform_all hd hne ha hv hr (fun u hu => (hs _ hu).resolve_left (by simp [h0]))
      obtain ⟨hEQ,hEc⟩ := mem_powersetCard.mp hE
      have hq := card_le_card hEQ
      rcases lt_trichotomy e r with h|h|h
      · apply star_bound hd' ha hv hm ih
        obtain ⟨a,haE,b,hbE,hab⟩ := one_lt_card.mp (show 1 < E.card by omega)
        obtain ⟨B,hB⟩ := neighbors 𝒜 a
        have hh : ∀ c, c ∈ B ↔ a ≠ c ∧ ∃ u ∈ 𝒜, a ∈ u ∧ c ∈ u := by
          intro c
          rw [hB,ne_comm]
        exact ⟨a,B,⟨b,(hh b).mpr ⟨hab,E,hl hE,haE,hbE⟩⟩,hh,
          sum_le_sum (fun _ _ => block_pair ha hv he.le hr.le (by omega) hl hs (hEQ haE) (Or.inr h))⟩
      · exact uniform_all hd hne ha hv hr (fun _ hu =>
          (hs _ hu).elim (fun h' => (mem_powersetCard.mp h').2.trans h) id)
      · rcases lt_or_ge 𝒜.card (shadow n (d+1) 𝒜).card with hc|hc
        · exact ⟨hc.le,fun h' => False.elim (hc.ne h'),equal_of_layer⟩
        · have hh := big_block_step hd' ha hv he hr h hE hl hs hm ih hc
          exact ⟨(equal_of_layer hh).le,fun _ => hh,equal_of_layer⟩
    · have : d = 0 := by omega
      subst d
      exact one_all hne ha hv hm

/-! Growth of the missing faces in an internal section -/

theorem grow_upper {n k : ℕ} {Q : Finset (Fin n)} {R T : Finset (Finset (Fin n))}
    (hQ : 2*(k+1) ≤ Q.card) (hr : R ⊆ Q.powersetCard k)
    (ht : T ⊆ Q.powersetCard (k+1))
    (hu : ∀ s ∈ R, ∀ t ∈ Q.powersetCard (k+1), s ⊆ t → t ∈ T) :
    R.card ≤ T.card ∧ (T.card ≤ R.card → R = ∅) := by
  have h1 : ∀ s ∈ R, k+2 ≤ (T.bipartiteAbove (· ⊆ ·) s).card := by
    intro s hs
    obtain ⟨hsQ,hsc⟩ := mem_powersetCard.mp (hr hs)
    have hsub : ((Q.powersetCard (k+1)).filter (fun t => s ⊆ t)) ⊆
        T.bipartiteAbove (· ⊆ ·) s := by
      intro t h
      obtain ⟨ht',hst⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hu s hs t ht' hst,hst⟩
    apply Nat.le_trans _ (card_le_card hsub)
    rw [containing_count (by omega) hsQ,hsc]
    simp
    omega
  have h2 : ∀ t ∈ T, (R.bipartiteBelow (· ⊆ ·) t).card ≤ k+1 := by
    intro t h
    have hsub : R.bipartiteBelow (· ⊆ ·) t ⊆ t.powersetCard k := by
      intro s hs
      obtain ⟨hs',hst⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨hst,(mem_powersetCard.mp (hr hs')).2⟩
    apply Nat.le_trans (card_le_card hsub)
    rw [card_powersetCard,(mem_powersetCard.mp (ht h)).2]
    simp
  have hh := card_mul_le_card_mul (fun s t : Finset (Fin n) => s ⊆ t) h1 h2
  rcases eq_empty_or_nonempty R with h|h
  · simp [h]
  have hx : R.card < T.card := by
    by_contra! h'
    have hh' := Nat.mul_le_mul_right (k+1) h'
    have hp := Nat.mul_lt_mul_of_pos_left (show k+1 < k+2 by omega) (card_pos.mpr h)
    exact hp.not_ge (hh.trans hh')
  exact ⟨hx.le,fun h' => False.elim (hx.not_ge h')⟩

theorem shadow_within {n d : ℕ} {Q : Finset (Fin n)} {X : Finset (Finset (Fin n))}
    (hq : ∀ u ∈ X, u ⊆ Q) : shadow n d X ⊆ Q.powersetCard d := by
  intro s hs
  obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp hs
  exact mem_powersetCard.mpr ⟨hst.trans (hq t ht),hc⟩

theorem next_missing {n k : ℕ} (X : Finset (Finset (Fin n))) (Q : Finset (Fin n))
    (hQ : 2*(k+1) ≤ Q.card) :
    (Q.powersetCard k \ shadow n k X).card ≤
      (Q.powersetCard (k+1) \ shadow n (k+1) X).card := by
  refine (grow_upper hQ sdiff_subset sdiff_subset ?_).1
  intro s hs t ht hst
  refine mem_sdiff.mpr ⟨ht,?_⟩
  intro h
  obtain ⟨_,u,hu,htu⟩ := mem_sh.mp h
  exact (mem_sdiff.mp hs).2 (mem_sh.mpr
    ⟨(mem_powersetCard.mp (mem_sdiff.mp hs).1).2,u,hu,hst.trans htu⟩)

theorem low_holes {n d : ℕ} {Q : Finset (Fin n)} {X : Finset (Finset (Fin n))}
    (hd : 1 ≤ d) (hQ : 2*(d+1) ≤ Q.card)
    (ha : IsAntichain (· ⊆ ·) (X : Set (Finset (Fin n)))) (hq : ∀ u ∈ X, u ⊆ Q) :
    let L := X.filter (fun s => s.card = d)
    let W := Q.powersetCard (d-1) \ shadow n (d-1) X
    let V := Q.powersetCard (d+1) \ shadow n (d+1) X
    L.card + W.card ≤ V.card ∧ (V.card ≤ L.card + W.card → L = ∅) := by
  intro L W V
  let N := Q.powersetCard d \ shadow n d X
  have hn : W.card ≤ N.card := by
    have hh := next_missing X Q (show 2*(d-1+1) ≤ Q.card by omega)
    rw [Nat.sub_add_cancel hd] at hh
    exact hh
  have hl : L ⊆ Q.powersetCard d := by
    intro s hs
    obtain ⟨h,c⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨hq _ h,c⟩
  have hdis : Disjoint L N := by
    apply disjoint_left.mpr
    intro s hs h
    obtain ⟨h',hc⟩ := mem_filter.mp hs
    exact (mem_sdiff.mp h).2 (mem_sh.mpr ⟨hc,s,h',Subset.refl _⟩)
  have hup : ∀ s ∈ L ∪ N, ∀ t ∈ Q.powersetCard (d+1), s ⊆ t → t ∈ V := by
    intro s hs t ht hst
    refine mem_sdiff.mpr ⟨ht,?_⟩
    intro h
    obtain ⟨htc,u,hu,htu⟩ := mem_sh.mp h
    rcases mem_union.mp hs with h'|h'
    · obtain ⟨hsX,hsc⟩ := mem_filter.mp h'
      have he := ha.eq hsX hu (hst.trans htu)
      have hh := card_le_card htu
      rw [he] at hsc
      omega
    · exact (mem_sdiff.mp h').2 (mem_sh.mpr
        ⟨(mem_powersetCard.mp (mem_sdiff.mp h').1).2,u,hu,hst.trans htu⟩)
  obtain ⟨h1,h2⟩ := grow_upper (T := V) hQ (union_subset hl sdiff_subset) sdiff_subset hup
  rw [card_union_of_disjoint hdis] at h1 h2
  exact ⟨by omega,fun h => (union_eq_empty.mp (h2 (by omega))).1⟩

theorem inner_uniform {n d : ℕ} {Q : Finset (Fin n)} {X : Finset (Finset (Fin n))}
    (hd : 1 ≤ d) (hQ : 2*(d+1) ≤ Q.card)
    (ha : IsAntichain (· ⊆ ·) (X : Set (Finset (Fin n)))) (hv : X.vcDim ≤ d+1)
    (hq : ∀ u ∈ X, u ⊆ Q) (hm : ∀ u ∈ X, d ≤ u.card)
    (ih : ∀ H : Finset (Finset (Fin n)), H ⊆ X → H.Nonempty →
      (∀ u ∈ H, (d+1) + 1 ≤ u.card) → H.card ≤ (shadow n (d+1) H).card ∧
      (H.card = (shadow n (d+1) H).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), H = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1)))
    (hge : (Q.powersetCard (d+1)).card + (shadow n (d-1) X).card ≤
      X.card + (Q.powersetCard (d-1)).card) : ∃ k, ∀ u ∈ X, u.card = k := by
  let L := X.filter (fun s => s.card = d)
  let M := X.filter (fun s => s.card = d+1)
  let H := X.filter (fun s => d+2 ≤ s.card)
  let W := Q.powersetCard (d-1) \ shadow n (d-1) X
  let V := Q.powersetCard (d+1) \ shadow n (d+1) X
  have hh : L.card + W.card ≤ V.card ∧ (V.card ≤ L.card + W.card → L = ∅) :=
    low_holes hd hQ ha hq
  have hw : W.card + (shadow n (d-1) X).card = (Q.powersetCard (d-1)).card :=
    card_sdiff_add_card_eq_card (shadow_within hq)
  have hv' : V.card + (shadow n (d+1) X).card = (Q.powersetCard (d+1)).card :=
    card_sdiff_add_card_eq_card (shadow_within hq)
  have hcover : X ⊆ (L ∪ M) ∪ H := by
    intro s hs
    have := hm s hs
    simp only [L,M,H,mem_union,mem_filter,hs,true_and]
    omega
  have h1 := card_le_card hcover
  have h2 := card_union_le L M
  have h3 := card_union_le (L ∪ M) H
  have h4 : M.card + (shadow n (d+1) H).card ≤ (shadow n (d+1) X).card := by
    have hdj : Disjoint M (shadow n (d+1) H) := by
      apply disjoint_left.mpr
      intro s hs h
      obtain ⟨hx,hsc⟩ := mem_filter.mp hs
      obtain ⟨_,u,hu,hsu⟩ := mem_sh.mp h
      obtain ⟨hu',hc⟩ := mem_filter.mp hu
      rw [ha.eq hx hu' hsu] at hsc
      omega
    rw [← card_union_of_disjoint hdj]
    apply card_le_card
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_sh.mpr ⟨(mem_filter.mp h).2,t,(mem_filter.mp h).1,Subset.refl _⟩
    · obtain ⟨hc,s,hs,hst⟩ := mem_sh.mp h
      exact mem_sh.mpr ⟨hc,s,(mem_filter.mp hs).1,hst⟩
  have h5 : (shadow n (d+1) H).card ≤ H.card := by omega
  rcases eq_empty_or_nonempty H with h0|hn
  · have h6 := card_eq_zero.mpr h0
    have h7 := hh.2 (by omega)
    refine ⟨d+1,fun t ht => ?_⟩
    have ht' := hcover ht
    rw [h7,h0,empty_union,union_empty] at ht'
    exact (mem_filter.mp ht').2
  · have hs : H ⊆ X := filter_subset _ _
    obtain ⟨hle,heq⟩ := ih H hs hn (fun t ht => (mem_filter.mp ht).2)
    obtain ⟨R,k,hR,hk,hRc⟩ := heq.mp (Nat.le_antisymm hle h5)
    have he := close_layer ha hv hk hRc (hR ▸ hs)
    refine ⟨k,?_⟩
    rw [he]
    exact fun t ht => (mem_powersetCard.mp ht).2

/-! Counting the two sections left after cancelling the exchanges -/

theorem erase_pair_sub {n : ℕ} {a b : Fin n} {u Q : Finset (Fin n)}
    (h : u ⊆ insert a (insert b Q)) : (u.erase a).erase b ⊆ Q := by
  intro x hx
  obtain ⟨hxb,h'⟩ := mem_erase.mp hx
  obtain ⟨hxa,hxu⟩ := mem_erase.mp h'
  have ht := h hxu
  simp only [mem_insert] at ht
  exact (ht.resolve_left hxa).resolve_left hxb

theorem row_inside {n r : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n} {u Q : Finset (Fin n)}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hab : a ≠ b)
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hr : r ≤ Q.card)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) (hu : u ∈ 𝒜) (hmax : u.card ≤ r+1)
    (hsub : u ⊆ insert a (insert b Q)) :
    let t := (u.erase a).erase b
    (t.card < r ∧ u = insert a (insert b t) ∧ u.card = t.card+2) ∨
    (t.card = r ∨ t.card = r+1) ∧ u.card = r+1 := by
  intro t
  have htQ : t ⊆ Q := erase_pair_sub hsub
  have hat : a ∉ t := fun h => haQ (htQ h)
  have hbt : b ∉ t := fun h => hbQ (htQ h)
  have htu : t ⊆ u := (erase_subset _ _).trans (erase_subset _ _)
  have hide : u ⊆ insert a (insert b t) := by
    intro z hz
    simp only [t,mem_insert,mem_erase]
    tauto
  by_cases hua : a ∈ u ∧ b ∈ u
  · have he := Subset.antisymm hide (insert_subset hua.1 (insert_subset hua.2 htu))
    have hc : u.card = t.card+2 := by
      conv => lhs; rw [he]
      rw [card_insert_of_notMem (by simp [hab,hat] : a ∉ insert b t),
        card_insert_of_notMem hbt]
    exact Or.inl ⟨by omega,he,hc⟩
  right
  have hlt := card_le_card htu
  rcases lt_or_ge r t.card with h|h
  · exact ⟨Or.inr (by omega),by omega⟩
  obtain ⟨s,hts,hsQ,hsc⟩ := exists_subsuperset_card_eq htQ h hr
  have hsa : a ∉ s := fun h => haQ (hsQ h)
  have hsb : b ∉ s := fun h => hbQ (hsQ h)
  have he : u = insert a s ∨ u = insert b s := by
    by_cases hb : b ∈ u
    · right
      apply ha.eq hu (hs s (mem_powersetCard.mpr ⟨hsQ,hsc⟩)).2
      intro z hz
      rcases mem_insert.mp (hide hz) with rfl|hh
      · exact False.elim (hua ⟨hz,hb⟩)
      · exact insert_subset_insert b hts hh
    · left
      apply ha.eq hu (hs s (mem_powersetCard.mpr ⟨hsQ,hsc⟩)).1
      intro z hz
      rcases mem_insert.mp (hide hz) with h|hh
      · exact mem_insert.mpr (Or.inl h)
      rcases mem_insert.mp hh with rfl|hh'
      · contradiction
      · exact mem_insert_of_mem (hts hh')
  rcases he with h|h
  · have ht : t = s := by unfold t; rw [h,erase_insert hsa,erase_eq_of_notMem hsb]
    rw [ht,h,hsc,card_insert_of_notMem hsa,hsc]
    simp
  · have ht : t = s := by
      unfold t
      rw [h,erase_eq_of_notMem (by simp [hab,hsa] : a ∉ insert b s),erase_insert hsb]
    rw [ht,h,hsc,card_insert_of_notMem hsb,hsc]
    simp

theorem three_levels {n r d : ℕ} {C X : Finset (Finset (Fin n))} {Q : Finset (Fin n)}
    (hd : 1 ≤ d) (hQ : Q.card = r+d)
    (h1 : Q.powersetCard (d+1) ⊆ C) (h2 : Q.powersetCard d ⊆ C)
    (h3 : shadow n (d-1) X ⊆ C) :
    (Q.powersetCard (d+1)).card + (Q.powersetCard r).card +
      (shadow n (d-1) X).card ≤ C.card := by
  have hdis : Disjoint (Q.powersetCard (d+1)) (Q.powersetCard d) := by
    apply disjoint_left.mpr
    intro s h h'
    have := (mem_powersetCard.mp h).2
    have := (mem_powersetCard.mp h').2
    omega
  have hdis' : Disjoint (Q.powersetCard (d+1) ∪ Q.powersetCard d) (shadow n (d-1) X) := by
    apply disjoint_left.mpr
    intro s h h'
    have := (mem_sh.mp h').1
    rcases mem_union.mp h with h|h <;> have := (mem_powersetCard.mp h).2 <;> omega
  have hh := card_le_card (union_subset (union_subset h1 h2) h3)
  rw [card_union_of_disjoint hdis',card_union_of_disjoint hdis] at hh
  rw [card_powersetCard r,Nat.choose_symm_of_eq_add hQ,← card_powersetCard]
  exact hh

theorem inside_shadow {n r d : ℕ} {𝒜 X : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hQ : Q.card = r+d)
    (hab : a ≠ b) (haQ : a ∉ Q) (hbQ : b ∉ Q) (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hx : ∀ t ∈ X, t ⊆ Q ∧ insert a (insert b t) ∈ 𝒜) :
    (Q.powersetCard (d+1)).card + (Q.powersetCard r).card +
      (shadow n (d-1) X).card ≤ ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card := by
  apply three_levels hd hQ
  · intro s h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp h
    obtain ⟨u,hsu,hu',huc⟩ := exists_subsuperset_card_eq hu (by omega : s.card ≤ r) (by omega)
    have hat : a ∉ s := fun h => haQ (hu h)
    have hbt : b ∉ s := fun h => hbQ (hu h)
    exact mem_image.mpr ⟨s,mem_sh.mpr ⟨hc,_,(hs u (mem_powersetCard.mpr ⟨hu',huc⟩)).1,
      hsu.trans (subset_insert _ _)⟩,by rw [erase_eq_of_notMem hat,erase_eq_of_notMem hbt]⟩
  · intro s h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp h
    have hat : a ∉ s := fun h => haQ (hu h)
    have hbt : b ∉ s := fun h => hbQ (hu h)
    exact mem_image.mpr ⟨insert a s,lift_side (fun t ht => (hs t ht).1) haQ hr.le
      (by omega) hu hc,by rw [erase_insert hat,erase_eq_of_notMem hbt]⟩
  · intro s h
    obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp h
    obtain ⟨htq,hit⟩ := hx _ ht
    have hat : a ∉ s := fun h => haQ (htq (hst h))
    have hbt : b ∉ s := fun h => hbQ (htq (hst h))
    have hat' : a ∉ insert b s := by simp [hab,hat]
    exact mem_image.mpr ⟨insert a (insert b s),mem_sh.mpr
      ⟨by rw [card_insert_of_notMem hat',card_insert_of_notMem hbt]; omega,
        _,hit,insert_subset_insert _ (insert_subset_insert _ hst)⟩,
      by rw [erase_insert hat',erase_insert hbt]⟩

theorem inside_bound {n r d : ℕ} {𝒜 X : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hQ : Q.card = r+d)
    (hab : a ≠ b) (haQ : a ∉ Q) (hbQ : b ∉ Q) (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hx : ∀ t ∈ X, t ⊆ Q ∧ insert a (insert b t) ∈ 𝒜)
    (hp : (𝒜.image (fun u => (u.erase a).erase b)) ⊆ (Q.powersetCard (r+1) ∪ Q.powersetCard r) ∪ X)
    (hge : ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card ≤ (𝒜.image (fun u => (u.erase a).erase b)).card) :
    (Q.powersetCard (d+1)).card + (shadow n (d-1) X).card ≤
      X.card + (Q.powersetCard (d-1)).card := by
  have h1 := inside_shadow hd hr hQ hab haQ hbQ hs hx
  have h2 := card_le_card hp
  have h3 := card_union_le (Q.powersetCard (r+1) ∪ Q.powersetCard r) X
  have h4 := card_union_le (Q.powersetCard (r+1)) (Q.powersetCard r)
  have hh : (Q.powersetCard (r+1)).card = (Q.powersetCard (d-1)).card := by
    rw [card_powersetCard,card_powersetCard]
    exact Nat.choose_symm_of_eq_add (by omega)
  omega

theorem inside_finish {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q E : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (hr : d+2 ≤ r) (hQ : Q.card = r+d)
    (hab : a ≠ b) (haQ : a ∉ Q) (hbQ : b ∉ Q) (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hmax : ∀ u ∈ 𝒜, u.card ≤ r+1)
    (hE : E ∈ 𝒜) (hEc : E.card = r+1) (haE : a ∈ E) (hbE : b ∈ E)
    (hsub : ∀ u ∈ 𝒜, u ⊆ insert a (insert b Q))
    (hge : ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card ≤ (𝒜.image (fun u => (u.erase a).erase b)).card)
    (ih : ∀ H : Finset (Finset (Fin n)), H.card < 𝒜.card → H.Nonempty → IsAntichain (· ⊆ ·) (H : Set (Finset (Fin n))) →
      H.vcDim ≤ (d+1) → (∀ u ∈ H, (d+1) + 1 ≤ u.card) → H.card ≤ (shadow n (d+1) H).card ∧
      (H.card = (shadow n (d+1) H).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), H = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1))) : ∀ u ∈ 𝒜, u.card = r+1 := by
  let P := (𝒜.image (fun u => (u.erase a).erase b))
  let X := P.filter (fun t => t.card < r)
  have hrow := fun u (hu : u ∈ 𝒜) =>
    row_inside ha hab haQ hbQ (by omega) hs hu (hmax u hu) (hsub u hu)
  have hx : ∀ t ∈ X, t ⊆ Q ∧ insert a (insert b t) ∈ 𝒜 ∧ d ≤ t.card := by
    intro t ht
    obtain ⟨h,htc⟩ := mem_filter.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    refine ⟨erase_pair_sub (hsub _ hu),?_⟩
    rcases hrow u hu with ⟨_,he,hc⟩|⟨hh,_⟩
    · have hh := hm _ hu
      exact ⟨he ▸ hu,by omega⟩
    · omega
  have hA : IsAntichain (· ⊆ ·) (X : Set (Finset (Fin n))) := by
    intro s hs' t ht hne hst
    obtain ⟨hsQ,hsA,_⟩ := hx _ hs'
    obtain ⟨htQ,htA,_⟩ := hx _ ht
    have h1 := ha.eq hsA htA (insert_subset_insert _ (insert_subset_insert _ hst))
    have hh : ∀ v : Finset (Fin n), v ⊆ Q →
        ((insert a (insert b v)).erase a).erase b = v := by
      intro v hv'
      have h1' : a ∉ v := fun h => haQ (hv' h)
      have h2' : b ∉ v := fun h => hbQ (hv' h)
      rw [erase_insert (by simp [hab,h1'] : a ∉ insert b v),erase_insert h2']
    exact hne ((hh s hsQ).symm.trans ((congrArg
      (fun u : Finset (Fin n) => (u.erase a).erase b) h1).trans (hh t htQ)))
  have hXP : X ⊆ P := filter_subset _ _
  have hXv : X.vcDim ≤ d+1 := Nat.le_trans (vcDim_mono hXP) (Nat.le_trans (pair_vc 𝒜 a b) hv)
  have hXc : X.card < 𝒜.card := by
    have hlt : X ⊂ P := by
      refine ⟨hXP,?_⟩
      intro h
      obtain ⟨s,_,hss,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
        (show r ≤ Q.card by omega)
      have has : a ∉ s := fun h => haQ (hss h)
      have hbs : b ∉ s := fun h => hbQ (hss h)
      have hsp : s ∈ P := mem_image.mpr ⟨_,(hs s (mem_powersetCard.mpr ⟨hss,hsc⟩)).1,
        by rw [erase_insert has,erase_eq_of_notMem hbs]⟩
      exact (Nat.ne_of_lt (mem_filter.mp (h hsp)).2) hsc
    exact lt_of_lt_of_le (card_lt_card hlt) card_image_le
  have hp : P ⊆ (Q.powersetCard (r+1) ∪ Q.powersetCard r) ∪ X := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    have hq := erase_pair_sub (hsub u hu)
    rcases hrow u hu with ⟨hlt,_⟩|⟨h|h,_⟩
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_image_of_mem _ hu,hlt⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_powersetCard.mpr ⟨hq,h⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨hq,h⟩))))
  have htest := inside_bound hd (by omega : d < r) hQ hab haQ hbQ hs
    (fun t ht => ⟨(hx t ht).1,(hx t ht).2.1⟩) hp hge
  obtain ⟨k,hk⟩ := inner_uniform hd (by omega : 2*(d+1) ≤ Q.card) hA hXv
    (fun t ht => (hx t ht).1) (fun t ht => (hx t ht).2.2)
    (fun H hH hn => ih H (lt_of_le_of_lt (card_le_card hH) hXc) hn
      (fun _ hs _ ht => hA (hH hs) (hH ht)) ((vcDim_mono hH).trans hXv)) htest
  have htE : (E.erase a).erase b ∈ X := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ hE,?_⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hbE⟩),card_erase_of_mem haE]
    omega
  have hc := hk _ htE
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hbE⟩),card_erase_of_mem haE] at hc
  intro u hu
  rcases hrow u hu with ⟨hlt,_,hu'⟩|⟨_,hu'⟩
  · have hh := hk ((u.erase a).erase b) (mem_filter.mpr ⟨mem_image_of_mem _ hu,hlt⟩)
    omega
  · exact hu'

/-! Transfer across a missing row -/

theorem common_on_side {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q R : Finset (Fin n)} {a x y : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d) (ha : a ∉ Q)
    (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜)
    (hk : ∀ t, x ∉ t → y ∉ t → insert x t ∈ shadow n (d+1) 𝒜 →
      insert y t ∈ shadow n (d+1) 𝒜 → t ⊆ R) :
    ((insert a Q).erase x).erase y ⊆ R := by
  intro z hz
  have h1 : x ∈ insert a Q := mem_insert_of_mem hx
  have h2 : y ∈ (insert a Q).erase x := mem_erase.mpr ⟨hxy.symm,mem_insert_of_mem hy⟩
  have h3 : d ≤ (((insert a Q).erase x).erase y).card := by
    rw [card_erase_of_mem h2,card_erase_of_mem h1,card_insert_of_notMem ha]
    omega
  obtain ⟨s,hss,hzs⟩ := grow_point hz hd h3
  obtain ⟨hsub,hsc⟩ := mem_powersetCard.mp hss
  have hxs : x ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hsub h)).2
  have hys : y ∉ s := fun h => notMem_erase _ _ (hsub h)
  have hsu := hsub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hsh : ∀ w ∈ Q, w ∉ s → insert w s ∈ shadow n (d+1) 𝒜 := by
    intro w hw hws
    have hw' : (insert w s).card = d+1 := by rw [card_insert_of_notMem hws,hsc]
    have hle : ((insert w s).erase a).card ≤ r :=
      Nat.le_trans (card_le_card (erase_subset _ _)) (by omega)
    have hsQ : (insert w s).erase a ⊆ Q := subset_insert_iff.mp
      (insert_subset (mem_insert_of_mem hw) hsu)
    obtain ⟨t,hst,htQ,htc⟩ := exists_subsuperset_card_eq hsQ hle (by omega)
    exact mem_sh.mpr ⟨hw',_,hs _ (mem_powersetCard.mpr ⟨htQ,htc⟩),subset_insert_iff.mpr hst⟩
  exact hk s hxs hys (hsh x hx hxs) (hsh y hy hys) hzs

theorem two_internal {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b x y : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hab : a ≠ b) (hmax : ∀ u ∈ 𝒜, u.card ≤ r+1)
    (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hl : (x ≠ y ∧ ∃ u ∈ 𝒜, x ∈ u ∧ y ∈ u) → ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ x ∉ R ∧ y ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert x t ∈ 𝒜 ∧ insert y t ∈ 𝒜) ∧
    (∀ t, x ∉ t → y ∉ t → insert x t ∈ shadow n (d+1) 𝒜 →
      insert y t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) :
    ∀ t ∈ (((insert a (insert b Q)).erase x).erase y).powersetCard r, insert x t ∈ 𝒜 ∧ insert y t ∈ 𝒜 := by
  have hsub : ({x,y} : Finset (Fin n)) ⊆ Q :=
    insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨u,hxyu,hu,huc⟩ := exists_subsuperset_card_eq hsub
    (show ({x,y} : Finset (Fin n)).card ≤ r by rw [card_pair hxy]; omega) (by omega)
  obtain ⟨R,k,_,hR,hxR,_,hs',hk⟩ := hl ⟨hxy,_,(hs u (mem_powersetCard.mpr ⟨hu,huc⟩)).1,
    mem_insert_of_mem (hxyu (mem_insert_self _ _)),mem_insert_of_mem (hxyu (by simp))⟩
  have h1 := common_on_side hd hr hq ha hx hy hxy (fun t ht => (hs t ht).1) hk
  have h2 := common_on_side hd hr hq hb hx hy hxy (fun t ht => (hs t ht).2) hk
  let C := insert a (insert b Q)
  have h3 : (C.erase x).erase y ⊆ R := by
    intro z hz
    simp only [C,mem_erase,mem_insert] at hz
    obtain ⟨hzy,hzx,hz'⟩ := hz
    rcases hz' with h|h
    · exact h1 (mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,mem_insert.mpr (Or.inl h)⟩⟩)
    · exact h2 (mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,mem_insert.mpr h⟩⟩)
  have hxC : x ∈ C := mem_insert_of_mem (mem_insert_of_mem hx)
  have hyC : y ∈ C.erase x := mem_erase.mpr ⟨hxy.symm,mem_insert_of_mem (mem_insert_of_mem hy)⟩
  have h4 : ((C.erase x).erase y).card = r+d := by
    rw [card_erase_of_mem hyC,card_erase_of_mem hxC]
    unfold C
    rw [card_insert_of_notMem (by simp [hab,ha] : a ∉ insert b Q),card_insert_of_notMem hb]
    omega
  have hle := card_le_card h3
  obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
    (show k ≤ R.card by omega)
  have h5 := hmax _ (hs' t (mem_powersetCard.mpr ⟨ht,htc⟩)).1
  rw [card_insert_of_notMem (fun h => hxR (ht h))] at h5
  have heq := eq_of_subset_of_card_le h3 (by omega)
  have hkr : r = k := by omega
  change ∀ t ∈ ((C.erase x).erase y).powersetCard r, _
  rw [heq,hkr]
  exact hs'

theorem first_label {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b y : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)
    (hy : y ∈ insert b Q)
    (hl : (a ≠ y ∧ ∃ u ∈ 𝒜, a ∈ u ∧ y ∈ u) → ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ a ∉ R ∧ y ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert a t ∈ 𝒜 ∧ insert y t ∈ 𝒜) ∧
    (∀ t, a ∉ t → y ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert y t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) :
    ∀ t ∈ (((insert a (insert b Q)).erase a).erase y).powersetCard r, insert a t ∈ 𝒜 ∧ insert y t ∈ 𝒜 := by
  have hn : a ∉ insert b Q := by simp [he.1,ha]
  rw [erase_insert hn]
  rcases mem_insert.mp hy with rfl|hy
  · rw [erase_insert hb]
    exact hs
  · have hne : b ≠ y := by rintro rfl; contradiction
    have heq : (insert b Q).erase y = insert b (Q.erase y) := by
      ext z
      simp only [mem_erase,mem_insert]
      grind
    rw [heq]
    exact transfer_link hd hr hq ha hb hy hA he hm hs hk hl

theorem flip_rich {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {x y : Fin n}
    (hl : (x ≠ y ∧ ∃ u ∈ 𝒜, x ∈ u ∧ y ∈ u) → ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ x ∉ R ∧ y ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert x t ∈ 𝒜 ∧ insert y t ∈ 𝒜) ∧
    (∀ t, x ∉ t → y ∉ t → insert x t ∈ shadow n (d+1) 𝒜 →
      insert y t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) :
    (y ≠ x ∧ ∃ u ∈ 𝒜, y ∈ u ∧ x ∈ u) → ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ y ∉ R ∧ x ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert y t ∈ 𝒜 ∧ insert x t ∈ 𝒜) ∧
    (∀ t, y ∉ t → x ∉ t → insert y t ∈ shadow n (d+1) 𝒜 →
      insert x t ∈ shadow n (d+1) 𝒜 → t ⊆ R) := by
  rintro ⟨hyx,u,hu,hy,hx⟩
  obtain ⟨R,k,hk,hR,hxR,hyR,h,h'⟩ := hl ⟨hyx.symm,u,hu,hx,hy⟩
  exact ⟨R,k,hk,hR,hyR,hxR,fun t ht => (h t ht).symm,fun t a b c e => h' t b a e c⟩

theorem crossing_fills {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q H : Finset (Fin n)} {a b x y : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hmax : ∀ u ∈ 𝒜, u.card ≤ r+1)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)
    (hH : H ∈ (insert a (insert b Q)).powersetCard (r+1))
    (hx : x ∈ H) (hy : y ∈ insert a (insert b Q)) (hyH : y ∉ H)
    (hl : (x ≠ y ∧ ∃ u ∈ 𝒜, x ∈ u ∧ y ∈ u) → ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ x ∉ R ∧ y ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert x t ∈ 𝒜 ∧ insert y t ∈ 𝒜) ∧
    (∀ t, x ∉ t → y ∉ t → insert x t ∈ shadow n (d+1) 𝒜 →
      insert y t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) :
    H ∈ 𝒜 := by
  let C := insert a (insert b Q)
  have hxy : x ≠ y := by rintro rfl; contradiction
  obtain ⟨hHC,hHc⟩ := mem_powersetCard.mp hH
  have hxc := hHC hx
  have hlabel : ∀ z w, z = a ∨ z = b → w ∈ C → z ≠ w →
      ((z ≠ w ∧ ∃ u ∈ 𝒜, z ∈ u ∧ w ∈ u) → ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ z ∉ R ∧ w ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert z t ∈ 𝒜 ∧ insert w t ∈ 𝒜) ∧
    (∀ t, z ∉ t → w ∉ t → insert z t ∈ shadow n (d+1) 𝒜 →
      insert w t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) →
      ∀ t ∈ ((C.erase z).erase w).powersetCard r, insert z t ∈ 𝒜 ∧ insert w t ∈ 𝒜 := by
    intro z w hz hw hne hlink
    rcases hz with hz|hz
    · subst z
      apply first_label hd hr hq ha hb hA he hm hs hk _ hlink
      exact (mem_insert.mp hw).resolve_left (Ne.symm hne)
    · subst z
      have hh : C = insert b (insert a Q) := insert_comm _ _ _
      rw [hh] at hw ⊢
      obtain ⟨hab,u,hu,hau,hbu⟩ := he
      exact first_label hd hr hq hb ha hA ⟨hab.symm,u,hu,hbu,hau⟩ hm
        (fun s h => (hs s h).symm) (fun t e e' h h' => hk t e' e h' h)
        ((mem_insert.mp hw).resolve_left (Ne.symm hne)) hlink
  have hside : ∀ t ∈ ((C.erase x).erase y).powersetCard r, insert x t ∈ 𝒜 ∧ insert y t ∈ 𝒜 := by
    by_cases hx' : x = a ∨ x = b
    · exact hlabel x y hx' hy hxy hl
    by_cases hy' : y = a ∨ y = b
    · have h' := hlabel y x hy' hxc hxy.symm (flip_rich hl)
      rw [erase_right_comm]
      exact fun t h => (h' _ h).symm
    have hxQ : x ∈ Q := by simp only [mem_insert] at hxc; tauto
    have hyQ : y ∈ Q := by simp only [mem_insert] at hy; tauto
    exact two_internal hd hr hq ha hb he.1 hmax hxQ hyQ hxy hs hl
  have hsub : H.erase x ⊆ (C.erase x).erase y := by
    intro z hz
    obtain ⟨hzx,hzH⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨hzx,hHC hzH⟩⟩
  have hhc : (H.erase x).card = r := by rw [card_erase_of_mem hx,hHc]; omega
  have hh := (hside _ (mem_powersetCard.mpr ⟨hsub,hhc⟩)).1
  rwa [insert_erase hx] at hh

/-! Necessary conditions in a minimal obstruction -/

theorem degree_pressure {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {t : Finset (Fin n)}
    (hm : ∀ u ∈ 𝒜, d+1 ≤ u.card)
    (hl : (shadow n d 𝒜).card ≤ 𝒜.card)
    (hstrict : ∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n d B).card)
    (ht : t.Nonempty) (hu : ∃ u ∈ 𝒜, t ⊆ u) :
    ((shadow n d 𝒜).filter (fun u => t ⊆ u)).card < (𝒜.filter (fun u => t ⊆ u)).card := by
  let S := shadow n d 𝒜
  let B := 𝒜.filter (fun u => ¬ t ⊆ u)
  let V := S.filter (fun u => ¬ t ⊆ u)
  obtain ⟨u,hu,htu⟩ := hu
  have hlt : B ⊂ 𝒜 :=
    ⟨filter_subset _ _,fun h => (mem_filter.mp (h hu)).2 htu⟩
  have hsub : shadow n d B ⊆ V := by
    intro s hs
    obtain ⟨hc,w,hw,hsw⟩ := mem_sh.mp hs
    obtain ⟨hw',hn⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_sh.mpr ⟨hc,w,hw',hsw⟩,fun h => hn (h.trans hsw)⟩
  have hcard : B.card < V.card := by
    rcases eq_empty_or_nonempty B with h|h
    · obtain ⟨x,hx⟩ := ht
      have hc : d ≤ (u.erase x).card := by
        rw [card_erase_of_mem (htu hx)]
        have := hm u hu
        omega
      obtain ⟨s,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hc
      rw [h,card_empty]
      exact card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_sh.mpr
        ⟨hsc,u,hu,hs.trans (erase_subset _ _)⟩,fun h => notMem_erase _ _ (hs (h hx))⟩⟩
    · exact lt_of_lt_of_le (hstrict B hlt h) (card_le_card hsub)
  have h1 : (𝒜.filter (fun u => t ⊆ u)).card + B.card = 𝒜.card := card_filter_add_card_filter_not _
  have h2 : ((shadow n d 𝒜).filter (fun u => t ⊆ u)).card + V.card = (shadow n d 𝒜).card :=
    card_filter_add_card_filter_not _
  omega

theorem sdiff_degree {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (t : Finset (Fin n)) :
    ((𝒜.filter (fun u => t ⊆ u)).image (fun u => u \ t)).card = (𝒜.filter (fun u => t ⊆ u)).card := by
  apply card_image_iff.mpr
  intro s hs u hu h
  exact (union_sdiff_of_subset (mem_filter.mp hs).2).symm.trans
    ((congrArg (fun v => t ∪ v) h).trans (union_sdiff_of_subset (mem_filter.mp hu).2))

theorem link_pressure {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hm : ∀ u ∈ 𝒜, d+1 ≤ u.card)
    (hl : (shadow n d 𝒜).card ≤ 𝒜.card)
    (hstrict : ∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n d B).card)
    (ih : ∀ k, k < d → 1 ≤ k → ∀ D : Finset (Finset (Fin n)), D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ k → (∀ u ∈ D, k + 1 ≤ u.card) →
      D.card ≤ (shadow n k D).card ∧
      (D.card = (shadow n k D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ k < r ∧ Q.card = r + k)) : ∀ (t : Finset (Fin n)), t.Nonempty → t.card ≤ d → (∃ u ∈ 𝒜, t ⊆ u) →
      ((shadow n d 𝒜).filter (fun u => t ⊆ u)).card < (𝒜.filter (fun u => t ⊆ u)).card ∧
      d - t.card < ((𝒜.filter (fun u => t ⊆ u)).image (fun u => u \ t)).vcDim := by
  intro t ht htc hu
  have hh := degree_pressure hm hl hstrict ht hu
  refine ⟨hh,?_⟩
  let L := ((𝒜.filter (fun u => t ⊆ u)).image (fun u => u \ t))
  let S := shadow n d 𝒜
  have hsub : shadow n (d-t.card) L ⊆ ((S.filter (fun u => t ⊆ u)).image (fun u => u \ t)) := by
    intro s hs
    obtain ⟨hc,u,hu',hsu⟩ := mem_sh.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu'
    obtain ⟨hv',htv⟩ := mem_filter.mp hv
    have hd : Disjoint s t := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hsu h)).2 h')
    have hst := union_subset (hsu.trans sdiff_subset) htv
    exact mem_image.mpr ⟨s ∪ t,mem_filter.mpr ⟨mem_sh.mpr
      ⟨by rw [card_union_of_disjoint hd]; omega,v,hv',hst⟩,subset_union_right⟩,
      by rw [union_sdiff_self,sdiff_eq_self_of_disjoint hd]⟩
  have h1 := card_le_card hsub
  rw [sdiff_degree] at h1
  have h2 : (shadow n (d-t.card) L).card < L.card := by
    have h3 : L.card = (𝒜.filter (fun u => t ⊆ u)).card := sdiff_degree 𝒜 t
    rw [h3]
    exact lt_of_le_of_lt h1 hh
  have hne : L.Nonempty := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) h2)
  have haL : IsAntichain (· ⊆ ·) (L : Set (Finset (Fin n))) := by
    intro s hs u h hne' hsu
    obtain ⟨s',hs',rfl⟩ := mem_image.mp hs
    obtain ⟨u',hu',rfl⟩ := mem_image.mp h
    obtain ⟨hs'',hts⟩ := mem_filter.mp hs'
    obtain ⟨hu'',htu⟩ := mem_filter.mp hu'
    have h3 : s' ⊆ u' := by
      have hx := union_subset_union (Subset.refl t) hsu
      rwa [union_sdiff_of_subset hts,union_sdiff_of_subset htu] at hx
    exact hne' (congrArg (fun v => v \ t) (ha.eq hs'' hu'' h3))
  have hmin : ∀ u ∈ L, d-t.card+1 ≤ u.card := by
    intro u hu'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu'
    obtain ⟨h,htv⟩ := mem_filter.mp hv
    rw [card_sdiff_of_subset htv]
    have := hm _ h
    omega
  by_contra! hv
  change L.vcDim ≤ d - t.card at hv
  by_cases h : 1 ≤ d-t.card
  · have htp := card_pos.mpr ht
    exact h2.not_ge (ih _ (by omega) h L hne haL hv hmin).1
  · have hz : d-t.card = 0 := by omega
    rw [hz] at hv h2
    obtain ⟨w,hw⟩ := hne
    have h3 : (shadow n 0 L).Nonempty := ⟨∅,mem_sh.mpr ⟨rfl,w,hw,empty_subset _⟩⟩
    have := card_pos.mpr h3
    have := vc_zero_card hv
    omega

theorem shadow_sub {n d : ℕ} {B A : Finset (Finset (Fin n))} (h : B ⊆ A) :
    shadow n d B ⊆ shadow n d A := by
  intro s hs
  obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp hs
  exact mem_sh.mpr ⟨hc,t,h ht,hst⟩

theorem exact_size {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} (hne : 𝒜.Nonempty)
    (hm : ∀ u ∈ 𝒜, d+1 ≤ u.card)
    (hge : (shadow n d 𝒜).card ≤ 𝒜.card) (hs : ∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n d B).card) :
    𝒜.card = (shadow n d 𝒜).card := by
  obtain ⟨u,hu⟩ := hne
  have hh := card_erase_add_one hu
  rcases eq_empty_or_nonempty (𝒜.erase u) with h|h
  · have h0 := card_eq_zero.mpr h
    obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
      (show d ≤ u.card by have := hm _ hu; omega)
    have hp := card_pos.mpr (show (shadow n d 𝒜).Nonempty from ⟨t,mem_sh.mpr ⟨htc,u,hu,ht⟩⟩)
    omega
  · have hl := hs _ (erase_ssubset hu) h
    have hv := card_le_card (shadow_sub (d := d) (erase_subset u 𝒜))
    omega

theorem every_edge_matches {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hs : ∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n d B).card) (he : 𝒜.card = (shadow n d 𝒜).card) :
    ∀ (u : ↥𝒜) (s : ↥(shadow n d 𝒜)), s.val ⊆ u.val →
      ∃ m : ↥𝒜 ≃ ↥(shadow n d 𝒜), m u = s ∧ ∀ v, (m v).val ⊆ v.val := by
  classical
  intro u s hsu
  let L := fun v : ↥𝒜 => if v = u then ({s.val} : Finset (Finset (Fin n))) else v.val.powersetCard d
  have hh : ∀ Z : Finset (↥𝒜), Z.card ≤ (Z.biUnion L).card := by
    intro Z
    let B := (Z.erase u).image Subtype.val
    have hB : B ⊂ 𝒜 := by
      constructor
      · intro t ht
        obtain ⟨v,_,rfl⟩ := mem_image.mp ht
        exact v.property
      · intro h
        obtain ⟨v,hv,heq⟩ := mem_image.mp (h u.property)
        exact (mem_erase.mp hv).1 (Subtype.ext heq)
    have hBc : B.card = (Z.erase u).card := card_image_of_injective _ Subtype.val_injective
    have hZ : Z.card ≤ (Z.erase u).card + 1 := by
      by_cases h : u ∈ Z
      · exact (card_erase_add_one h).symm.le
      · rw [erase_eq_of_notMem h]; omega
    rcases eq_empty_or_nonempty B with hh|hh
    · rcases eq_empty_or_nonempty Z with h|⟨v,hv⟩
      · simp [h]
      have hvu : v = u := by
        by_contra h
        have hmem : v.val ∈ B := mem_image_of_mem _ (mem_erase.mpr ⟨h,hv⟩)
        rw [hh] at hmem
        exact notMem_empty _ hmem
      subst v
      have h1 := card_pos.mpr (show (Z.biUnion L).Nonempty from
        ⟨s.val,mem_biUnion.mpr ⟨u,hv,by simp [L]⟩⟩)
      have := card_eq_zero.mpr hh
      omega
    · have hsub : shadow n d B ⊆ Z.biUnion L := by
        intro t ht
        obtain ⟨hc,w,hw,htw⟩ := mem_sh.mp ht
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
        obtain ⟨hvu,hv'⟩ := mem_erase.mp hv
        exact mem_biUnion.mpr ⟨v,hv',by rw [show L v = v.val.powersetCard d from if_neg hvu]; exact mem_powersetCard.mpr ⟨htw,hc⟩⟩
      have h1 := hs _ hB hh
      have h2 := card_le_card hsub
      omega
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hh
  have hfu : f u = s.val := by simpa [L] using hf' u
  have hmem : ∀ v, f v ∈ shadow n d 𝒜 ∧ f v ⊆ v.val := by
    intro v
    by_cases h : v = u
    · subst v
      rw [hfu]
      exact ⟨s.property,hsu⟩
    · have hm : f v ∈ v.val.powersetCard d := by simpa [L,h] using hf' v
      obtain ⟨hv,hc⟩ := mem_powersetCard.mp hm
      exact ⟨mem_sh.mpr ⟨hc,_,v.property,hv⟩,hv⟩
  let g : ↥𝒜 → ↥(shadow n d 𝒜) := fun v => ⟨f v,(hmem v).1⟩
  have hbij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    exact ⟨fun x y hxy => hf (congrArg Subtype.val hxy),by simpa only [Fintype.card_coe] using he⟩
  exact ⟨Equiv.ofBijective g hbij,Subtype.ext hfu,fun v => (hmem v).2⟩

theorem smaller_strict {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d)
    (hm : ∀ u ∈ 𝒜, d+1 ≤ u.card) (ih : ∀ H : Finset (Finset (Fin n)), H.card < 𝒜.card → H.Nonempty → IsAntichain (· ⊆ ·) (H : Set (Finset (Fin n))) →
      H.vcDim ≤ d → (∀ u ∈ H, d + 1 ≤ u.card) → H.card ≤ (shadow n d H).card ∧
      (H.card = (shadow n d H).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), H = Q.powersetCard r ∧ d < r ∧ Q.card = r + d)) :
    ∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n d B).card := by
  intro B hB hn
  have haB : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))) := fun _ hs _ ht => ha (hB.1 hs) (hB.1 ht)
  obtain ⟨hl,he⟩ := ih _ (card_lt_card hB) hn haB ((vcDim_mono hB.1).trans hv)
    (fun u hu => hm _ (hB.1 hu))
  refine lt_of_le_of_ne hl ?_
  intro h
  obtain ⟨Q,r,hq,hr,hc⟩ := he.mp h
  have hh := close_layer ha hv hr hc (hq ▸ hB.1)
  exact hB.2 (hh.trans hq.symm).subset

theorem no_uniform {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} (hno : ¬ (∃ (Q : Finset (Fin n)) (e k : ℕ), d < e ∧ d < k ∧ Q.powersetCard e ⊆ 𝒜 ∧
      (∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = k)))
    {k : ℕ} (hk : d < k) (hu : ∀ u ∈ 𝒜, u.card = k) : False := by
  apply hno
  refine ⟨∅,k,k,hk,hk,?_,fun u h => Or.inr (hu u h)⟩
  intro t ht
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp ht
  have := card_le_card h1
  rw [card_empty] at this
  omega

theorem matched_card {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} (hne : 𝒜.Nonempty)
    (hm : ∀ u ∈ 𝒜, d+1 ≤ u.card) (hs : ∀ (u : ↥𝒜) (s : ↥(shadow n d 𝒜)), s.val ⊆ u.val →
      ∃ m : ↥𝒜 ≃ ↥(shadow n d 𝒜), m u = s ∧ ∀ v, (m v).val ⊆ v.val) :
    𝒜.card = (shadow n d 𝒜).card := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨s,_,hsu,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
    (show d ≤ u.card by have := hm u hu; omega)
  obtain ⟨m,_⟩ := hs ⟨u,hu⟩ ⟨s,mem_sh.mpr ⟨hsc,u,hu,hsu⟩⟩ hsu
  simpa only [Fintype.card_coe] using Fintype.card_congr m

end ZShadow

open ZShadow

/-- One pair in a largest member whose two projections tie. -/
def H1 : Prop :=
  ∀ (n d r : ℕ), 2 ≤ d → d+2 ≤ r → ∀ 𝒜 : Finset (Finset (Fin n)),
    (IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) → 𝒜.vcDim ≤ d+1 →
    (∀ u ∈ 𝒜, d+2 ≤ u.card) → (∀ u ∈ 𝒜, u.card ≤ r+1) →
    (∃ u ∈ 𝒜, u.card = r+1) →
    (¬ ∃ (Q : Finset (Fin n)) (e k : ℕ), (d+1) < e ∧ (d+1) < k ∧ Q.powersetCard e ⊆ 𝒜 ∧
      (∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = k)) →
    (∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n (d+1) B).card) →
    (∀ (u : ↥𝒜) (s : ↥(shadow n (d+1) 𝒜)), s.val ⊆ u.val →
      ∃ m : ↥𝒜 ≃ ↥(shadow n (d+1) 𝒜), m u = s ∧ ∀ v, (m v).val ⊆ v.val) →
    (∀ (t : Finset (Fin n)), t.Nonempty → t.card ≤ (d+1) → (∃ u ∈ 𝒜, t ⊆ u) →
      ((shadow n (d+1) 𝒜).filter (fun u => t ⊆ u)).card < (𝒜.filter (fun u => t ⊆ u)).card ∧
      (d+1) - t.card < ((𝒜.filter (fun u => t ⊆ u)).image (fun u => u \ t)).vcDim) →
    (∀ x y, (x ≠ y ∧ ∃ u ∈ 𝒜, x ∈ u ∧ y ∈ u) →
      ((shadow n (d+1) 𝒜).image (fun u => (u.erase x).erase y)).card ≤ (𝒜.image (fun u => (u.erase x).erase y)).card) →
    ∃ E ∈ 𝒜, E.card = r+1 ∧ ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧
      (𝒜.image (fun u => (u.erase x).erase y)).card ≤ ((shadow n (d+1) 𝒜).image (fun u => (u.erase x).erase y)).card

/-- Across a missing member of an exposed layer, find a tying pair. -/
def H2 : Prop :=
  ∀ (n d r : ℕ), 2 ≤ d → d+2 ≤ r → ∀ 𝒜 : Finset (Finset (Fin n)),
    (IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) → 𝒜.vcDim ≤ d+1 →
    (∀ u ∈ 𝒜, d+2 ≤ u.card) → (∀ u ∈ 𝒜, u.card ≤ r+1) →
    (∃ u ∈ 𝒜, u.card = r+1) →
    (¬ ∃ (Q : Finset (Fin n)) (e k : ℕ), (d+1) < e ∧ (d+1) < k ∧ Q.powersetCard e ⊆ 𝒜 ∧
      (∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = k)) →
    (∀ B : Finset (Finset (Fin n)), B ⊂ 𝒜 → B.Nonempty → B.card < (shadow n (d+1) B).card) →
    (∀ (u : ↥𝒜) (s : ↥(shadow n (d+1) 𝒜)), s.val ⊆ u.val →
      ∃ m : ↥𝒜 ≃ ↥(shadow n (d+1) 𝒜), m u = s ∧ ∀ v, (m v).val ⊆ v.val) →
    (∀ (t : Finset (Fin n)), t.Nonempty → t.card ≤ (d+1) → (∃ u ∈ 𝒜, t ⊆ u) →
      ((shadow n (d+1) 𝒜).filter (fun u => t ⊆ u)).card < (𝒜.filter (fun u => t ⊆ u)).card ∧
      (d+1) - t.card < ((𝒜.filter (fun u => t ⊆ u)).image (fun u => u \ t)).vcDim) →
    (∀ x y, (x ≠ y ∧ ∃ u ∈ 𝒜, x ∈ u ∧ y ∈ u) →
      ((shadow n (d+1) 𝒜).image (fun u => (u.erase x).erase y)).card ≤ (𝒜.image (fun u => (u.erase x).erase y)).card) →
    ∀ E ∈ 𝒜, E.card = r+1 → ∀ a ∈ E, ∀ b ∈ E, a ≠ b →
    ∀ Q : Finset (Fin n), Q.card = r+d → a ∉ Q → b ∉ Q →
    E ⊆ insert a (insert b Q) →
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) →
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q) →
    (∃ u ∈ 𝒜, ¬ u ⊆ insert a (insert b Q)) →
    (∃ H ∈ (insert a (insert b Q)).powersetCard (r+1), H ∉ 𝒜) →
    ∃ H ∈ (insert a (insert b Q)).powersetCard (r+1), H ∉ 𝒜 ∧
      ∃ x ∈ H, ∃ y ∈ insert a (insert b Q), y ∉ H ∧
        (𝒜.image (fun u => (u.erase x).erase y)).card ≤ ((shadow n (d+1) 𝒜).image (fun u => (u.erase x).erase y)).card

theorem reduce_one_size (start : H1) (cross : H2) {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hd : 2 ≤ d) (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (hv : 𝒜.vcDim ≤ d+1) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (low : ∀ k, k < (d+1) → 1 ≤ k → ∀ D : Finset (Finset (Fin n)), D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ k → (∀ u ∈ D, k + 1 ≤ u.card) →
      D.card ≤ (shadow n k D).card ∧
      (D.card = (shadow n k D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ k < r ∧ Q.card = r + k))
    (small : ∀ H : Finset (Finset (Fin n)), H.card < 𝒜.card → H.Nonempty → IsAntichain (· ⊆ ·) (H : Set (Finset (Fin n))) →
      H.vcDim ≤ (d+1) → (∀ u ∈ H, (d+1) + 1 ≤ u.card) → H.card ≤ (shadow n (d+1) H).card ∧
      (H.card = (shadow n (d+1) H).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), H = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1))) : 𝒜.card ≤ (shadow n (d+1) 𝒜).card ∧
      (𝒜.card = (shadow n (d+1) 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1)) := by
  by_cases hblock : ∃ (Q : Finset (Fin n)) (e k : ℕ), (d+1) < e ∧ (d+1) < k ∧ Q.powersetCard e ⊆ 𝒜 ∧
      (∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = k)
  · obtain ⟨Q,e,k,he,hk,hl,hs⟩ := hblock
    exact complete_block_all (by omega) hne ha hv he hk hl hs
  rcases lt_or_ge 𝒜.card (shadow n (d+1) 𝒜).card with hh|hh
  · exact ⟨hh.le,fun h => False.elim (hh.ne h),equal_of_layer⟩
  exfalso
  have hd' : 1 ≤ d := by omega
  have ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := fun D _ _ _ _ => low d (by omega) hd' D
  have strict := smaller_strict ha hv hm small
  have matchings := every_edge_matches strict (exact_size hne hm hh strict)
  have pressure := link_pressure ha hm hh strict low
  have bounds : ∀ x y, (x ≠ y ∧ ∃ u ∈ 𝒜, x ∈ u ∧ y ∈ u) →
      ((shadow n (d+1) 𝒜).image (fun u => (u.erase x).erase y)).card ≤ (𝒜.image (fun u => (u.erase x).erase y)).card :=
    fun _ _ he => (pair_comparison hd' ha hv hm he ih hh).1
  obtain ⟨u,hu,hmax⟩ := exists_max_image 𝒜 Finset.card hne
  let r := u.card - 1
  have huc := hm u hu
  have heq : u.card = r+1 := by unfold r; omega
  have hupper : ∀ t ∈ 𝒜, t.card ≤ r+1 := fun t ht => (hmax t ht).trans_eq heq
  have hr : d+2 ≤ r := by
    by_contra! h
    exact no_uniform hblock (by omega : d+1 < r+1)
      (fun t ht => by have := hupper t ht; have := hm t ht; omega)
  have hex : ∃ t ∈ 𝒜, t.card = r+1 := ⟨u,hu,heq⟩
  obtain ⟨E,hE,hEc,a,haE,b,hbE,hab,hpair⟩ :=
    start n d r hd hr 𝒜 ha hv hm hupper hex hblock strict matchings pressure bounds
  obtain ⟨Q,k,hk,hQ,haQ,hbQ,hs,hc⟩ := (pair_comparison hd' ha hv hm
    ⟨hab,E,hE,haE,hbE⟩ ih hh).2 hpair
  obtain ⟨hhk,heQ⟩ := rich_size hd' hQ haQ ha hE
    (fun t ht => (hupper t ht).trans_eq hEc.symm) (hm E hE) hab haE hbE hs hc
  have hk' : k = r := by omega
  subst k
  have houtside : ∃ t ∈ 𝒜, ¬ t ⊆ insert a (insert b Q) := by
    by_contra! hin
    exact no_uniform hblock (by omega : d+1 < r+1)
      (inside_finish hd' hr hQ hab haQ hbQ hs ha hv hm hupper hE hEc haE hbE hin
        (bounds a b ⟨hab,E,hE,haE,hbE⟩) small)
  have hmissing : ∃ H ∈ (insert a (insert b Q)).powersetCard (r+1), H ∉ 𝒜 := by
    by_contra! hin
    have hcard : (insert a (insert b Q)).card = r+1+(d+1) := by
      rw [card_insert_of_notMem (by simp [hab,haQ] : a ∉ insert b Q),
        card_insert_of_notMem hbQ]
      omega
    have hfull := close_layer ha hv (by omega : d+1 < r+1) hcard (fun _ h => hin _ h)
    exact no_uniform hblock (by omega : d+1 < r+1)
      (fun t ht => (mem_powersetCard.mp (hfull ▸ ht)).2)
  obtain ⟨H,hH,hH',x,hx,y,hy,hyH,hcross⟩ :=
    cross n d r hd hr 𝒜 ha hv hm hupper hex hblock strict matchings pressure bounds
      E hE hEc a haE b hbE hab Q hQ haQ hbQ heQ hs hc houtside hmissing
  exact hH' (crossing_fills hd' hk hQ haQ hbQ ha ⟨hab,E,hE,haE,hbE⟩ hm hupper
    hs hc hH hx hy hyH (fun he => (pair_comparison hd' ha hv hm he ih hh).2 hcross))

/-- Conversely, the two tests impose no extra conjecture. -/
theorem necessity (h : ∀ (n d : ℕ), 1 ≤ d → ∀ D : Finset (Finset (Fin n)), D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d)) : H1 ∧ H2 := by
  have key : ∀ n d (𝒜 : Finset (Finset (Fin n))), IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) →
      𝒜.vcDim ≤ d+1 → (∀ u ∈ 𝒜, d+2 ≤ u.card) → 𝒜.Nonempty →
      (¬ ∃ (Q : Finset (Fin n)) (e k : ℕ), (d+1) < e ∧ (d+1) < k ∧ Q.powersetCard e ⊆ 𝒜 ∧
      (∀ u ∈ 𝒜, u ∈ Q.powersetCard e ∨ u.card = k)) → (∀ (u : ↥𝒜) (s : ↥(shadow n (d+1) 𝒜)), s.val ⊆ u.val →
      ∃ m : ↥𝒜 ≃ ↥(shadow n (d+1) 𝒜), m u = s ∧ ∀ v, (m v).val ⊆ v.val) → False := by
    intro n d 𝒜 ha hv hm hn hb hmatch
    obtain ⟨Q,k,hQ,hk,_⟩ := (h n (d+1) (by omega) 𝒜 hn ha hv hm).2.mp
      (matched_card hn hm hmatch)
    exact no_uniform hb hk (fun u hu => (mem_powersetCard.mp (hQ ▸ hu)).2)
  constructor
  · intro n d r _ _ 𝒜 ha hv hm _ hn hb _ hmatch
    obtain ⟨u,hu,_⟩ := hn
    exact False.elim (key n d 𝒜 ha hv hm ⟨u,hu⟩ hb hmatch)
  · intro n d r _ _ 𝒜 ha hv hm _ hn hb _ hmatch
    obtain ⟨u,hu,_⟩ := hn
    exact False.elim (key n d 𝒜 ha hv hm ⟨u,hu⟩ hb hmatch)

theorem main : H1 → H2 → type_of% @OMA.S_antichain_shadow_bounded_vc_dimension_c2.main := by
  intro h1 h2 n d hd
  induction d using Nat.strong_induction_on with
  | h d low =>
    rcases d with _|d
    · omega
    by_cases hd' : 2 ≤ d
    · suffices ∀ m : ℕ, ∀ 𝒜 : Finset (Finset (Fin n)), 𝒜.card = m → 𝒜.Nonempty →
          IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.vcDim ≤ d+1 →
          (∀ u ∈ 𝒜, d+2 ≤ u.card) → 𝒜.card ≤ (shadow n (d+1) 𝒜).card ∧
      (𝒜.card = (shadow n (d+1) 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1)) from
        fun 𝒜 => this 𝒜.card 𝒜 rfl
      intro m
      induction m using Nat.strong_induction_on with
      | h m small =>
        intro 𝒜 he hn ha hv hm
        exact reduce_one_size h1 h2 hd' hn ha hv hm low
          (fun H hH => small H.card (by omega) H rfl)
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
      · exact fun _ => one_all
      · exact fun _ => two_all

end OMA.R_antichain_shadow_bounded_vc_dimension_c2_R1
