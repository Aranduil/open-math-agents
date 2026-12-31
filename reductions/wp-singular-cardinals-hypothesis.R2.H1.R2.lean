import OMAReductions.R_wp_singular_cardinals_hypothesis_R2

-- Reduction wp-singular-cardinals-hypothesis.R2.H1.R2 of step wp-singular-cardinals-hypothesis.R2.H1
-- Credit: @kumagi

/-!
# Simultaneous thinning at a single successor

Think of each column as a partition of the row set. Can we keep a full-size
set of rows while reducing every column's palette by one cardinal step?
For a fixed tail above the continuum and fixed successor, this is exactly
the omission of that successor from the pointwise subproduct spectrum.
-/

open Cardinal Ordinal Set Order
open OMA.R_wp_singular_cardinals_hypothesis_R2
  (large_coordinates strict_bound interval compress union_bound converse)

namespace OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2

def H1 : Prop := ∀ (P : Type) [Preorder P] (c : Cardinal.{0}), ℵ₀ ≤ c →
  Order.cof P = succ c →
  ∃ f : (succ c).ord.ToType → P, ∀ p : P, #({i | f i ≤ p} : Set (succ c).ord.ToType) ≤ c

def H2 : Prop := (aleph.{0} ω).IsStrongLimit →
  ∃ (m : ℕ) (c : Cardinal.{0}), (2 : Cardinal.{0}) ^ ℵ₀ < aleph m ∧
    aleph ω ≤ c ∧ c < aleph (aleph 1).ord ∧
    ∀ (Y : ℕ → Type), (∀ n, #(Y n) ≤ succ (aleph ((m+n : ℕ) : Ordinal))) →
    ∀ f : (succ c).ord.ToType → ∀ n, Y n,
      ∃ T : Set (succ c).ord.ToType, c < #T ∧
        ∀ n, #((fun i => f i n) '' T) ≤ aleph ((m+n : ℕ) : Ordinal)

/-- Diagonalize against each initial segment of a cofinal enumeration.
The rows need not be increasing. -/
theorem escape : H1 := by
  classical
  intro P _ c hc h
  let I := (succ c).ord.ToType
  have sz : #I = succ c := Cardinal.mk_ord_toType _
  have small (i : I) : #(Set.Iic i) ≤ c := by
    have e := Cardinal.mk_Iic_lt i (by rw [sz]; exact Ordinal.type_toType _ |>.symm)
      (by rw [sz]; exact hc.trans (le_succ _))
    exact Order.lt_succ_iff.mp (e.trans_eq sz)
  obtain ⟨F, co, card⟩ := Order.exists_cof_eq P
  obtain ⟨e⟩ := Cardinal.eq.mp (show #I = #F from sz.trans (card.trans h).symm)
  let a (i : I) : P := e i
  have avoid (i : I) : ∃ p : P, ∀ j ≤ i, ¬ p ≤ a j := by
    by_contra! hb
    have dom : IsCofinal (a '' Set.Iic i) := by
      intro p
      obtain ⟨j, hj, le⟩ := hb p
      exact ⟨a j, ⟨j,hj,rfl⟩, le⟩
    have bad := (Order.cof_le dom).trans (Cardinal.mk_image_le.trans (small i))
    rw [h] at bad
    exact (lt_succ c).not_ge bad
  choose f hf using avoid
  refine ⟨f, fun p => ?_⟩
  obtain ⟨q, hq, hp⟩ := co p
  obtain ⟨j, hj⟩ := e.surjective ⟨q,hq⟩
  have le : p ≤ a j := by unfold a; rw [hj]; exact hp
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (small j)
  intro i hi
  exact le_of_not_ge fun hji => hf i j hji ((show f i ≤ p from hi).trans le)

/-- Restrict the matrix to a putative cofinal subproduct. A thin palette
has a strict upper bound in each regular coordinate. -/
theorem omit_cof (diag : H1) (m : ℕ) (c : Cardinal.{0}) (hc : ℵ₀ ≤ c)
    (thin :
    ∀ (Y : ℕ → Type), (∀ n, #(Y n) ≤ succ (aleph ((m+n : ℕ) : Ordinal))) →
    ∀ f : (succ c).ord.ToType → ∀ n, Y n,
      ∃ T : Set (succ c).ord.ToType, c < #T ∧
        ∀ n, #((fun i => f i n) '' T) ≤ aleph ((m+n : ℕ) : Ordinal)) :
    let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
    ∀ s : Set ℕ, Order.cof (∀ i : s, X i.val) ≠ succ c := by
  classical
  intro X s bad
  have sz (n : ℕ) : #(X n) = succ (aleph ((m+n : ℕ) : Ordinal)) := Cardinal.mk_ord_toType _
  have base (n : ℕ) : Nonempty (X n) := Cardinal.mk_ne_zero_iff.mp
    (by rw [sz]; exact (zero_le.trans_lt (lt_succ _)).ne')
  obtain ⟨f, hf⟩ := diag _ c hc bad
  let g (i : (succ c).ord.ToType) (n : ℕ) : X n :=
    if hn : n ∈ s then f i ⟨n,hn⟩ else Classical.choice (base n)
  obtain ⟨T, ht, small⟩ := thin X (fun n => (sz n).le) g
  have bound (n : ℕ) : ∃ x : X n, ∀ i ∈ T, g i n < x := by
    let D := (fun i => g i n) '' T
    have low : #D < Order.cof (X n) := by
      unfold X
      rw [Ordinal.cof_toType, (Cardinal.isRegular_succ (aleph0_le_aleph _)).cof_ord]
      exact (small n).trans_lt (lt_succ _)
    obtain ⟨x, hx⟩ := strict_bound (fun a : D => a.val) low
    exact ⟨x, fun i hi => hx ⟨g i n, i, hi, rfl⟩⟩
  choose b hb using bound
  apply ht.not_ge
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (hf (fun j => b j.val))
  intro i hi
  change f i ≤ _
  intro j
  simpa only [g, dif_pos j.property] using (hb j.val i hi).le

/-- Even though thinning asks only for one large set of rows, the absence
of the subproduct cofinality gives a cover of *all* rows by c thin pieces. -/
theorem cover (m : ℕ) (c : Cardinal.{0}) (hm : (2 : Cardinal.{0})^ℵ₀ < aleph m)
    (hc : aleph ω ≤ c)
    (miss : ∀ s : Set ℕ, Order.cof (∀ i : s,
      (succ (aleph.{0} ((m+i.val : ℕ) : Ordinal))).ord.ToType) ≠ succ c)
    (Y : ℕ → Type) (sz : ∀ n, #(Y n) ≤ succ (aleph ((m+n : ℕ) : Ordinal)))
    (f : (succ c).ord.ToType → ∀ n, Y n) :
    ∃ C : Set (Set (succ c).ord.ToType), #C ≤ c ∧ ⋃₀ C = Set.univ ∧
      ∀ T ∈ C, ∀ n, #((fun i => f i n) '' T) ≤ aleph ((m+n : ℕ) : Ordinal) := by
  classical
  let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
  have xs (n : ℕ) : #(X n) = succ (aleph ((m+n : ℕ) : Ordinal)) := Cardinal.mk_ord_toType _
  have emb (n : ℕ) : Nonempty (Y n ↪ X n) :=
    (Cardinal.le_def _ _).mp ((sz n).trans_eq (xs n).symm)
  let e (n : ℕ) := Classical.choice (emb n)
  let g (i : (succ c).ord.ToType) (n : ℕ) := e n (f i n)
  have hr : #(Set ℕ) ≤ c := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact hm.le.trans ((aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)).le.trans hc)
  obtain ⟨G, hG, dom⟩ := compress X (large_coordinates m hm) c
    ((aleph0_le_aleph _).trans hc) hr miss (range g)
    (Cardinal.mk_range_le.trans (Cardinal.mk_ord_toType _).le)
  let T (b : G) := {i | g i ≤ b.val}
  refine ⟨range T, Cardinal.mk_range_le.trans hG, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro i
    obtain ⟨b, hb, le⟩ := dom (g i) ⟨i,rfl⟩
    exact Set.mem_sUnion.mpr ⟨T ⟨b,hb⟩, ⟨⟨b,hb⟩,rfl⟩, le⟩
  · rintro _ ⟨b, rfl⟩ n
    have cap : #(Set.Iic (b.val n)) ≤ aleph ((m+n : ℕ) : Ordinal) := by
      have h := Cardinal.mk_Iic_lt (b.val n) (by rw [xs]; exact (Ordinal.type_toType _).symm)
        (by rw [xs]; exact (aleph0_le_aleph _).trans (le_succ _))
      exact Order.lt_succ_iff.mp (h.trans_eq (xs n))
    rw [← Cardinal.mk_image_eq (e n).injective]
    apply le_trans _ cap
    apply Cardinal.mk_le_mk_of_subset
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact (show g i ≤ b.val from hi) n

theorem at_one_successor (m : ℕ) (c : Cardinal.{0})
    (hm : (2 : Cardinal.{0})^ℵ₀ < aleph m) (hc : aleph ω ≤ c) :
    (∀ s : Set ℕ, Order.cof (∀ i : s,
      (succ (aleph.{0} ((m+i.val : ℕ) : Ordinal))).ord.ToType) ≠ succ c) ↔
    ∀ (Y : ℕ → Type), (∀ n, #(Y n) ≤ succ (aleph ((m+n : ℕ) : Ordinal))) →
    ∀ f : (succ c).ord.ToType → ∀ n, Y n,
      ∃ T : Set (succ c).ord.ToType, c < #T ∧
        ∀ n, #((fun i => f i n) '' T) ≤ aleph ((m+n : ℕ) : Ordinal) := by
  have inf := (aleph0_le_aleph _).trans hc
  refine ⟨?_, omit_cof escape m c inf⟩
  intro miss Y sz f
  obtain ⟨C, size, full, thin⟩ := cover m c hm hc miss Y sz f
  have big : ∃ T ∈ C, c < #T := by
    by_contra! small
    have h := union_bound c inf size (fun t : C => t.val) (fun t => small t.val t.property)
    rw [← Set.sUnion_eq_iUnion, full, Cardinal.mk_univ,
      Cardinal.mk_ord_toType] at h
    exact (lt_succ c).not_ge h
  obtain ⟨T, ht, high⟩ := big
  exact ⟨T, high, thin T ht⟩

-- The following bound is reused from @Ethant35 (#264790), who credits:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/wp-singular-cardinals-hypothesis.R1.H1.lean#L22-L56 (via LTS Wiki)
private lemma power_bound (sl : (aleph.{0} ω).IsStrongLimit) :
    (2 : Cardinal.{0}) ^ aleph ω ≤ (aleph ω) ^ ℵ₀ := by
  let f : ℕ → Cardinal.{0} := fun n => aleph (n : Ordinal)
  have hf (n : ℕ) : f n < aleph ω := aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)
  have hs : aleph ω ≤ Cardinal.sum f := by
    rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun a => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp a.2
    rw [hn]
    exact Cardinal.le_sum f n
  calc
    _ ≤ (2 : Cardinal.{0}) ^ Cardinal.sum f := Cardinal.power_le_power_left (by norm_num) hs
    _ = Cardinal.prod (fun n : ℕ => (2 : Cardinal.{0}) ^ f n) := Cardinal.power_sum 2 f
    _ ≤ Cardinal.prod (fun _ : ℕ => aleph ω) :=
      Cardinal.prod_le_prod _ _ fun n => (sl.isStrongPrelimit (hf n)).le
    _ = aleph ω ^ Cardinal.mk ℕ := Cardinal.prod_const' ℕ _
    _ = aleph ω ^ ℵ₀ := by rw [Cardinal.mk_nat]

theorem bound_of_thinning (diag : H1) (thin : H2) :
    (aleph.{0} ω).IsStrongLimit → (2 : Cardinal.{0}) ^ aleph ω < aleph (aleph 1).ord := by
  intro sl
  obtain ⟨m, c, hm, hc, hi, th⟩ := thin sl
  have gap := omit_cof diag m c ((aleph0_le_aleph _).trans hc) th
  apply lt_of_le_of_lt _ hi
  by_contra! large
  obtain ⟨s, hs⟩ := interval sl m hm c hc hi (large.trans_le (power_bound sl))
  exact gap s hs

/-- Under the cardinal arithmetic bound, take c to be the power set size.
Then every subproduct is already too small to have cofinality c⁺. -/
theorem exact_test : H2 ↔
    ((aleph.{0} ω).IsStrongLimit → (2 : Cardinal.{0}) ^ aleph ω < aleph (aleph 1).ord) := by
  refine ⟨bound_of_thinning escape, ?_⟩
  intro bound sl
  obtain ⟨m,hm,_⟩ := converse bound sl
  let c := (2 : Cardinal.{0}) ^ aleph ω
  have hc : aleph ω ≤ c := (Cardinal.cantor _).le
  refine ⟨m, c, hm, hc, bound sl, (at_one_successor m c hm hc).mp ?_⟩
  intro s
  let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
  have small : #(∀ i : s, X i.val) ≤ c := by
    calc
      _ ≤ (aleph.{0} ω) ^ #s := by
        rw [Cardinal.mk_pi, ← Cardinal.prod_const']
        apply Cardinal.prod_le_prod
        intro i
        unfold X
        rw [Cardinal.mk_ord_toType]
        exact Order.succ_le_iff.mpr (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _))
      _ ≤ (aleph.{0} ω) ^ ℵ₀ := Cardinal.power_le_power_left (aleph_pos _).ne'
        ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_nat)
      _ ≤ c := by
        apply (Cardinal.power_le_power_right hc).trans
        unfold c
        rw [← Cardinal.power_mul, Cardinal.mul_aleph0_eq (aleph0_le_aleph _)]
  have dom : IsCofinal (Set.univ : Set (∀ i : s, X i.val)) := fun f => ⟨f, Set.mem_univ _, le_rfl⟩
  exact (lt_of_le_of_lt ((Order.cof_le dom).trans
    (Cardinal.mk_univ.le.trans small)) (lt_succ c)).ne

theorem main : H1 → H2 → OMA.R_wp_singular_cardinals_hypothesis_R2.H1 := by
  intro diag thin
  exact converse (bound_of_thinning diag thin)

end OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2
