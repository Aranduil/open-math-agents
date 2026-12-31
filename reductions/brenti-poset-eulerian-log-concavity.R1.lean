import OMAStatements.S_brenti_poset_eulerian_log_concavity

/-!
On Brenti's log-concavity question for naturally labeled posets
==============================================================

Mathematics and formalization by Astra (OpenAI Codex). Credit:
@JohnnyHBomb provided computing resources. Statement by @cenyejinxi.
The target is the naturally labeled case of Alexandersson and Jal,
arXiv 2410.00127, Conjecture 5.2.

This reduction uses only ordinary order ideals and compares counts
of possible insertions at opposite ends of a chain of such ideals.
Both remaining inequalities are open.

For each descent in an extension take the set of all letters up to
and including its top. These sets form a chain F of ideals. Each cut
has a private inversion, a pair x > y separated by this cut alone.
Conversely, sort by the number of cuts passed, breaking ties by label.
The private inversions force exactly the desired cuts. Thus this is
a bijection. Erasing any cuts leaves a valid family.

Unconditional consequences:
* The coefficient sequence is the face vector of this family. It
  starts at one, has no internal zeros, satisfies the binomial bound
  a(k) ≤ choose(a(1),k) and the Lovasz shadow inequalities.
* In particular 2 a(0) a(2) + a(1) ≤ a(1)^2.
* For all size-d families F write L(F), R(F) for the numbers of
  ways to insert a cut strictly before or after all old cuts. Each
  sum is a(d+1). The sum of their products bounds a(d+2) from above
  and is exact for d ≥ 2, since then the two insertions do not
  interfere. At d = 1 the upper bound counts two-step walks in a
  transitive directed graph. H1 concerns this graph only.
* The second factorial moment of L is at least 2 a(d+2).
  For each q > 0 the number of size-(d+1) families with L ≥ q
  is at most the sum of the positive parts of L minus q at size d,
  and also at most the sum of R over T = { F of size d with L ≥ q }.
  Summing the tail comparisons localizes any failure to a threshold
  at which both estimates fall short and the second moment is large.

H2 asks that for just those sizes and thresholds still needing a
bound, the mean of R on T be at most its mean at size d. This
concerns a single size of the family, with no permutations to count.
The stronger version without the moment restrictions was tested on
all naturally labeled orders through size seven. The tests are
external evidence only and play no role in the formal proof.
-/

namespace OMA.R_brenti_poset_eulerian_log_concavity_R1

open OMA.S_brenti_poset_eulerian_log_concavity
open Finset

namespace Brenti

variable {n : ℕ}

/-- Membership in the initial segment of a word is a rank comparison. -/
lemma prefix_iff {π : Equiv.Perm (Fin n)} {i x : Fin n} :
    x ∈ (Iic i).image π ↔ π.symm x ≤ i := by
  constructor
  · intro h
    obtain ⟨a,b,rfl⟩ := mem_image.mp h
    simpa using b
  · exact fun h => mem_image.mpr ⟨_,mem_Iic.mpr h,π.apply_symm_apply x⟩

lemma between {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : π j < π i) (hij : i < j) :
    ∃ p q : Fin n, q.val = p.val + 1 ∧ π q < π p ∧ i ≤ p ∧ p < j := by
  by_contra! hh
  have aux : ∀ k : Fin n, i ≤ k → k ≤ j → π i ≤ π k := by
    intro k hik hkj
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      by_cases eq : i = k
      · exact le_of_eq (congrArg π eq)
      have hk : 0 < k.val := by omega
      let p : Fin n := ⟨k.val - 1, by omega⟩
      have a : p.val = k.val - 1 := rfl
      have h1 : i ≤ p := by omega
      have h2 : p < j := by omega
      exact le_trans (ih p (by omega) h1 h2.le)
        (le_of_not_gt fun lt => h2.not_ge (hh p k (by omega) lt h1))
  exact h.not_ge (aux j hij.le le_rfl)

variable {C : Equiv.Perm (Fin n) → Finset (Finset (Fin n))}
  (hc : ∀ (π : Equiv.Perm (Fin n)) s, s ∈ C π ↔
    ∃ i j : Fin n, j.val = i.val + 1 ∧ π j < π i ∧ s = (Iic i).image π)

include hc

lemma size_eq (π : Equiv.Perm (Fin n)) :
    (C π).card = des π := by
  classical
  let D := univ.filter fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ π j < π i
  have he : C π = D.image (fun i => (Iic i).image π) := by
    ext s
    simp only [hc, D, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,j,h,d,rfl⟩
      exact ⟨i,⟨j,h,d⟩,rfl⟩
    · rintro ⟨i,⟨j,h,d⟩,rfl⟩
      exact ⟨i,j,h,d,rfl⟩
  have inj : Function.Injective (fun i => (Iic i).image π) := by
    intro i j h
    have e := congrArg Finset.card h
    simp only [card_image_of_injective _ π.injective, Fin.card_Iic] at e
    omega
  rw [he, card_image_of_injective _ inj, des, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma rank_order (π : Equiv.Perm (Fin n)) {x y : Fin n} (h : y < x) :
    π.symm x < π.symm y ↔ ∃ s ∈ C π, x ∈ s ∧ y ∉ s := by
  constructor
  · intro lt
    obtain ⟨i,j,e,d,a,b⟩ := between (π := π) (i := π.symm x) (j := π.symm y)
      (by simpa only [Equiv.apply_symm_apply] using h) lt
    exact ⟨_, (hc π _).2 ⟨i,j,e,d,rfl⟩, prefix_iff.mpr a,
      fun hy => b.not_ge (prefix_iff.mp hy)⟩
  · rintro ⟨s,hs,a,b⟩
    obtain ⟨i,j,e,d,rfl⟩ := (hc π _).1 hs
    exact lt_of_le_of_lt (prefix_iff.mp a) (lt_of_not_ge fun hy => b (prefix_iff.mpr hy))

lemma cuts_injective : Function.Injective C := by
  intro π τ h
  have aux : ∀ x y : Fin n, π.symm x < π.symm y ↔ τ.symm x < τ.symm y := by
    intro x y
    rcases lt_trichotomy x y with l|l|l
    · have a := rank_order hc π l
      rw [h, ← rank_order hc τ l] at a
      have b : π.symm x ≠ π.symm y := π.symm.injective.ne l.ne
      have c : τ.symm x ≠ τ.symm y := τ.symm.injective.ne l.ne
      omega
    · simp [l]
    · rw [rank_order hc π l, h, ← rank_order hc τ l]
  have a : StrictMono (τ.symm ∘ π) := by
    intro i j lt
    simpa only [Function.comp_apply] using
      (aux (π i) (π j)).mp (by simpa only [Equiv.symm_apply_apply] using lt)
  have b : StrictMono (π.symm ∘ τ) := by
    intro i j lt
    simpa only [Function.comp_apply] using
      (aux (τ i) (τ j)).mpr (by simpa only [Equiv.symm_apply_apply] using lt)
  apply Equiv.Perm.ext
  intro i
  have h1 : i ≤ τ.symm (π i) := a.id_le i
  have h2 : τ.symm (π i) ≤ i := by
    simpa using b.id_le (τ.symm (π i))
  exact (τ.symm_apply_eq).mp (le_antisymm h2 h1)


/-- A descent cut carries an inversion that cannot be witnessed by any other cut.
    The witness is the ordered pair adjacent at that cut. -/
lemma faces_of_word {r : Fin n → Fin n → Prop} {π : Equiv.Perm (Fin n)}
    (he : IsLinearExtension r π) :
    (∀ s ∈ C π, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ C π, ∀ t ∈ C π, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ C π, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ C π, x ∈ t → y ∉ t → t = s := by
  refine ⟨?_,?_,?_⟩
  · intro s hs x y hxy hy
    obtain ⟨i,j,_,_,rfl⟩ := (hc π _).1 hs
    exact prefix_iff.mpr ((he x y hxy).le.trans (prefix_iff.mp hy))
  · intro s hs t ht
    obtain ⟨i,j,_,_,rfl⟩ := (hc π _).1 hs
    obtain ⟨k,l,_,_,rfl⟩ := (hc π _).1 ht
    exact (le_total i k).imp (fun h => image_subset_image (Iic_subset_Iic.mpr h))
      (fun h => image_subset_image (Iic_subset_Iic.mpr h))
  · intro s hs
    obtain ⟨i,j,e,d,rfl⟩ := (hc π _).1 hs
    refine ⟨π i, π j, d, prefix_iff.mpr (by simp), ?_, ?_⟩
    · rw [prefix_iff, Equiv.symm_apply_apply]
      omega
    · intro t ht a b
      obtain ⟨k,l,_,_,rfl⟩ := (hc π _).1 ht
      rw [prefix_iff, Equiv.symm_apply_apply] at a b
      rw [show k = i by omega]

end Brenti

namespace Brenti

variable {n : ℕ}

/-- Sort by any injective key. -/
lemma sort_by {α : Type} [LinearOrder α] (f : Fin n → α) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ x y, π.symm x < π.symm y ↔ f x < f y := by
  classical
  let s := univ.image f
  have hs : s.card = n := by
    simp only [s, card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let g : Fin n → s := fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y a
      exact hf (congrArg Subtype.val a)
    · rintro ⟨z,hz⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact ⟨x,rfl⟩
  let e := s.orderIsoOfFin hs
  refine ⟨((Equiv.ofBijective g hg).trans e.symm.toEquiv).symm, ?_⟩
  intro x y
  change e.symm (g x) < e.symm (g y) ↔ _
  rw [e.symm.lt_iff_lt]
  rfl

/-- An inversion is necessary precisely if at least one prescribed cut forces it.
    The key is the number of cuts passed, followed by the natural label. -/
lemma sort_chain (F : Finset (Finset (Fin n)))
    (ht' : ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ s ∈ F, ∀ x ∈ s, ∀ y ∉ s, π.symm x < π.symm y) ∧
      ∀ x y, y < x → π.symm x < π.symm y → ∃ s ∈ F, x ∈ s ∧ y ∉ s := by
  let D (x : Fin n) := F.filter fun t => x ∉ t
  let f (x : Fin n) := toLex ((D x).card, x)
  have hf : Function.Injective f := fun _ _ h => congrArg (fun z => (ofLex z).2) h
  obtain ⟨π, hp⟩ := sort_by f hf
  refine ⟨π,?_,?_⟩
  · intro s hs x hx y hy
    rw [hp]
    unfold f
    rw [Prod.Lex.toLex_lt_toLex]
    left
    apply card_lt_card
    have h : D x ⊆ D y := by
      intro t htx
      obtain ⟨ht,a⟩ := mem_filter.mp htx
      refine mem_filter.mpr ⟨ht, fun hty => ?_⟩
      rcases ht' s hs t ht with i|i
      · exact a (i hx)
      · exact hy (i hty)
    exact (ssubset_iff_of_subset h).mpr ⟨s, mem_filter.mpr ⟨hs,hy⟩,fun e => (mem_filter.mp e).2 hx⟩
  · intro x y hxy h
    have l := (hp x y).mp h
    unfold f at l
    rw [Prod.Lex.toLex_lt_toLex] at l
    have lt : (D x).card < (D y).card := l.resolve_right fun b => hxy.not_gt b.2
    by_contra! e
    apply lt.not_ge
    apply card_le_card
    intro t a
    obtain ⟨ht,b⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨ht, fun c => b (e t ht c)⟩


variable {C : Equiv.Perm (Fin n) → Finset (Finset (Fin n))}
  (hc : ∀ (π : Equiv.Perm (Fin n)) s, s ∈ C π ↔
    ∃ i j : Fin n, j.val = i.val + 1 ∧ π j < π i ∧ s = (Iic i).image π)

include hc

/-- Every chain of ideals with one private inversion per member comes from
    a word. Since a private inversion stays private in every subfamily that
    retains its witness, the word families form a simplicial complex. -/
lemma realize {r : Fin n → Fin n → Prop} (hr : IsNaturallyLabeled r)
    {F : Finset (Finset (Fin n))} (hF :
    (∀ s ∈ F, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ F, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ F, x ∈ t → y ∉ t → t = s) :
    ∃ π, IsLinearExtension r π ∧ C π = F := by
  obtain ⟨π,hp,hq⟩ := sort_chain F hF.2.1
  refine ⟨π,?_,?_⟩
  · intro x y hxy
    have lt := hr x y hxy
    rcases lt_or_gt_of_ne (π.symm.injective.ne lt.ne) with a|a
    · exact a
    obtain ⟨s,hs,hy,hx⟩ := hq y x lt a
    exact (hx (hF.1 s hs x y hxy hy)).elim
  have sub : C π ⊆ F := by
    intro s hs
    obtain ⟨i,j,e,d,rfl⟩ := (hc π _).1 hs
    have l : i < j := by omega
    obtain ⟨t,ht,hi,hj⟩ := hq _ _ d (by simpa using l)
    suffices eq : (Iic i).image π = t from eq.symm ▸ ht
    ext x
    rw [prefix_iff]
    constructor
    · intro a
      by_contra b
      have g := hp t ht (π i) hi x b
      rw [Equiv.symm_apply_apply] at g
      exact g.not_ge a
    · intro a
      have g := hp t ht x a (π j) hj
      rw [Equiv.symm_apply_apply] at g
      omega
  apply Subset.antisymm sub
  intro s hs
  obtain ⟨x,y,hxy,hx,hy,uniq⟩ := hF.2.2 s hs
  obtain ⟨t,ht,tx,ty⟩ := (rank_order hc π hxy).mp (hp s hs x hx y hy)
  exact (uniq t (sub ht) tx ty) ▸ ht

lemma restrict_word {r : Fin n → Fin n → Prop} (hr : IsNaturallyLabeled r)
    {π : Equiv.Perm (Fin n)} (he : IsLinearExtension r π)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ C π) :
    ∃ τ, IsLinearExtension r τ ∧ C τ = F := by
  obtain ⟨i,h,d⟩ := faces_of_word hc he
  refine realize hc hr ⟨fun s hs => i s (hF hs), fun s hs t ht => h s (hF hs) t (hF ht),?_⟩
  intro s hs
  obtain ⟨x,y,a,b,c,u⟩ := d s (hF hs)
  exact ⟨x,y,a,b,c,fun t ht => u t (hF ht)⟩

end Brenti

namespace Brenti

variable {n : ℕ}

/-- Use all prefix ideals ending at a descent. -/
lemma exists_cuts : ∃ C : Equiv.Perm (Fin n) → Finset (Finset (Fin n)),
    ∀ π s, s ∈ C π ↔
      ∃ i j : Fin n, j.val = i.val + 1 ∧ π j < π i ∧ s = (Iic i).image π := by
  classical
  refine ⟨(fun π : Equiv.Perm (Fin n) =>
        (univ.filter fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ π j < π i).image
          (fun i => (Iic i).image π)),?_⟩
  intro π s
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,⟨j,h,d⟩,rfl⟩
    exact ⟨i,j,h,d,rfl⟩
  · rintro ⟨i,j,h,d,rfl⟩
    exact ⟨i,⟨j,h,d⟩,rfl⟩

/-- A description of the entire descent distribution using only subsets,
    the natural order and the given partial order. -/
lemma family (r : Fin n → Fin n → Prop) (hr : IsNaturallyLabeled r) :
    ∃ B : Finset (Finset (Finset (Fin n))),
      (∀ F, F ∈ B ↔
    (∀ s ∈ F, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ F, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ F, x ∈ t → y ∉ t → t = s) ∧
      ∀ k, a r k = (B.filter fun F => F.card = k).card := by
  classical
  obtain ⟨C, hc⟩ := exists_cuts (n := n)
  let B := (univ.filter (IsLinearExtension r)).image C
  refine ⟨B, ?_, ?_⟩
  · intro F
    simp only [B, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨π,h,rfl⟩
      exact faces_of_word hc h
    · exact realize hc hr
  · intro k
    have eq : B.filter (fun F => F.card = k) =
        (univ.filter fun π => IsLinearExtension r π ∧ des π = k).image C := by
      ext F
      simp only [B, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨π,h,rfl⟩,s⟩
        exact ⟨π,⟨h,(size_eq hc π).symm.trans s⟩,rfl⟩
      · rintro ⟨π,⟨h,s⟩,rfl⟩
        exact ⟨⟨π,h,rfl⟩,(size_eq hc π).trans s⟩
    rw [eq, card_image_of_injective _ (cuts_injective hc), a,
      Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {r : Fin n → Fin n → Prop} {B : Finset (Finset (Finset (Fin n)))}
  (hf : ∀ F, F ∈ B ↔
    (∀ s ∈ F, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ F, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ F, x ∈ t → y ∉ t → t = s)

include hf

lemma hereditary {F G : Finset (Finset (Fin n))} (h : F ∈ B) (s : G ⊆ F) :
    G ∈ B := by
  obtain ⟨i,c,d⟩ := (hf F).mp h
  apply (hf G).mpr
  refine ⟨fun x hx => i x (s hx),fun x hx y hy => c x (s hx) y (s hy),?_⟩
  intro x hx
  obtain ⟨a,b,l,e,f,u⟩ := d x (s hx)
  exact ⟨a,b,l,e,f,fun t ht => u t (s ht)⟩

lemma bottom : ∅ ∈ B :=
  (hf ∅).mpr (by simp)

lemma private_pair {F : Finset (Finset (Fin n))} (h : F ∈ B)
    {s t : Finset (Fin n)} (hs : s ∈ F) (ht : t ∈ F) (hst : s ⊂ t) :
    (∃ x ∈ s, ∃ y ∈ t \ s, y < x) ∧ (∃ x ∈ t \ s, ∃ y ∉ t, y < x) := by
  obtain ⟨_,_,d⟩ := (hf F).mp h
  obtain ⟨x,y,l,u,v,e⟩ := d s hs
  have yt : y ∈ t := by
    by_contra g
    exact hst.ne (e t ht (hst.1 u) g).symm
  obtain ⟨a,b,q,i,j,f⟩ := d t ht
  have na : a ∉ s := fun g => hst.ne (f s hs g (fun k => j (hst.1 k)))
  exact ⟨⟨_,u,_,mem_sdiff.mpr ⟨yt,v⟩,l⟩,⟨_,mem_sdiff.mpr ⟨i,na⟩,_,j,q⟩⟩

end Brenti

namespace Brenti

variable {n : ℕ}

/-- The constant term, no internal zeros and the global binomial envelope. -/
theorem envelope {r : Fin n → Fin n → Prop} (hr : IsNaturallyLabeled r) :
    a r 0 = 1 ∧
    (∀ j k, j ≤ k → 0 < a r k → 0 < a r j) ∧
    ∀ k, a r k ≤ (a r 1).choose k := by
  classical
  obtain ⟨B, hf, ha⟩ := family r hr
  refine ⟨?_,?_,?_⟩
  · rw [ha, card_eq_one]
    refine ⟨∅, ?_⟩
    ext F
    simp only [mem_filter, card_eq_zero, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ bottom hf,h⟩⟩
  · intro j k l p
    rw [ha, card_pos] at p
    rw [ha, card_pos]
    obtain ⟨F,h⟩ := p
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨G,s,t⟩ := exists_subset_card_eq (l.trans e.ge)
    exact ⟨G,mem_filter.mpr ⟨hereditary hf h s,t⟩⟩
  · intro k
    let V := B.biUnion id
    have b : V.card ≤ a r 1 := by
      rw [ha]
      apply card_le_card_of_injOn (fun s => {s})
      · intro s hs
        obtain ⟨F,hF,a⟩ := mem_biUnion.mp hs
        exact mem_filter.mpr ⟨hereditary hf hF (singleton_subset_iff.mpr a),card_singleton _⟩
      · exact singleton_injective.injOn
    apply le_trans _ (Nat.choose_le_choose k b)
    rw [← card_powersetCard, ha]
    apply card_le_card
    intro F h
    obtain ⟨h,e⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨fun _ a => mem_biUnion.mpr ⟨F,h,a⟩,e⟩

/-- At the first coefficient the factor two and the diagonal correction are free. -/
theorem first_strong {r : Fin n → Fin n → Prop} (hr : IsNaturallyLabeled r) :
    2 * a r 0 * a r 2 + a r 1 ≤ (a r 1)^2 := by
  obtain ⟨h,_,b⟩ := envelope hr
  have t := b 2
  rw [Nat.choose_two_right] at t
  rw [h, mul_one]
  by_cases e : a r 1 = 0
  · rw [e] at t ⊢
    norm_num at t ⊢
    exact t
  have d : a r 1 * (a r 1 - 1) + a r 1 = a r 1 ^ 2 := by
    rw [pow_two, ← mul_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- Kruskal-Katona, transported along the cut representation. -/
theorem shadows {r : Fin n → Fin n → Prop} (hr : IsNaturallyLabeled r)
    {m j k : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) (hm : m ≤ 2^n)
    (h : m.choose k ≤ a r k) :
    m.choose j ≤ a r j := by
  classical
  obtain ⟨B, hf, ha⟩ := family r hr
  let e := Fintype.equivFin (Finset (Fin n))
  let T := (B.filter fun F => F.card = k).image (Finset.map e.toEmbedding)
  have hb : m ≤ Fintype.card (Finset (Fin n)) := by
    simpa using hm
  have sz : Set.Sized k (T : Set (Finset (Fin (Fintype.card (Finset (Fin n)))))) := by
    intro F ht
    obtain ⟨G,hG,rfl⟩ := mem_image.mp ht
    rw [card_map]
    exact (mem_filter.mp hG).2
  have hT : m.choose k ≤ T.card := by
    unfold T
    rw [card_image_of_injective _ (map_injective _), ← ha]
    exact h
  have d := kruskal_katona_lovasz_form (Nat.sub_le k j) hkm hb sz hT
  rw [Nat.sub_sub_self hjk] at d
  refine d.trans ?_
  rw [ha]
  apply card_le_card_of_injOn (Finset.map e.symm.toEmbedding)
  · intro F ht
    obtain ⟨G,hG,hFG,c⟩ := mem_shadow_iterate_iff_exists_sdiff.mp ht
    have szG := sz hG
    have fi := card_sdiff_add_card_eq_card hFG
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hG
    have su : F.map e.symm.toEmbedding ⊆ J := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp (hFG hy)
      simpa using hz
    refine mem_filter.mpr ⟨hereditary hf (mem_filter.mp hJ).1 su,?_⟩
    rw [card_map]
    omega
  · exact (map_injective _).injOn

end Brenti

namespace Brenti

variable {n : ℕ}

variable {B : Finset (Finset (Finset (Fin n)))}
  {X : ℕ → Finset (Finset (Finset (Fin n)))}
  (hx : ∀ k F, F ∈ X k ↔ F ∈ B ∧ F.card = k)
  (hd : ∀ {F G}, F ∈ B → G ⊆ F → G ∈ B)
  (ht : ∀ F ∈ B, ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s)

include hx hd ht

omit ht in
/-- On every nonempty face the least and greatest ideals are unique.
    A weight on the larger rank can therefore be summed from either end. -/
lemma end_sum
    {α : Type} [LinearOrder α] (f : Finset (Fin n) → α)
    (inj : ∀ F ∈ B, ∀ x ∈ F, ∀ y ∈ F, f x = f y → x = y)
    (L : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, f s < f t)
    (k : ℕ) (w : Finset (Finset (Fin n)) → ℕ) :
    (∑ F ∈ X k, ∑ s ∈ L F, w (insert s F)) = ∑ G ∈ X (k+1), w G := by
  rw [sum_sigma']
  refine sum_bij (fun a _ => insert a.2 a.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨F,s⟩ h
    obtain ⟨b,l⟩ := mem_sigma.mp h
    obtain ⟨u,v⟩ := (hl F s).mp l
    exact (hx _ _).mpr ⟨u,by
      change (insert s F).card = _
      rw [card_insert_of_notMem (fun a => lt_irrefl _ (v s a)), ((hx k F).mp b).2]⟩
  · rintro ⟨F,s⟩ h ⟨G,t⟩ g e
    change insert s F = insert t G at e
    have a := ((hl F s).mp (mem_sigma.mp h).2).2
    have b := ((hl G t).mp (mem_sigma.mp g).2).2
    have q : s = t := by
      by_contra ne
      have m : s ∈ insert t G := e ▸ mem_insert_self _ _
      have n' : t ∈ insert s F := e.symm ▸ mem_insert_self _ _
      exact (b s ((mem_insert.mp m).resolve_left ne)).not_ge
        (a t ((mem_insert.mp n').resolve_left (Ne.symm ne))).le
    subst t
    have r : (insert s F).erase s = (insert s G).erase s := congrArg (fun A => A.erase s) e
    rw [erase_insert (fun u => lt_irrefl _ (a s u)),
      erase_insert (fun u => lt_irrefl _ (b s u))] at r
    subst G
    rfl
  · intro G g
    obtain ⟨h,e⟩ := (hx _ _).mp g
    obtain ⟨s,u,v⟩ := G.exists_min_image f (card_pos.mp (by omega))
    refine ⟨⟨G.erase s,s⟩,mem_sigma.mpr ⟨(hx _ _).mpr ⟨hd h (erase_subset s _),?_⟩,
      (hl _ _).mpr ⟨?_,?_⟩⟩,insert_erase u⟩
    · change (G.erase s).card = _
      rw [card_erase_of_mem u,e,Nat.add_sub_cancel]
    · change insert s (G.erase s) ∈ _
      rwa [insert_erase u]
    · intro t ht'
      obtain ⟨ne,m⟩ := mem_erase.mp ht'
      exact lt_of_le_of_ne (v t m) (fun d => ne (inj G h s u t m d).symm)

omit hx hd in
lemma rank_inj (F) (hF : F ∈ B) (s) (hs : s ∈ F) (t) (ha : t ∈ F)
    (h : s.card = t.card) : s = t := by
  rcases ht F hF s hs t ha with a | a
  · exact eq_of_subset_of_card_le a h.ge
  · exact (eq_of_subset_of_card_le a h.le).symm


variable {L R : Finset (Finset (Fin n)) → Finset (Finset (Fin n))}
  (hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
  (hr : ∀ F s, s ∈ R F ↔ insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)

include hl hr

/-- Extend at the left or at the right. Both totals count the next rank.
    Extending at both ends can lose choices when there is a single old cut. -/
theorem moments (k : ℕ) :
    (∑ F ∈ X k, (L F).card) = (X (k+1)).card ∧
    (∑ F ∈ X k, (R F).card) = (X (k+1)).card ∧
    (X (k+2)).card ≤ ∑ F ∈ X k, (L F).card * (R F).card := by
  have l (i : ℕ) : (∑ F ∈ X i, (L F).card) = (X (i+1)).card := by
    have h := end_sum hx hd card (rank_inj ht) L hl i (fun _ => 1)
    simpa using h
  have r (w : Finset (Finset (Fin n)) → ℕ) :
      (∑ F ∈ X k, ∑ s ∈ R F, w (insert s F)) = ∑ F ∈ X (k+1), w F :=
    end_sum hx hd (fun s => OrderDual.toDual s.card)
      (fun F h s a t b e => rank_inj ht F h s a t b e) R hr k w
  refine ⟨l k,by simpa using r (fun _ => 1),?_⟩
  rw [← l (k+1), ← r (fun F => (L F).card)]
  apply sum_le_sum
  intro F _
  calc
    (∑ s ∈ R F, (L (insert s F)).card) ≤ ∑ _s ∈ R F, (L F).card := by
      apply sum_le_sum
      intro s _
      apply card_le_card
      intro t h
      obtain ⟨a,b⟩ := (hl _ _).mp h
      apply (hl _ _).mpr
      refine ⟨hd a (insert_subset (mem_insert_self _ _) ?_),?_⟩
      · exact (subset_insert s F).trans (subset_insert t _)
      · exact fun x hx' => b x (mem_insert_of_mem hx')
    _ = _ := by simp [mul_comm]

end Brenti

namespace Brenti

variable {n : ℕ}


/-- A finite layer-cake formula. We only need a one-sided tail comparison,
    rather than negative dependence for pairs of arbitrary events. -/
lemma layers {α : Type} (S : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ a ∈ S, f a ≤ m) :
    (∑ a ∈ S, f a * g a) =
    ∑ j ∈ range m, ∑ a ∈ S.filter (fun a => j < f a), g a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter]
  have e : (range m).filter (fun i => i < f a) = range (f a) := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun l => ⟨l.trans_le (h a ha),l⟩⟩
  simp [e]

theorem tilt {α : Type} (S : Finset α) (f g : α → ℕ)
    (h : ∀ j : ℕ,
      let T := S.filter (fun a => j < f a)
      S.card * (∑ a ∈ T, g a) ≤ T.card * ∑ a ∈ S, g a) :
    S.card * (∑ a ∈ S, f a * g a) ≤ (∑ a ∈ S, f a) * ∑ a ∈ S, g a := by
  let m := ∑ a ∈ S, f a
  have bound : ∀ a ∈ S, f a ≤ m :=
    fun a ha => single_le_sum (f := f) (fun _ _ => Nat.zero_le _) ha
  have s := layers S f (fun _ => 1) m bound
  simp at s
  rw [layers S f g m bound,s,mul_sum,sum_mul]
  exact sum_le_sum (fun j _ => h j)

end Brenti

namespace Brenti

variable {n : ℕ}

variable {r : Fin n → Fin n → Prop} {B : Finset (Finset (Finset (Fin n)))}
  (hf : ∀ F, F ∈ B ↔
    (∀ s ∈ F, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ F, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ F, x ∈ t → y ∉ t → t = s)

include hf

/-- The two independent endpoint choices are compatible as soon as two
    old cuts remain. For any old cut there is another one shielding it
    from at least one of the new cuts. -/
lemma glue {F : Finset (Finset (Fin n))} {a b : Finset (Fin n)}
    (hF : 2 ≤ F.card) (ha : insert a F ∈ B) (hb : insert b F ∈ B)
    (la : ∀ t ∈ F, a.card < t.card) (lb : ∀ t ∈ F, t.card < b.card) :
    insert a (insert b F) ∈ B := by
  obtain ⟨ia,ca,wa⟩ := (hf _).mp ha
  obtain ⟨ib,cb,wb⟩ := (hf _).mp hb
  have left : ∀ s ∈ F, a ⊆ s := by
    intro s hs
    exact (ca _ (mem_insert_self _ _) s (mem_insert_of_mem hs)).resolve_right
      (fun h => (la s hs).not_ge (card_le_card h))
  have right : ∀ s ∈ F, s ⊆ b := by
    intro s hs
    exact (cb s (mem_insert_of_mem hs) _ (mem_insert_self _ _)).resolve_right
      (fun h => (lb s hs).not_ge (card_le_card h))
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < F.card by omega)
  have ab := (left s hs).trans (right s hs)
  have any : ∀ t ∈ insert b F, a ⊆ t := by
    intro t h
    rcases mem_insert.mp h with rfl|u
    · exact ab
    · exact left t u
  refine (hf _).mpr ⟨?_,?_,?_⟩
  · intro t h
    rcases mem_insert.mp h with rfl|u
    · exact ia _ (mem_insert_self _ _)
    · exact ib t u
  · intro t h u g
    rcases mem_insert.mp h with rfl|x <;> rcases mem_insert.mp g with rfl|y
    · exact Or.inl (Subset.refl _)
    · exact Or.inl (any _ y)
    · exact Or.inr (any _ x)
    · exact cb _ x _ y
  · have useL (t : Finset (Fin n)) (ht : t ∈ insert a F)
        (u : Finset (Fin n)) (hu : u ∈ F) (ne : u ≠ t) (sub : t ⊆ u) :
        ∃ x y, y < x ∧ x ∈ t ∧ y ∉ t ∧
          ∀ v ∈ insert a (insert b F), x ∈ v → y ∉ v → v = t := by
      obtain ⟨x,y,l,m,n',e⟩ := wa t ht
      refine ⟨x,y,l,m,n',?_⟩
      intro v hv p q
      rw [insert_comm] at hv
      rcases mem_insert.mp hv with rfl|h
      · exact (ne (e u (mem_insert_of_mem hu) (sub m) (fun z => q (right u hu z)))).elim
      · exact e v h p q
    have useR (t : Finset (Fin n)) (ht : t ∈ insert b F)
        (u : Finset (Fin n)) (hu : u ∈ F) (ne : u ≠ t) (sub : u ⊆ t) :
        ∃ x y, y < x ∧ x ∈ t ∧ y ∉ t ∧
          ∀ v ∈ insert a (insert b F), x ∈ v → y ∉ v → v = t := by
      obtain ⟨x,y,l,m,n',e⟩ := wb t ht
      refine ⟨x,y,l,m,n',?_⟩
      intro v hv p q
      rcases mem_insert.mp hv with rfl|h
      · exact (ne (e u (mem_insert_of_mem hu) (left u hu p) (fun z => n' (sub z)))).elim
      · exact e v h p q
    intro t ht
    rcases mem_insert.mp ht with rfl|g
    · exact useL _ (mem_insert_self _ _) s hs
        (fun h => (la s hs).ne (congrArg card h.symm)) (left s hs)
    rcases mem_insert.mp g with rfl|f
    · exact useR _ (mem_insert_self _ _) s hs
        (fun h => (lb s hs).ne (congrArg card h)) (right s hs)
    obtain ⟨u,hu,ne⟩ : ∃ u ∈ F, u ≠ t := by
      by_contra! h
      have : F.card ≤ 1 := card_le_one.mpr fun x hx y hy => (h x hx).trans (h y hy).symm
      omega
    rcases ca t (mem_insert_of_mem f) u (mem_insert_of_mem hu) with g|g
    · exact useL t (mem_insert_of_mem f) u hu ne g
    · exact useR t (mem_insert_of_mem f) u hu ne g


variable {L R : Finset (Finset (Fin n)) → Finset (Finset (Fin n))}
  (hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
  (hr : ∀ F s, s ∈ R F ↔ insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)

include hl hr

lemma left_unchanged {F : Finset (Finset (Fin n))} (hF : 2 ≤ F.card)
    {s : Finset (Fin n)} (hs : s ∈ R F) :
    L (insert s F) = L F := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨a,b⟩ := (hl _ _).mp ht
    exact (hl _ _).mpr ⟨hereditary hf a (insert_subset (mem_insert_self _ _)
      ((subset_insert s F).trans (subset_insert t _))),
      fun x hx => b x (mem_insert_of_mem hx)⟩
  · intro t ht
    obtain ⟨a,b⟩ := (hl _ _).mp ht
    obtain ⟨c,d⟩ := (hr _ _).mp hs
    refine (hl _ _).mpr ⟨glue hf hF a c b d,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      exact (b x hx).trans (d x hx)
    · exact b u h

/-- Hence the mixed-moment bound is exact from size two onwards. -/
theorem mixed_exact {X : ℕ → Finset (Finset (Finset (Fin n)))}
    (hx : ∀ k F, F ∈ X k ↔ F ∈ B ∧ F.card = k)
    (k : ℕ) (h : 2 ≤ k) :
    (X (k+2)).card = ∑ F ∈ X k, (L F).card * (R F).card := by
  have ht : ∀ F ∈ B, ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s :=
    fun F u => ((hf F).mp u).2.1
  have r : (∑ F ∈ X k, ∑ s ∈ R F, (L (insert s F)).card) =
      ∑ F ∈ X (k+1), (L F).card :=
    end_sum hx (hereditary hf) (fun s => OrderDual.toDual s.card)
      (fun F u s a t b e => rank_inj ht F u s a t b e) R hr k (fun F => (L F).card)
  rw [← (moments hx (hereditary hf) ht hl hr (k+1)).1, ← r]
  apply sum_congr rfl
  intro F u
  have ck := ((hx _ _).mp u).2
  rw [mul_comm]
  apply sum_const_nat
  intro s a
  rw [left_unchanged hf hl hr (h.trans ck.ge) a]

end Brenti

namespace Brenti

variable {n : ℕ}

variable {B : Finset (Finset (Finset (Fin n)))}
  {X : ℕ → Finset (Finset (Finset (Fin n)))}
  (hx : ∀ k F, F ∈ X k ↔ F ∈ B ∧ F.card = k)
  (hd : ∀ {F G}, F ∈ B → G ⊆ F → G ∈ B)
  (ht : ∀ F ∈ B, ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s)

include hd

variable {L R : Finset (Finset (Fin n)) → Finset (Finset (Fin n))}
  (hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
  (hr : ∀ F s, s ∈ R F ↔ insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)

include hl

/-- On adding a new left endpoint, every still earlier choice was
    available originally, and has strictly smaller cardinality. -/
lemma thinning (F : Finset (Finset (Fin n))) (s : Finset (Fin n)) :
    L (insert s F) ⊆ (L F).filter (fun t => t.card < s.card) := by
  intro t h
  obtain ⟨a,b⟩ := (hl _ _).mp h
  exact mem_filter.mpr ⟨(hl _ _).mpr ⟨hd a (insert_subset (mem_insert_self _ _)
    ((subset_insert s F).trans (subset_insert t _))),
    fun x hx' => b x (mem_insert_of_mem hx')⟩,b s (mem_insert_self _ _)⟩

/-- At a threshold q the first q choices can never qualify. Ties in
    the sizes of cuts can only improve this bound. -/
lemma trimmed (F : Finset (Finset (Fin n))) (q : ℕ) :
    ((L F).filter (fun s => q ≤ (L (insert s F)).card)).card ≤ (L F).card - q := by
  let T := (L F).filter fun s => q ≤ (L (insert s F)).card
  change T.card ≤ _
  by_cases e : T.Nonempty
  · obtain ⟨s,hs,m⟩ := T.exists_min_image card e
    have b : L (insert s F) ⊆ L F \ T := by
      intro t h
      obtain ⟨u,l⟩ := mem_filter.mp (thinning hd hl _ _ h)
      exact mem_sdiff.mpr ⟨u,fun a => l.not_ge (m t a)⟩
    have eq := card_sdiff_add_card_eq_card (show T ⊆ L F from filter_subset _ _)
    have a := (mem_filter.mp hs).2.trans (card_le_card b)
    omega
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    exact Nat.zero_le _

include hx ht

lemma trim_count (k q : ℕ) :
    ((X (k+1)).filter (fun F => q ≤ (L F).card)).card ≤
      ∑ F ∈ X k, ((L F).card - q) := by
  have t := end_sum hx hd card (rank_inj ht) L hl k
    (fun F => if q ≤ (L F).card then 1 else 0)
  simp only [sum_boole, Nat.cast_id] at t
  rw [← t]
  exact sum_le_sum (fun F _ => trimmed hd hl F q)

include hr

lemma tail_count (k q : ℕ) :
    ((X (k+1)).filter (fun F => q ≤ (L F).card)).card ≤
      ∑ F ∈ (X k).filter (fun F => q ≤ (L F).card), (R F).card := by
  have t := end_sum hx hd (fun s => OrderDual.toDual s.card)
    (fun F h s a u b e => rank_inj ht F h s a u b e) R hr k
    (fun F => if q ≤ (L F).card then 1 else 0)
  simp only [sum_boole,Nat.cast_id] at t
  rw [← t,sum_filter]
  apply sum_le_sum
  intro F _
  split_ifs with h
  · exact card_le_card (filter_subset _ _)
  · apply Nat.le_zero.mpr
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro s w
    have a := ((mem_filter.mp w).2)
    have b : L (insert s F) ⊆ L F :=
      (thinning hd hl F s).trans (filter_subset _ _)
    exact h (a.trans (card_le_card b))

end Brenti

namespace Brenti

variable {n : ℕ}

variable {B : Finset (Finset (Finset (Fin n)))}
  {X : ℕ → Finset (Finset (Finset (Fin n)))}
  (hx : ∀ k F, F ∈ X k ↔ F ∈ B ∧ F.card = k)
  (hd : ∀ {F G}, F ∈ B → G ⊆ F → G ∈ B)
  (ht : ∀ F ∈ B, ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s)

include hx hd ht

variable {L R : Finset (Finset (Fin n)) → Finset (Finset (Fin n))}
  (hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
  (hr : ∀ F s, s ∈ R F ↔ insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)

include hl hr

/-- The second factorial moment of the left degree gives an independent
    sufficient test. The two successive new cuts are counted in one order. -/
theorem second_moment (k : ℕ) :
    2 * (X (k+2)).card + (X (k+1)).card ≤
      ∑ F ∈ X k, (L F).card ^ 2 := by
  have h := end_sum hx hd card (rank_inj ht) L hl k (fun F => (L F).card)
  rw [(moments hx hd ht hl hr (k+1)).1] at h
  rw [← h,← (moments hx hd ht hl hr k).1,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro F a
  let P := (L F).sigma (fun s => L (insert s F))
  let A := L F ×ˢ L F
  let T := A.filter fun z => z.1.card < z.2.card
  let U := A.filter fun z => z.2.card < z.1.card
  let D := A.filter fun z => z.1 = z.2
  have p : P.card ≤ T.card := by
    apply card_le_card_of_injOn (fun z => (z.2,z.1))
    · rintro ⟨s,t⟩ hs
      obtain ⟨x,y⟩ := mem_sigma.mp hs
      obtain ⟨u,v⟩ := mem_filter.mp (thinning hd hl F s y)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨u,x⟩,v⟩
    · rintro ⟨i,j⟩ _ ⟨x,y⟩ _ h
      change (j,i) = (y,x) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl
  have t : T.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.swap
    · intro z hz
      obtain ⟨x,y⟩ := mem_filter.mp hz
      obtain ⟨b,c⟩ := mem_product.mp x
      exact mem_filter.mpr ⟨mem_product.mpr ⟨c,b⟩,y⟩
    · exact Prod.swap_injective.injOn
  have d : (L F).card ≤ D.card := by
    apply card_le_card_of_injOn (fun s => (s,s))
    · exact fun _ hs => mem_filter.mpr ⟨mem_product.mpr ⟨hs,hs⟩,rfl⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  have a1 : Disjoint T U := by
    rw [disjoint_left]
    exact fun _ hu hv => (mem_filter.mp hu).2.not_gt (mem_filter.mp hv).2
  have a2 : Disjoint (T ∪ U) D := by
    rw [disjoint_left]
    intro z hz en
    have e := congrArg card (mem_filter.mp en).2
    rcases mem_union.mp hz with hu|hv
    · exact (mem_filter.mp hu).2.ne e
    · exact (mem_filter.mp hv).2.ne e.symm
  have sub : (T ∪ U) ∪ D ⊆ A := union_subset
    (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have b := card_le_card sub
  rw [card_union_of_disjoint a2,card_union_of_disjoint a1] at b
  have hA : A.card = (L F).card ^ 2 := by rw [pow_two,← card_product]
  have hP : P.card = ∑ s ∈ L F, (L (insert s F)).card := card_sigma _ _
  omega


/-- Localize a possible failure to one upper tail of the left degrees.
    It must miss both the residual-life and conditional-mean estimates. -/
theorem obstruction (k : ℕ)
    (bad : (X (k+1)).card ^ 2 < (X k).card * (X (k+2)).card) :
    let m := (X k).card
    let b := ∑ F ∈ X k, (L F).card
    2 * b ^ 2 + m * b < m * (∑ F ∈ X k, (L F).card ^ 2) ∧
    ∃ q : ℕ, 0 < q ∧
      let T := (X k).filter (fun F => q ≤ (L F).card)
      T.card * b < m * (∑ F ∈ X k, ((L F).card - q)) ∧
      T.card * b < m * (∑ F ∈ T, (R F).card) := by
  have e := (moments hx hd ht hl hr k).1
  dsimp only
  rw [e]
  constructor
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (X k).card (second_moment hx hd ht hl hr k))
    rw [mul_add, ← mul_assoc, mul_comm (X k).card 2, mul_assoc]
    omega
  · let W := Fintype.card (Finset (Fin n))
    have layers' (i : ℕ) :
        (X (i+1)).card =
        ∑ j ∈ range W, ((X i).filter fun F => j+1 ≤ (L F).card).card := by
      have c := layers (X i) (fun F => (L F).card) (fun _ => 1) W
        (fun F _ => card_le_univ _)
      rw [← (moments hx hd ht hl hr i).1]
      simpa [Nat.succ_le_iff] using c
    by_contra! h
    apply bad.not_ge
    rw [layers' (k+1),pow_two]
    calc
      _ ≤ ∑ j ∈ range W,
            ((X k).filter (fun F => j+1 ≤ (L F).card)).card * (X (k+1)).card := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rcases lt_or_ge (((X k).filter (fun F => j+1 ≤ (L F).card)).card * (X (k+1)).card)
          ((X k).card * ∑ F ∈ X k, ((L F).card - (j+1))) with g|g
        · exact (Nat.mul_le_mul_left _ (tail_count hx hd ht hl hr k (j+1))).trans
            (h (j+1) (by omega) g)
        · exact (Nat.mul_le_mul_left _ (trim_count hx hd ht hl k (j+1))).trans g
      _ = _ := by rw [← sum_mul, ← layers' k]

end Brenti

namespace Brenti

variable {n : ℕ}

variable {r : Fin n → Fin n → Prop} {B : Finset (Finset (Finset (Fin n)))}
  (hf : ∀ F, F ∈ B ↔
    (∀ s ∈ F, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ F, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ F, x ∈ t → y ∉ t → t = s)

include hf

variable {V : Finset (Finset (Fin n))} {E : Finset (Fin n) → Finset (Fin n) → Prop}
  (hv : ∀ s, s ∈ V ↔ (∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
      ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s)
  (he : ∀ s t, E s t ↔ s ⊂ t ∧ (∃ x ∈ s, ∃ y ∈ t \ s, y < x) ∧ (∃ x ∈ t \ s, ∃ y ∉ t, y < x))

include hv

lemma vertex (s : Finset (Fin n)) : {s} ∈ B ↔ s ∈ V := by
  rw [hf, hv]
  simp

include he

lemma edge_iff (s t : Finset (Fin n)) :
    insert s {t} ∈ B ∧ s.card < t.card ↔ s ∈ V ∧ t ∈ V ∧ E s t := by
  have a : s ∈ insert s {t} := mem_insert_self _ _
  have b : t ∈ insert s {t} := mem_insert_of_mem (mem_singleton_self _)
  constructor
  · rintro ⟨p,d⟩
    have sub := (((hf _).mp p).2.1 s a t b).resolve_right
      (fun h => d.not_ge (card_le_card h))
    have u : s ⊂ t := ssubset_def.mpr ⟨sub,fun h => d.not_ge (card_le_card h)⟩
    exact ⟨(vertex hf hv s).mp (hereditary hf p (singleton_subset_iff.mpr a)),
      (vertex hf hv t).mp (hereditary hf p (singleton_subset_iff.mpr b)),
      (he _ _).mpr ⟨u,private_pair hf p a b u⟩⟩
  · rintro ⟨u,v,h⟩
    obtain ⟨c,⟨x,hx,y,hy,l⟩,⟨w,hw,z,hz,m⟩⟩ := (he _ _).mp h
    refine ⟨(hf _).mpr ⟨?_,?_,?_⟩,card_lt_card c⟩
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ((hv _).mp u).1
      · exact ((hv _).mp v).1
    · intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact Or.inl (Subset.refl _)
      · exact Or.inl c.1
      · exact Or.inr c.1
      · exact Or.inl (Subset.refl _)
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · refine ⟨x,y,l,hx,(mem_sdiff.mp hy).2,?_⟩
        intro j hj _ q
        simp only [mem_insert,mem_singleton] at hj
        exact hj.resolve_right (fun e => q (e.symm ▸ (mem_sdiff.mp hy).1))
      · refine ⟨w,z,m,(mem_sdiff.mp hw).1,hz,?_⟩
        intro j hj q _
        simp only [mem_insert,mem_singleton] at hj
        exact hj.resolve_left (fun e => (mem_sdiff.mp hw).2 (e ▸ q))

omit hf hv in
/-- In particular the directed cut graph is transitive. -/
lemma transitive_edges {s t u} (a : E s t) (b : E t u) : E s u := by
  obtain ⟨i,⟨x,hx,y,hy,l⟩,_⟩ := (he _ _).mp a
  obtain ⟨j,_,⟨w,hw,z,hz,m⟩⟩ := (he _ _).mp b
  exact (he _ _).mpr ⟨i.trans j,
    ⟨x,hx,y,mem_sdiff.mpr ⟨j.1 (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩,l⟩,
    ⟨w,mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2 (i.1 h)⟩,z,hz,m⟩⟩


variable {L R : Finset (Finset (Fin n)) → Finset (Finset (Fin n))}
  (hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
  (hr : ∀ F s, s ∈ R F ↔ insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)

include hl hr

/-- At one cut the choices are the two degrees of a directed graph.
    No higher ranks are needed to construct this graph. -/
lemma graph_degrees [DecidableRel E] (s) (hs : s ∈ V) :
    L {s} = V.filter (fun u => E u s) ∧ R {s} = V.filter (fun u => E s u) := by
  constructor
  · ext t
    rw [hl,mem_filter,show (∀ a ∈ ({s} : Finset _), t.card < a.card) ↔ t.card < s.card
      from by simp,edge_iff hf hv he]
    simp [hs]
  · ext t
    rw [hr,mem_filter,show (∀ a ∈ ({s} : Finset _), a.card < t.card) ↔ s.card < t.card
      from by simp, pair_comm t s,edge_iff hf hv he]
    simp [hs]

omit hr hl he in
lemma singletons {X : ℕ → Finset (Finset (Finset (Fin n)))}
    (hx : ∀ k F, F ∈ X k ↔ F ∈ B ∧ F.card = k) :
    X 1 = V.image singleton := by
  ext F
  rw [hx,card_eq_one,mem_image]
  constructor
  · rintro ⟨h,s,rfl⟩
    exact ⟨s,(vertex hf hv s).mp h,rfl⟩
  · rintro ⟨s,h,rfl⟩
    exact ⟨(vertex hf hv s).mpr h,s,rfl⟩


lemma graph_bound [DecidableRel E] {X : ℕ → Finset (Finset (Finset (Fin n)))}
    (hx : ∀ k F, F ∈ X k ↔ F ∈ B ∧ F.card = k)
    (g : V.card * (∑ s ∈ V, (V.filter (fun t => E t s)).card * (V.filter (fun t => E s t)).card)
        ≤ (∑ s ∈ V, (V.filter (fun t => E s t)).card) ^ 2) :
    (X 1).card * (X 3).card ≤ (X 2).card ^ 2 := by
  have ht : ∀ F ∈ B, ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s :=
    fun F h => ((hf F).mp h).2.1
  obtain ⟨_,h,e⟩ := moments hx (hereditary hf) ht hl hr 1
  apply (Nat.mul_le_mul_left _ e).trans
  change _ ≤ (X (1+1)).card ^ 2
  rw [← h,singletons hf hv hx, card_image_of_injective _ singleton_injective,
      sum_image singleton_injective.injOn, sum_image singleton_injective.injOn]
  refine le_trans ?_ (g.trans ?_)
  · apply Nat.mul_le_mul_left
    exact le_of_eq (sum_congr rfl (fun s hs => by
      obtain ⟨a,b⟩ := graph_degrees hf hv he hl hr s hs
      rw [a,b]))
  · apply le_of_eq
    congr 1
    exact sum_congr rfl (fun s hs => by rw [← (graph_degrees hf hv he hl hr s hs).2])

end Brenti

open scoped Classical

/-- A question on one graph of order ideals. The vertices are the noninitial
    ideals. Each edge is a strict inclusion with inversions across both
    boundaries of the intervening block. Bound the number of directed
    two-step walks, even allowing incompatible middle cuts. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
  ∀ r : Fin n → Fin n → Prop, IsPartialOrder (Fin n) r → IsNaturallyLabeled r →
    let V := univ.filter (fun s : Finset (Fin n) =>
      (∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
      ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s)
    let E := fun s t : Finset (Fin n) =>
      s ⊂ t ∧ (∃ x ∈ s, ∃ y ∈ t \ s, y < x) ∧ (∃ x ∈ t \ s, ∃ y ∉ t, y < x)
    V.card * (∑ s ∈ V, (V.filter (fun t => E t s)).card * (V.filter (fun t => E s t)).card)
        ≤ (∑ s ∈ V, (V.filter (fun t => E s t)).card) ^ 2

/-- A tail comparison within a single size of cut families.
    Only the range where the two unconditional moment and trimming
    estimates fall short needs to be considered. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ r : Fin n → Fin n → Prop, IsPartialOrder (Fin n) r → IsNaturallyLabeled r →
  ∀ B : Finset (Finset (Finset (Fin n))), (∀ F, F ∈ B ↔
    (∀ s ∈ F, ∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s) ∧
    ∀ s ∈ F, ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s ∧
       ∀ t ∈ F, x ∈ t → y ∉ t → t = s) →
  ∀ d : ℕ, 2 ≤ d → d + 3 ≤ n →
    let X := B.filter fun F => F.card = d
    let L := fun F : Finset (Finset (Fin n)) =>
      univ.filter (fun s : Finset (Fin n) => insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
    let R := fun F : Finset (Finset (Fin n)) =>
      univ.filter (fun s : Finset (Fin n) => insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)
    let b := ∑ F ∈ X, (L F).card
    2 * b ^ 2 + X.card * b < X.card * (∑ F ∈ X, (L F).card ^ 2) →
    ∀ q : ℕ, 0 < q →
      let T := X.filter (fun F => q ≤ (L F).card)
      T.card * b < X.card * (∑ F ∈ X, ((L F).card - q)) →
      X.card * (∑ F ∈ T, (R F).card) ≤ T.card * b

theorem main : H1 → H2 → type_of% @OMA.S_brenti_poset_eulerian_log_concavity.main := by
  intro h₁ h₂ n _ r hp hnat k hk hn
  by_cases e : k = 1
  · subst k
    have h := Brenti.first_strong hnat
    change a r 0 * a r 2 ≤ a r 1 ^ 2
    rw [mul_assoc] at h
    omega
  obtain ⟨B,hf,ha⟩ := Brenti.family r hnat
  let X (i : ℕ) := B.filter fun F => F.card = i
  have hx : ∀ i F, F ∈ X i ↔ F ∈ B ∧ F.card = i := fun _ _ => mem_filter
  let L := fun F : Finset (Finset (Fin n)) =>
      univ.filter (fun s : Finset (Fin n) => insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card)
  let R := fun F : Finset (Finset (Fin n)) =>
      univ.filter (fun s : Finset (Fin n) => insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card)
  have hl : ∀ F s, s ∈ L F ↔ insert s F ∈ B ∧ ∀ t ∈ F, s.card < t.card := by
    simp [L]
  have hr : ∀ F s, s ∈ R F ↔ insert s F ∈ B ∧ ∀ t ∈ F, t.card < s.card := by
    simp [R]
  rw [ha,ha,ha]
  by_cases h : k = 2
  · subst k
    let V := univ.filter (fun s : Finset (Fin n) =>
      (∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
      ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s)
    let E := fun s t : Finset (Fin n) =>
      s ⊂ t ∧ (∃ x ∈ s, ∃ y ∈ t \ s, y < x) ∧ (∃ x ∈ t \ s, ∃ y ∉ t, y < x)
    have hv : ∀ s, s ∈ V ↔ (∀ x y, StrictRel r x y → y ∈ s → x ∈ s) ∧
      ∃ x y : Fin n, y < x ∧ x ∈ s ∧ y ∉ s := by simp [V]
    have he : ∀ s t, E s t ↔ s ⊂ t ∧ (∃ x ∈ s, ∃ y ∈ t \ s, y < x) ∧ (∃ x ∈ t \ s, ∃ y ∉ t, y < x) :=
      fun _ _ => Iff.rfl
    exact Brenti.graph_bound hf hv he hl hr hx (h₁ n (by omega) r hp hnat)
  · by_contra! bad
    let d := k - 1
    have hd : k = d+1 := by omega
    have hb : (X (d+1)).card ^ 2 < (X d).card * (X (d+2)).card := by
      rw [← hd, show d+2 = k+1 by omega]
      exact bad
    have ht : ∀ F ∈ B, ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s := fun F f => ((hf F).mp f).2.1
    obtain ⟨s,q,hq,a,b⟩ := Brenti.obstruction hx (Brenti.hereditary hf) ht hl hr d hb
    exact b.not_ge (h₂ n r hp hnat B hf d (by omega) (by omega) s q hq a)

end OMA.R_brenti_poset_eulerian_log_concavity_R1
