import OMAReductions.R_oeis_a374575_R1

-- Reduction of oeis-a374575.R1.H2
-- Credit: @PythonProgrammer77
/-!
Count the primes that have occurred as terms, and compare this with the
number of distinct prime factors of the last pair. To bound the latter
we only need to check two kinds of events. Neither check tests which
prime will be chosen next.

The first-occurrence argument builds on @gabrielmontufar's desk note
1035861. The use of prime factors of radicals follows R1.H2.R1.
-/

namespace OMA.R_oeis_a374575_R1_H2_R2

open OMA.S_oeis_a374575 (a terms next rad)
open OMA.R_oeis_a374575_R1
open Finset

private theorem ends (i : ℕ) :
    (terms i).getD ((terms i).length - 2) 0 = a (i+1) ∧
    (terms i).getD ((terms i).length - 1) 0 = a (i+2) := by
  rw [terms_length']
  exact ⟨a_read' i (i+1) (by omega) (by omega), a_read' i (i+2) (by omega) (by omega)⟩

private theorem inPrefix (i j : ℕ) (hj : 1 ≤ j) (hi : j ≤ i+2) :
    a j ∈ terms i := by
  rw [← a_read' _ _ hj hi, List.getD_eq_getElem _ _ (by rw [terms_length']; omega)]
  exact List.getElem_mem _

private theorem prefix_step (i : ℕ) :
    (terms (i+1)).toFinset = insert (a (i+3)) (terms i).toFinset := by
  rw [terms, List.toFinset_append, a_next']
  ext
  simp [or_comm]

private theorem seen (i : ℕ) :
    (terms (i+1)).toFinset.biUnion Nat.primeFactors =
      (a (i+3)).primeFactors ∪ (terms i).toFinset.biUnion Nat.primeFactors := by
  rw [prefix_step, biUnion_insert]

private theorem pair_seen (i : ℕ) :
    (a (i+1)*a (i+2)).primeFactors ⊆ (terms i).toFinset.biUnion Nat.primeFactors := by
  rw [Nat.primeFactors_mul (a_pos (by omega)).ne' (a_pos (by omega)).ne']
  intro r hr
  apply mem_biUnion.mpr
  rcases mem_union.mp hr with h|h
  · exact ⟨_,List.mem_toFinset.mpr (inPrefix i (i+1) (by omega) (by omega)),h⟩
  · exact ⟨_,List.mem_toFinset.mpr (inPrefix i (i+2) (by omega) (by omega)),h⟩

private theorem factors {x y m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : rad (x*y) = primorial m) :
    x.primeFactors ∪ y.primeFactors = Nat.primesLE m := by
  have he : (rad (x*y)).primeFactors = (x*y).primeFactors :=
    Nat.primeFactors_prod_primeFactors _
  rw [h, primeFactors_primorial, Nat.primeFactors_mul hx.ne' hy.ne'] at he
  exact he.symm

private theorem triple (i : ℕ) : ∃ m,
    (a (i+1)*a (i+2)).primeFactors ∪ (a (i+3)).primeFactors = Nat.primesLE m := by
  obtain ⟨m,hm⟩ := (next_legal i).2.2.2
  rw [(ends i).1, (ends i).2, ← a_next'] at hm
  exact ⟨m, factors (Nat.mul_pos (a_pos (by omega)) (a_pos (by omega))) (a_pos (by omega)) hm⟩

/-- At the first appearance of r as a divisor, if it comes in a
composite, at most one smaller prime is still absent as a term. -/
def H1 : Prop :=
  ∀ i r : ℕ, r ∈ (a (i+3)).primeFactors →
    r ∉ (terms i).toFinset.biUnion Nat.primeFactors →
    ¬ (a (i+3)).Prime →
    ((Nat.primesLE (r-1)) \ (terms i).toFinset).card ≤ 1

/-- If the new pair sets a strict record for the number of distinct
prime factors, while losing at most one factor of the old pair,
then all factors of the new pair have occurred as terms. -/
def H2 : Prop :=
  ∀ i : ℕ,
    let S := (a (i+2)*a (i+3)).primeFactors
    (∀ j ≤ i, (a (j+1)*a (j+2)).primeFactors.card < S.card) →
    ((a (i+1)).primeFactors \ S).card ≤ 1 →
    S ⊆ (terms (i+1)).toFinset

theorem initial_segment (i : ℕ) :
    ∃ m, (terms i).toFinset.biUnion Nat.primeFactors = Nat.primesLE m := by
  induction i with
  | zero =>
    refine ⟨2, ?_⟩
    change [1,2].toFinset.biUnion Nat.primeFactors = Nat.primesLE 2
    simp [Nat.prime_two.primeFactors, Nat.primesLE]
    decide
  | succ i ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨m,hm⟩ := triple i
    have hp := pair_seen i
    rw [hb] at hp
    rw [seen, hb]
    refine ⟨max b m, ?_⟩
    have hu : Nat.primesLE (max b m) = Nat.primesLE b ∪ Nat.primesLE m := by
      rcases le_total b m with h|h
      · rw [max_eq_right h, union_eq_right.mpr (Nat.primesLE_mono h)]
      · rw [max_eq_left h, union_eq_left.mpr (Nat.primesLE_mono h)]
    rw [hu, ← hm, ← union_assoc, union_eq_left.mpr hp, union_comm]

/-- Exact first multiple of any prime r>2, given that it occurs here.
The term is the squarefree product of the missing primes through r.
In particular it introduces only r. -/
theorem first_multiple {i r : ℕ}
    (hr : r ∈ (a (i+3)).primeFactors)
    (hf : r ∉ (terms i).toFinset.biUnion Nat.primeFactors) :
    let S := Nat.primesLE r \ (a (i+1)*a (i+2)).primeFactors
    a (i+3) = ∏ x ∈ S, x ∧
    (terms (i+1)).toFinset.biUnion Nat.primeFactors = Nat.primesLE r := by
  let L := (terms i).toFinset.biUnion Nat.primeFactors
  let P := (a (i+1)*a (i+2)).primeFactors
  let S := Nat.primesLE r \ P
  let d := ∏ x ∈ S, x
  have hp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hprev : L ⊆ Nat.primesLE r := by
    obtain ⟨n,hn⟩ := initial_segment i
    have hlt : n < r := by
      by_contra! h
      exact hf (hn.symm ▸ Nat.mem_primesLE.mpr ⟨h,hp⟩)
    unfold L
    rw [hn]
    exact Nat.primesLE_mono hlt.le
  have hPL : P ⊆ L := pair_seen i
  have hP := hPL.trans hprev
  have hrS : r ∈ S := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩,fun h => hf (hPL h)⟩
  have hd : d.primeFactors = S := by
    apply Nat.primeFactors_prod
    exact fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  have hrd : r ∈ d.primeFactors := hd.symm ▸ hrS
  have hd0 : 0 < d := hp.pos.trans_le (Nat.le_of_mem_primeFactors hrd)
  have hdf : d ∉ terms i := fun h =>
    hf (mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr h,hrd⟩)
  have ht : 0 < a (i+1) := a_pos (by omega)
  have hu : 0 < a (i+2) := a_pos (by omega)
  have hdC : (a (i+2)).Coprime d := by
    apply (Nat.disjoint_primeFactors hu.ne' hd0.ne').mp
    rw [hd, disjoint_left]
    intro x hx hx'
    apply (mem_sdiff.mp hx').2
    unfold P
    rw [Nat.primeFactors_mul ht.ne' hu.ne']
    exact mem_union_right _ hx
  have hcover : P ∪ S = Nat.primesLE r := union_sdiff_of_subset hP
  have hdR : rad (a (i+1)*a (i+2)*d) = primorial r := by
    rw [rad, Nat.primeFactors_mul (Nat.mul_pos ht hu).ne' hd0.ne', hd, hcover,
      primorial_eq_prod_primesLE]
    rfl
  have hle : a (i+3) ≤ d := by
    rw [a_next']
    apply greedy_le hd0 hdf
    · rwa [(ends i).2]
    · rw [(ends i).1, (ends i).2]
      exact ⟨r,hdR⟩
  obtain ⟨m,hm⟩ := triple i
  have hrm : r ≤ m := (Nat.mem_primesLE.mp (hm ▸ mem_union_right P hr)).1
  have hS : S ⊆ (a (i+3)).primeFactors := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    have hx' := Nat.primesLE_mono hrm ha
    rw [← hm] at hx'
    exact (mem_union.mp hx').resolve_left hb
  have hdv : d ∣ a (i+3) :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hS) (Nat.prod_primeFactors_dvd _)
  have eq := le_antisymm hle (Nat.le_of_dvd (a_pos (by omega)) hdv)
  refine ⟨eq, ?_⟩
  rw [seen, eq, hd]
  refine Subset.antisymm (union_subset (sdiff_subset) hprev) ?_
  rw [← hcover]
  exact union_subset (hPL.trans subset_union_right) subset_union_left

/-- An introduction in a composite is the only way a new prime can
start waiting. The bound at those instants propagates to all prefixes. -/
theorem waiting (h : H1) (i : ℕ) :
    ((terms i).toFinset.biUnion Nat.primeFactors \ (terms i).toFinset).card ≤ 2 := by
  induction i with
  | zero =>
    change ([1,2].toFinset.biUnion Nat.primeFactors \ [1,2].toFinset).card ≤ 2
    simp [Nat.prime_two.primeFactors]
    decide
  | succ i ih =>
    let L := (terms i).toFinset
    let F := L.biUnion Nat.primeFactors
    let v := a (i+3)
    by_cases he : ∃ r ∈ v.primeFactors, r ∉ F ∧ ¬v.Prime
    · obtain ⟨r,hr,hf,hc⟩ := he
      have hb := h i r hr hf hc
      rw [(first_multiple (i := i) hr hf).2, prefix_step]
      have sub : Nat.primesLE r \ insert v L ⊆ insert r (Nat.primesLE (r-1) \ L) := by
        intro x hx
        obtain ⟨ha,hb'⟩ := mem_sdiff.mp hx
        obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp ha
        by_cases hxr : x = r
        · exact mem_insert.mpr (.inl hxr)
        · exact mem_insert.mpr (.inr (mem_sdiff.mpr
            ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩, fun h' => hb' (mem_insert_of_mem h')⟩))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by unfold L; omega))
    · rw [seen, prefix_step]
      refine le_trans (card_le_card ?_) ih
      intro r hr
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hr
      refine mem_sdiff.mpr ⟨?_,fun hx => hout (mem_insert_of_mem hx)⟩
      rcases mem_union.mp hin with hv|hs
      · by_contra hn
        have hp : v.Prime := Classical.byContradiction fun hnp => he ⟨r,hv,hn,hnp⟩
        change r ∈ v.primeFactors at hv
        rw [hp.primeFactors, mem_singleton] at hv
        exact hout (mem_insert.mpr (.inl hv))
      · exact hs

private theorem prime_count_mono {i j : ℕ} (hij : i ≤ j) :
    ((terms i).toFinset.filter Nat.Prime).card ≤ ((terms j).toFinset.filter Nat.Prime).card := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [prefix_step]
    exact ih.trans (card_le_card (filter_subset_filter _ (subset_insert _ _)))

private theorem seen_bound (h : H1) (i : ℕ) :
    ((terms i).toFinset.biUnion Nat.primeFactors).card ≤
      ((terms i).toFinset.filter Nat.Prime).card + 2 := by
  let L := (terms i).toFinset
  let F := L.biUnion Nat.primeFactors
  have sub : F ⊆ L.filter Nat.Prime ∪ (F \ L) := by
    intro x hx
    by_cases hmem : x ∈ L
    · obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
      exact mem_union_left _ (mem_filter.mpr ⟨hmem, Nat.prime_of_mem_primeFactors hy⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hmem⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (waiting h i) _))

/-- It suffices to compare just two counts. A record pair losing at least
two of the preceding primes automatically obeys this inequality. -/
theorem pair_bound (h1 : H1) (h2 : H2) (i : ℕ) :
    (a (i+1)*a (i+2)).primeFactors.card ≤ ((terms i).toFinset.filter Nat.Prime).card := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      have h1' : a 1 = 1 := (a_read' 0 1 (by decide) (by decide)).symm
      have h2' : a 2 = 2 := (a_read' 0 2 (by decide) (by decide)).symm
      rw [h1', h2', one_mul, Nat.prime_two.primeFactors, terms]
      decide
    | succ i =>
      let S := (a (i+2)*a (i+3)).primeFactors
      let F := (terms (i+1)).toFinset.biUnion Nat.primeFactors
      let T := (a (i+1)).primeFactors
      have hS : S ⊆ F := pair_seen (i+1)
      have hT : T ⊆ F := by
        intro x hx
        exact mem_biUnion.mpr ⟨a (i+1), List.mem_toFinset.mpr
          (inPrefix (i+1) (i+1) (by omega) (by omega)),hx⟩
      by_cases recd : ∀ j ≤ i, (a (j+1)*a (j+2)).primeFactors.card < S.card
      · by_cases hl : (T \ S).card ≤ 1
        · apply card_le_card
          intro x hx
          exact mem_filter.mpr ⟨h2 i recd hl hx,Nat.prime_of_mem_primeFactors hx⟩
        · have hsub : T \ S ⊆ F \ S := by
            intro x hx
            exact mem_sdiff.mpr ⟨hT (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
          have ha := card_le_card hsub
          have hb := card_sdiff_add_card_eq_card hS
          have hc : F.card ≤ ((terms (i+1)).toFinset.filter Nat.Prime).card + 2 :=
            seen_bound h1 (i+1)
          change S.card ≤ _
          omega
      · push Not at recd
        obtain ⟨j,hj,hj'⟩ := recd
        exact hj'.trans ((ih j (by omega)).trans (prime_count_mono (by omega)))

/-- The comparison alone, without the two event hypotheses, forces the
prime terms in every prefix to form an initial segment of the primes.
It suffices to check it up to that prefix. -/
theorem ordered (n : ℕ)
    (cap : ∀ i < n, (a (i+1)*a (i+2)).primeFactors.card ≤
      ((terms i).toFinset.filter Nat.Prime).card) :
    ∀ q ∈ terms n, q.Prime → ∀ p : ℕ, p.Prime → p < q → p ∈ terms n := by
  induction n with
  | zero =>
    intro q hq hq' p hp hlt
    have hl : q ≤ 2 := by
      simp [terms] at hq
      omega
    have := hp.two_le
    omega
  | succ i ih =>
    have old := ih (fun j hj => cap j (by omega))
    intro q hq hq' p hp hlt
    rw [terms, List.mem_append, List.mem_singleton] at hq ⊢
    left
    rcases hq with hq | hq
    · exact old q hq hq' p hp hlt
    have fresh : q ∉ terms i := hq.symm ▸ (next_legal i).2.1
    let C := (terms i).toFinset.filter Nat.Prime
    have sub : C ⊆ Nat.primesLE (q-1) := by
      intro r hr
      obtain ⟨hr,hr'⟩ := mem_filter.mp hr
      have hin := List.mem_toFinset.mp hr
      have hlt' : r < q := by
        rcases lt_trichotomy r q with h|h|h
        · exact h
        · exact (fresh (h ▸ hin)).elim
        · exact (fresh (old r hin hr' q hq' h)).elim
      exact Nat.mem_primesLE.mpr ⟨by omega,hr'⟩
    obtain ⟨m,hm⟩ := triple i
    rw [a_next', ← hq, hq'.primeFactors] at hm
    have hqm : q ≤ m :=
      (Nat.mem_primesLE.mp (hm ▸ mem_union_right _ (mem_singleton_self q))).1
    have enough : Nat.primesLE (q-1) ⊆ (a (i+1)*a (i+2)).primeFactors := by
      intro r hr
      obtain ⟨hrq,hrp⟩ := Nat.mem_primesLE.mp hr
      have hrm : r ∈ Nat.primesLE m := Nat.mem_primesLE.mpr ⟨by omega,hrp⟩
      rw [← hm, mem_union, mem_singleton] at hrm
      have := hq'.pos
      exact hrm.resolve_right (by omega)
    have he : C = Nat.primesLE (q-1) :=
      eq_of_subset_of_card_le sub ((card_le_card enough).trans (cap i (by omega)))
    have hpc : p ∈ C := he.symm ▸ Nat.mem_primesLE.mpr ⟨by omega,hp⟩
    exact List.mem_toFinset.mp (mem_filter.mp hpc).1

theorem main : H1 → H2 → OMA.R_oeis_a374575_R1.H2 := by
  intro h1 h2 i p q hp hq hpq hpL hqL hc hr
  have hle := greedy_le hq.pos hqL hc hr
  obtain ⟨hx,hn,hc',hr'⟩ := next_legal i
  refine ⟨next (terms i),lt_of_le_of_ne hle ?_,hx,hn,hc',hr'⟩
  intro he
  have hm : q ∈ terms (i+1) := by rw [terms, he]; simp
  have hit := ordered (i+1) (fun j _ => pair_bound h1 h2 j) q hm hq p hp hpq
  rw [terms, he, List.mem_append, List.mem_singleton] at hit
  exact hpL (hit.resolve_right hpq.ne)

end OMA.R_oeis_a374575_R1_H2_R2
