import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2
import Mathlib
-- Credit: @Qwert-ly

/-!
# A reduction to 1-tough graphs

Background lemmas adapted from the local WrittenOnTheWallII.GraphConjecture199
reductions R1 and R1.H2.R1, and the proof of R1.H2.R1.H2.R1.H2.R1.H1.
The latter includes the shortest connector construction of R1.H2.R1.H1.
Here columns represent arbitrary components, including cliques with restricted
entry and exit vertices.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2_H1_R1

section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem star_tree (v : V) (S : Finset V)
    (hind : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b)) (hadj : ∀ x ∈ S, G.Adj v x) :
    (G.induce (↑(insert v S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : (↑(insert v (∅ : Finset V)) : Set V) = {v} := by ext y; simp
    rw [hs]
    let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
    let _ : Subsingleton ↥({v} : Set V) := ⟨fun a b => Subtype.ext
      ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
    exact IsTree.of_subsingleton
  | @insert x S hx ih =>
    have hvx := hadj x (mem_insert_self x S)
    have hS : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) :=
      hind.mono (by simpa only [coe_insert] using Set.subset_insert x (S : Set V))
    have hT := ih hS (fun y hy => hadj y (mem_insert_of_mem hy))
    rw [insert_comm]
    apply hT.induce_insert_of_unique_adj (by simp [hx, hvx.ne.symm])
      (mem_insert_self v S) hvx.symm
    intro y hy hxy
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    exact (hind (mem_insert_self x S) (mem_insert_of_mem hy) hxy.ne hxy).elim

/-- An independent subset of a neighborhood extends to an induced star. -/
private theorem star_bound (v : V) (S : Finset V) (hind : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ x ∈ S, G.Adj v x) : S.card + 1 ≤ largestInducedTreeSize G := by
  have hvS : v ∉ S := fun h => (hadj v h).ne rfl
  simpa only [card_insert_of_notMem hvS] using
    card_le_largestInducedTreeSize (star_tree v S hind hadj)

private theorem dist_le_two (hG : G.Connected) (ht : largestInducedTreeSize G ≤ 3)
    (x y : V) : G.dist x y ≤ 2 := by
  obtain ⟨p, hp, hlen⟩ := (hG x y).exists_path_of_dist
  have hc := card_le_largestInducedTreeSize (p.induce_support_isTree_of_length_eq_dist hlen)
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen] at hc
  omega

omit [Fintype V] [DecidableEq V] in
private theorem adj_of_cross_walk {v x y : V} (L : Set V)
    (hx : x ∈ L) (hy : y ∉ L) (hyv : y ≠ v)
    (hcross : ∀ a ∈ L, ∀ b ∉ L, b ≠ v → ¬ G.Adj a b)
    (p : G.Walk x y) (hp : p.length ≤ 2) : G.Adj x v ∧ G.Adj v y := by
  cases p with
  | nil => exact (hy hx).elim
  | @cons _ z _ hxz q =>
    cases q with
    | nil => exact (hcross _ hx _ hy hyv hxz).elim
    | @cons _ w _ hzw r =>
      cases r with
      | nil =>
        by_cases hz : z ∈ L
        · exact (hcross _ hz _ hy hyv hzw).elim
        · have hzv : z = v := by
            by_contra hne
            exact hcross _ hx _ hz hne hxz
          subst z
          exact ⟨hxz, hzw⟩
      | cons _ _ =>
        simp at hp


private theorem no_star_three (v a b c : V) (ht : largestInducedTreeSize G ≤ 3)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) : False := by
  have hind : ((↑({a, b, c} : Finset V)) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
    intro x hx y hy hne
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact hnab | exact hnac | exact hnbc | exact (fun h => hnab h.symm)
            | exact (fun h => hnac h.symm) | exact (fun h => hnbc h.symm) | contradiction
  have h := star_bound v {a, b, c} hind (by simp [ha, hb, hc])
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
      card_singleton]
  omega

private theorem hamiltonian_of_cut_partition (v : V) (L : Set V)
    (hG : G.Connected) (ht : largestInducedTreeSize G ≤ 3)
    (hv : v ∉ L) (hL : L.Nonempty) (hR : ∃ y ∉ L, y ≠ v)
    (hcross : ∀ a ∈ L, ∀ b ∉ L, b ≠ v → ¬ G.Adj a b) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨x, hx⟩ := hL
  obtain ⟨y, hy, hyv⟩ := hR
  have cross_adj {a b : V} (ha : a ∈ L) (hb : b ∉ L) (hbv : b ≠ v) :
      G.Adj a v ∧ G.Adj v b := by
    obtain ⟨p, plen⟩ := (hG a b).exists_walk_length_eq_dist
    exact adj_of_cross_walk L ha hb hbv hcross p (by rw [plen]; exact dist_le_two hG ht a b)
  have hall {a : V} (ha : a ≠ v) : G.Adj v a := by
    by_cases haL : a ∈ L
    · exact (cross_adj haL hy hyv).1.symm
    · exact (cross_adj hx haL ha).2
  have hleft {a b : V} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : G.Adj a b := by
    by_contra hn
    have hav : a ≠ v := fun h => hv (h ▸ ha)
    have hbv : b ≠ v := fun h => hv (h ▸ hb)
    exact no_star_three v a b y ht (hall hav) (hall hbv) (hall hyv) hab
      (fun h => hy (h ▸ ha)) (fun h => hy (h ▸ hb)) hn
      (hcross a ha y hy hyv) (hcross b hb y hy hyv)
  have hright {a b : V} (ha : a ∉ L) (hav : a ≠ v) (hb : b ∉ L) (hbv : b ≠ v)
      (hab : a ≠ b) : G.Adj a b := by
    by_contra hn
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    exact no_star_three v x a b ht (hall hxv) (hall hav) (hall hbv)
      (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx)) hab
      (hcross x hx a ha hav) (hcross x hx b hb hbv) hn
  let left := (univ.filter (· ∈ L)).toList
  let right := (univ.filter (fun a => a ∉ L ∧ a ≠ v)).toList
  have memLeft {a : V} : a ∈ left ↔ a ∈ L := by simp [left]
  have memRight {a : V} : a ∈ right ↔ a ∉ L ∧ a ≠ v := by simp [right]
  have ndLeft : left.Nodup := nodup_toList _
  have ndRight : right.Nodup := nodup_toList _
  have lc : left.IsChain G.Adj := by
    apply List.Pairwise.isChain
    apply List.pairwise_iff_get.mpr
    intro i j hij
    exact hleft (memLeft.mp (List.get_mem _ _)) (memLeft.mp (List.get_mem _ _))
      (List.pairwise_iff_get.mp ndLeft i j hij)
  have rc : right.IsChain G.Adj := by
    apply List.Pairwise.isChain
    apply List.pairwise_iff_get.mpr
    intro i j hij
    obtain ⟨hni, hiv⟩ := memRight.mp (List.get_mem right i)
    obtain ⟨hnj, hjv⟩ := memRight.mp (List.get_mem right j)
    exact hright hni hiv hnj hjv (List.pairwise_iff_get.mp ndRight i j hij)
  let l := left ++ v :: right
  have hchain : l.IsChain G.Adj := by
    apply lc.append
    · apply rc.cons
      intro z hz
      exact hall (memRight.mp (List.mem_of_mem_head? hz)).2
    · intro a ha b hb
      have hav : a ≠ v := fun h => hv (h ▸ memLeft.mp (List.mem_of_mem_getLast? ha))
      have hbv : v = b := by simpa using hb
      simpa [hbv] using (hall hav).symm
  have hn : l.Nodup := by
    refine List.nodup_append'.mpr ⟨ndLeft, List.nodup_cons.mpr ⟨?_, ndRight⟩, ?_⟩
    · exact fun h => (memRight.mp h).2 rfl
    · intro z hz hz'
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact hv (memLeft.mp hz)
      · exact (memRight.mp hz').1 (memLeft.mp hz)
  have hmem (z : V) : z ∈ l := by
    by_cases hz : z ∈ L
    · exact List.mem_append_left _ (memLeft.mpr hz)
    · apply List.mem_append_right
      by_cases hzv : z = v
      · simp [hzv]
      · exact List.mem_cons_of_mem _ (memRight.mpr ⟨hz, hzv⟩)
  have hne : l ≠ [] := fun he => by simpa [he] using hmem v
  let p := Walk.ofSupport l hne hchain
  have hs : p.support = l := Walk.support_ofSupport hne hchain
  have hp : p.IsPath := by
    apply Walk.IsPath.mk'
    rwa [hs]
  exact ⟨_, _, p, hp.isHamiltonian_of_mem (fun z => by rw [hs]; exact hmem z)⟩

/-- In a connected graph with a cut vertex, induced-tree order at most three forces a
Hamiltonian path. The two sides of the cut are cliques, and the cut vertex joins both. -/
private theorem hamiltonian_of_cut_vertex [Nontrivial V] (hG : G.Connected)
    (ht : largestInducedTreeSize G ≤ 3) (v : V)
    (hcut : ¬ (G.induce ({v} : Set V)ᶜ).Connected) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨x, hx⟩ := exists_ne v
  let a : ↥(({v} : Set V)ᶜ) := ⟨x, by simpa using hx⟩
  let K := G.induce ({v} : Set V)ᶜ
  obtain ⟨b, hb⟩ : ∃ b, ¬ K.Reachable a b := by
    by_contra! h
    let _ : Nonempty ↥(({v} : Set V)ᶜ) := ⟨a⟩
    have hc : K.Connected := ⟨fun c d => (h c).symm.trans (h d)⟩
    exact hcut hc
  let L : Set V := {z | ∃ c : ↥(({v} : Set V)ᶜ), c.val = z ∧ K.Reachable a c}
  have hv : v ∉ L := by
    rintro ⟨⟨z, hz⟩, he, -⟩
    change z = v at he
    exact hz (Set.mem_singleton_iff.mpr he)
  have hL : L.Nonempty := ⟨x, a, rfl, Reachable.refl _⟩
  have hR : ∃ y ∉ L, y ≠ v := by
    refine ⟨b.val, ?_, fun he => b.property (Set.mem_singleton_iff.mpr he)⟩
    rintro ⟨c, hc, hac⟩
    exact hb ((Subtype.ext hc) ▸ hac)
  have hcross : ∀ u ∈ L, ∀ w ∉ L, w ≠ v → ¬ G.Adj u w := by
    rintro u ⟨c, rfl, hac⟩ w hw hwv hcw
    let d : ↥(({v} : Set V)ᶜ) := ⟨w, by simpa using hwv⟩
    have hcd : K.Adj c d := hcw
    exact hw ⟨d, rfl, hac.trans hcd.reachable⟩
  exact hamiltonian_of_cut_partition v L hG ht hv hL hR hcross

/-- The cut-vertex case of Written on the Wall II conjecture 199. -/
private theorem conjecture199_of_cut_vertex [Nontrivial V] (hG : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (v : V)
    (hcut : ¬ (G.induce ({v} : Set V)ᶜ).Connected) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hk : vertexConnectivity G ≤ 1 := by
    unfold vertexConnectivity
    split_ifs
    · omega
    · apply csInf_le'
      refine ⟨{v}, by simp, Or.inl ?_⟩
      rwa [coe_singleton]
  exact hamiltonian_of_cut_vertex hG (by omega) v hcut

private theorem hamiltonian_of_card_two [Nontrivial V] (hG : G.Connected)
    (hn : Fintype.card V = 2) : ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨p, hp⟩ := (hG a b).exists_isPath
  have hin : ({a, b} : Finset V) ⊆ p.support.toFinset := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr p.start_mem_support
    · exact List.mem_toFinset.mpr p.end_mem_support
  have hc := card_le_card hin
  rw [card_insert_of_notMem (by simpa using hab), card_singleton] at hc
  have hs : p.support.toFinset = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa [hn] using hc
  exact ⟨a, b, p, hp.isHamiltonian_of_mem (fun x => List.mem_toFinset.mp (by simp [hs]))⟩

/-- Written on the Wall II conjecture 199 holds at vertex connectivity at most one. -/
private theorem conjecture199_of_connectivity_le_one [Nontrivial V] (hG : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ1 : vertexConnectivity G ≤ 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have hn : 1 < Fintype.card V := Fintype.one_lt_card
  by_cases hn2 : Fintype.card V = 2
  · exact hamiltonian_of_card_two hG hn2
  let A : Set ℕ := {k | ∃ S : Finset V, S.card = k ∧
    (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
  have hkn : vertexConnectivity G = sInf A := by
    unfold vertexConnectivity
    rw [if_neg hn.not_ge]
  have hA : A.Nonempty := by
    let v : V := Classical.choice hG.nonempty
    exact ⟨Fintype.card V - 1, univ.erase v, by simp, Or.inr (by simp)⟩
  obtain ⟨S, hS, hcut | hcard⟩ := Nat.sInf_mem hA
  · rw [← hkn] at hS
    have hS1 : S.card = 1 := by
      by_contra hne
      have hz : S.card = 0 := by omega
      have hempty : S = ∅ := card_eq_zero.mp hz
      apply hcut
      rw [hempty, coe_empty, Set.compl_empty]
      exact G.induceUnivIso.connected_iff.mpr hG
    obtain ⟨v, rfl⟩ := card_eq_one.mp hS1
    exact conjecture199_of_cut_vertex hG hκ v (by rwa [coe_singleton] at hcut)
  · rw [← hkn] at hS
    omega

end

section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Removing fewer vertices than the vertex connectivity leaves a connected graph. -/
private theorem connected_of_card_lt_vertexConnectivity (T : Finset V)
    (hT : T.card < vertexConnectivity G) :
    (G.induce ((T : Set V)ᶜ)).Connected := by
  classical
  by_contra hn
  have hk : vertexConnectivity G ≤ T.card := by
    unfold vertexConnectivity
    split_ifs
    · omega
    · exact csInf_le' ⟨T, rfl, Or.inl hn⟩
  omega

end
section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A star and an induced two-edge arm can be combined when the arm has no edges to the spokes. -/
private theorem arm_star_bound (v a b : V) (S : Finset V)
    (hind : (S : Set V).Pairwise (fun x y => ¬ G.Adj x y))
    (hadj : ∀ x ∈ S, G.Adj v x) (hva : G.Adj v a) (hab : G.Adj a b)
    (hvb : ¬ G.Adj v b) (hbv : b ≠ v) (ha : a ∉ S) (hb : b ∉ S)
    (hba : ∀ x ∈ S, ¬ G.Adj b x) (haa : ∀ x ∈ S, ¬ G.Adj a x) :
    S.card + 3 ≤ largestInducedTreeSize G := by
  have hv : v ∉ S := fun h => (hadj v h).ne rfl
  have htree : (G.induce (↑(insert v S) : Set V)).IsTree := by
    induction S using Finset.induction_on with
    | empty =>
      have hs : (↑(insert v (∅ : Finset V)) : Set V) = {v} := by ext x; simp
      rw [hs]
      let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
      let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
        ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
      exact IsTree.of_subsingleton
    | @insert x S hx ih =>
      have hvx := hadj x (mem_insert_self x S)
      have hi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) :=
        hind.mono (by simpa only [coe_insert] using Set.subset_insert x (S : Set V))
      have hind' := ih hi (fun y hy => hadj y (mem_insert_of_mem hy))
        (fun hy => ha (mem_insert_of_mem hy)) (fun hy => hb (mem_insert_of_mem hy))
        (fun y hy => hba y (mem_insert_of_mem hy)) (fun y hy => haa y (mem_insert_of_mem hy))
        (fun hy => hv (mem_insert_of_mem hy))
      rw [insert_comm]
      apply hind'.induce_insert_of_unique_adj (by simp [hx, hvx.ne.symm])
        (mem_insert_self v S) hvx.symm
      intro y hy hxy
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      exact (hind (mem_insert_self x S) (mem_insert_of_mem hy) hxy.ne hxy).elim
  have hamem : a ∉ insert v S := by simp [hva.ne.symm, ha]
  have htree' := htree.induce_insert_of_unique_adj hamem (mem_insert_self v S) hva.symm (by
    intro x hx hax
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · exact (haa x hx hax).elim)
  have hbmem : b ∉ insert a (insert v S) := by simp [hab.ne.symm, hbv, hb]
  have htree'' := htree'.induce_insert_of_unique_adj hbmem (mem_insert_self a (insert v S))
    hab.symm (by
      intro x hx hbx
      rcases mem_insert.mp hx with rfl | hx
      · rfl
      rcases mem_insert.mp hx with rfl | hx
      · exact (hvb hbx.symm).elim
      · exact (hba x hx hbx).elim)
  have h := card_le_largestInducedTreeSize htree''
  rw [card_insert_of_notMem hbmem, card_insert_of_notMem hamem,
    card_insert_of_notMem hv] at h
  omega


/-- When the induced-tree bound is tight for a separator and its components, every
separator vertex meeting all components is adjacent to every vertex in them.
The same bound forces each component to be a clique. -/
private theorem tight_cut_component_structure {I : Type*} [Fintype I] [DecidableEq I]
    (v : V) (C : I → Set V)
    (hsep : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (hout : ∀ i, v ∉ C i)
    (hconn : ∀ i, (G.induce (C i)).Connected)
    (hmeet : ∀ i, ∃ x ∈ C i, G.Adj v x)
    (ht : largestInducedTreeSize G ≤ Fintype.card I + 1) :
    (∀ i x, x ∈ C i → G.Adj v x) ∧
      (∀ i x y, x ∈ C i → y ∈ C i → x ≠ y → G.Adj x y) := by
  classical
  choose f hf hadjf using hmeet
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact (hsep hn (hf i) (hf j)).1 he
  have sides (i : I) : ∃ S : Finset V,
      S.card = Fintype.card I - 1 ∧
      (∀ x ∈ S, ∃ j ≠ i, x ∈ C j) ∧
      (S : Set V).Pairwise (fun x y => ¬ G.Adj x y) ∧
      (∀ x ∈ S, G.Adj v x) := by
    let T := (univ : Finset I).erase i
    refine ⟨T.image f, ?_, ?_, ?_, ?_⟩
    · simp [T, card_image_of_injective _ hinj]
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact ⟨j, (mem_erase.mp hj).1, hf j⟩
    · intro x hx y hy hxy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      obtain ⟨l, _, rfl⟩ := mem_image.mp hy
      exact (hsep (fun h => hxy (congrArg f h)) (hf j) (hf l)).2
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact hadjf j
  have hcomplete (i : I) (x : V) (hx : x ∈ C i) : G.Adj v x := by
    by_contra hnx
    let T : Finset (C i) := univ.filter (fun a => G.Adj v a.val)
    have hT : T.Nonempty := ⟨⟨f i, hf i⟩, by simp [T, hadjf]⟩
    have hTu : T ≠ univ := by
      intro he
      have h : (⟨x, hx⟩ : C i) ∈ T := he ▸ mem_univ _
      exact hnx (mem_filter.mp h).2
    obtain ⟨b, hb, a, ha, hba⟩ := (hconn i).exists_adj_finset_compl hT hTu
    have hva : G.Adj v a.val := (mem_filter.mp ha).2
    have hvb : ¬ G.Adj v b.val := fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨S, hSc, hsides, hind, hadjS⟩ := sides i
    have hsep' (y : V) (hy : y ∈ C i) (z : V) (hz : z ∈ S) :
        y ≠ z ∧ ¬ G.Adj y z := by
      obtain ⟨j, hj, hzc⟩ := hsides z hz
      exact hsep hj.symm hy hzc
    have h := arm_star_bound v a.val b.val S hind hadjS hva
      (induce_adj.mp hba).symm hvb
      (fun he => hout i (he ▸ b.property))
      (fun haS => (hsep' _ a.property _ haS).1 rfl)
      (fun hbS => (hsep' _ b.property _ hbS).1 rfl)
      (fun z hz => (hsep' _ b.property z hz).2)
      (fun z hz => (hsep' _ a.property z hz).2)
    let _ : Nonempty I := ⟨i⟩
    have hi : 0 < Fintype.card I := Fintype.card_pos
    omega
  refine ⟨hcomplete, ?_⟩
  intro i x y hx hy hxy
  by_contra hn
  obtain ⟨S, hSc, hsides, hind, hadjS⟩ := sides i
  have cross (a : V) (ha : a ∈ C i) (z : V) (hz : z ∈ S) :
      a ≠ z ∧ ¬ G.Adj a z := by
    obtain ⟨j, hj, hzc⟩ := hsides z hz
    exact hsep hj.symm ha hzc
  have hxS : x ∉ S := fun h => (cross x hx x h).1 rfl
  have hyS : y ∉ S := fun h => (cross y hy y h).1 rfl
  have hi' : (↑(insert y S) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
    rw [coe_insert]
    apply Set.Pairwise.insert_of_notMem hyS hind
    intro z hz
    exact ⟨(cross y hy z hz).2, fun he => (cross y hy z hz).2 he.symm⟩
  have hxSy : x ∉ insert y S := by simp [hxy, hxS]
  have hi'' : (↑(insert x (insert y S)) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
    rw [coe_insert]
    apply Set.Pairwise.insert_of_notMem hxSy hi'
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hn, fun he => hn he.symm⟩
    · exact ⟨(cross x hx z hz).2, fun he => (cross x hx z hz).2 he.symm⟩
  have h := star_bound v (insert x (insert y S)) hi'' (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hcomplete i _ hx
    rcases mem_insert.mp hz with rfl | hz
    · exact hcomplete i _ hy
    · exact hadjS z hz)
  rw [card_insert_of_notMem hxSy, card_insert_of_notMem hyS] at h
  let _ : Nonempty I := ⟨i⟩
  have hi : 0 < Fintype.card I := Fintype.card_pos
  omega

end
section

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem chain_join {L R : List V} {x y : V}
    (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y) (hxy : G.Adj x y) :
    (L ++ R).IsChain G.Adj := by
  apply hL.append hR
  intro a ha b hb
  have he : x = a := by simpa [hx] using ha
  have he' : y = b := by simpa [hy] using hb
  exact he ▸ he' ▸ hxy

/-- A longest vertex list may be chosen by maximizing its length. -/
private theorem exists_longest_chain [Fintype V] [Nonempty V] :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length := by
  classical
  let T : Set ℕ := {n | ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = n}
  have hf : T.Finite := (Set.finite_le_nat (Fintype.card V)).subset (by
    rintro _ ⟨l,hl,_,rfl⟩
    change l.length ≤ _
    simpa only [List.toFinset_card_of_nodup hl] using card_le_univ l.toFinset)
  let x : V := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨n,⟨L,hn,hc,hlen⟩,hmax⟩ := hf.exists_maximal
    ⟨1,[x],by simp,List.IsChain.singleton x,rfl⟩
  refine ⟨L,?_,hn,hc,?_⟩
  · intro he
    have hh : n ≤ 1 → 1 ≤ n := hmax ⟨[x],by simp,List.IsChain.singleton x,rfl⟩
    simp [he] at hlen
    omega
  · intro Q hQn hQc
    have hh := hmax ⟨Q,hQn,hQc,rfl⟩
    omega

/-- Neither endpoint of a longest path has a neighbor off the path. -/
private theorem longest_chain_endpoints {L : List V} (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    {x : V} (hx : x ∉ L) :
    (∀ a ∈ L.head?, ¬ G.Adj a x) ∧ (∀ a ∈ L.getLast?, ¬ G.Adj a x) := by
  constructor
  · intro a ha hax
    have h := hm (x :: L) (List.nodup_cons.mpr ⟨hx,hn⟩) (hc.cons (by
      intro b hb
      rw [ha] at hb
      have he : a = b := by simpa using hb
      exact he ▸ hax.symm))
    simp at h
  · intro a ha hax
    have hn' : (L ++ [x]).Nodup := by
      refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
      intro y hy z hz
      have he : z = x := by simpa using hz
      exact fun h => hx ((h.trans he) ▸ hy)
    have hc' := chain_join hc (List.IsChain.singleton x)
      ha (by simp : ([x] : List V).head? = some x) hax
    have h := hm (L ++ [x]) hn' hc'
    simp at h

/-- The start of a longest path cannot see the successor of a vertex with an
off-path neighbor. -/
private theorem longest_chain_head_misses_successor (P B : List V) (a x y c : V)
    (hhead : (P ++ x :: y :: B).head? = some a)
    (hn : (P ++ x :: y :: B).Nodup) (hc : (P ++ x :: y :: B).IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ (P ++ x :: y :: B).length)
    (hco : c ∉ P ++ x :: y :: B) (hxc : G.Adj x c) : ¬ G.Adj a y := by
  intro hay
  let A := P ++ [x]
  let D := y :: B
  have hsplit : A ++ D = P ++ x :: y :: B := by simp [A,D,List.append_assoc]
  have hAn : A.Nodup := (hsplit ▸ hn : (A ++ D).Nodup).of_append_left
  have hDn : D.Nodup := (hsplit ▸ hn : (A ++ D).Nodup).of_append_right
  have hAc : A.IsChain G.Adj := (hsplit ▸ hc : (A ++ D).IsChain G.Adj).left_of_append
  have hDc : D.IsChain G.Adj := (hsplit ▸ hc : (A ++ D).IsChain G.Adj).right_of_append
  have hAl : A.getLast? = some x := by simp [A]
  have hAh : A.head? = some a := by
    have hAne : A ≠ [] := by simp [A]
    rw [← List.head?_append_of_ne_nil _ hAne, hsplit, hhead]
  have hR : A.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (hAc.imp fun _ _ h => h.symm)
  have hR' : (A.reverse ++ D).IsChain G.Adj :=
    chain_join hR hDc (by simpa using hAh) rfl hay
  have hc' : (c :: (A.reverse ++ D)).IsChain G.Adj := by
    apply hR'.cons
    intro z hz
    have hAne : A.reverse ≠ [] := by simp [A]
    rw [List.head?_append_of_ne_nil _ hAne, List.head?_reverse, hAl] at hz
    have he : x = z := by simpa using hz
    exact he ▸ hxc.symm
  have hn' : (A.reverse ++ D).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hAn,hDn,?_⟩
    intro u hu z hz
    exact (List.nodup_append.mp (hsplit ▸ hn : (A ++ D).Nodup)).2.2
      u (List.mem_reverse.mp hu) z hz
  have hcc : c ∉ A.reverse ++ D := by
    simpa only [List.mem_append,List.mem_reverse,hsplit.symm] using hco
  have hh := hm _ (List.nodup_cons.mpr ⟨hcc,hn'⟩) hc'
  rw [← hsplit] at hh
  simp at hh

/-- An off-path connecting path may replace any split into two consecutive
pieces, contradicting maximality. -/
private theorem longest_chain_no_detour_gap {A D M : List V} {x y c d : V}
    (hAn : A.Nodup) (hDn : D.Nodup) (hMn : M.Nodup)
    (hAc : A.IsChain G.Adj) (hDc : D.IsChain G.Adj) (hMc : M.IsChain G.Adj)
    (hAD : A.Disjoint D) (hAM : A.Disjoint M) (hMD : M.Disjoint D)
    (hAl : A.getLast? = some x) (hDh : D.head? = some y)
    (hMh : M.head? = some c) (hMl : M.getLast? = some d)
    (hxc : G.Adj x c) (hdy : G.Adj d y)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ (A ++ D).length) : False := by
  have hAMn := hAn.append hMn hAM
  have hAMc := chain_join hAc hMc hAl hMh hxc
  have hAMl : (A ++ M).getLast? = some d := by simp [hMl]
  have hAMD : (A ++ M).Disjoint D := by
    intro z hz hz'
    exact (List.mem_append.mp hz).elim (fun h => hAD h hz') (fun h => hMD h hz')
  have h := hm ((A ++ M) ++ D) (hAMn.append hDn hAMD)
    (chain_join hAMc hDc hAMl hDh hdy)
  have hne : M ≠ [] := by intro he; simp [he] at hMh
  have hp : 0 < M.length := List.length_pos_iff.mpr hne
  simp only [List.length_append] at h
  omega

/-- The successors of two separated attachments cannot see each other. A
detour joins the attachments and the intervening piece is traversed backwards. -/
private theorem longest_chain_no_detour_chord {A B D M : List V} {x y z t c d : V}
    (hA : A.getLast? = some x) (hB : B.head? = some y) (hB' : B.getLast? = some z)
    (hD : D.head? = some t) (hM : M.head? = some c) (hM' : M.getLast? = some d)
    (hn : ((A ++ B) ++ D).Nodup) (hc : ((A ++ B) ++ D).IsChain G.Adj)
    (hMn : M.Nodup) (hMc : M.IsChain G.Adj)
    (hdis : M.Disjoint ((A ++ B) ++ D)) (hxc : G.Adj x c) (hdz : G.Adj d z)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj →
      Q.length ≤ ((A ++ B) ++ D).length) : ¬ G.Adj y t := by
  intro hyt
  have hAc := hc.left_of_append.left_of_append
  have hBc := hc.left_of_append.right_of_append
  have hDc := hc.right_of_append
  have hR : B.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hBc.imp fun _ _ h => h.symm)
  have hAMc := chain_join hAc hMc hA hM hxc
  have hAMl : (A ++ M).getLast? = some d := by simp [hM']
  have hARc := chain_join hAMc hR hAMl (by simpa using hB') hdz
  have hARl : ((A ++ M) ++ B.reverse).getLast? = some y := by simp [hB]
  have hnewc := chain_join hARc hDc hARl hD hyt
  have hperm : (((A ++ M) ++ B.reverse) ++ D).Perm (((A ++ B) ++ D) ++ M) := by
    calc
      (((A ++ M) ++ B.reverse) ++ D).Perm (((A ++ M) ++ B) ++ D) :=
        ((List.reverse_perm B).append_left (A ++ M)).append_right D
      _ = A ++ (M ++ (B ++ D)) := by simp [List.append_assoc]
      (A ++ (M ++ (B ++ D))).Perm (A ++ ((B ++ D) ++ M)) := (show (M ++ (B ++ D)).Perm ((B ++ D) ++ M) from List.perm_append_comm).append_left A
      _ = (((A ++ B) ++ D) ++ M) := by simp [List.append_assoc]
  have hnewn := hperm.nodup_iff.mpr (hn.append hMn hdis.symm)
  have h := hm _ hnewn hnewc
  have hne : M ≠ [] := by intro he; simp [he] at hM
  have hp : 0 < M.length := List.length_pos_iff.mpr hne
  simp only [List.length_append,List.length_reverse] at h
  omega

end

section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem pathSuccGivesMem {L : List V} {x y : V} (h : (∃ P B : List _, L = P ++ x :: y :: B)) :
    x ∈ L ∧ y ∈ L := by
  obtain ⟨P,B,rfl⟩ := h
  simp

omit [Fintype V] in
private theorem pathSuccIndex {L : List V} (hn : L.Nodup) {x y : V}
    (h : (∃ P B : List _, L = P ++ x :: y :: B)) : L.idxOf y = L.idxOf x + 1 := by
  obtain ⟨P,B,rfl⟩ := h
  have hp := List.nodup_append.mp hn
  have hx : x ∉ P := fun h => hp.2.2 x h x (by simp) rfl
  have hy : y ∉ P := fun h => hp.2.2 y h y (by simp) rfl
  have hxy : x ≠ y := fun h => (List.nodup_cons.mp hp.2.1).1 (by simp [h])
  rw [List.idxOf_append_of_notMem hx,List.idxOf_append_of_notMem hy]
  simp [List.idxOf_cons_ne _ hxy]

omit [Fintype V] in
private theorem eq_of_same_idx {L : List V} {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (h : L.idxOf x = L.idxOf y) : x = y := by
  have hx' := List.getElem?_idxOf hx
  have hy' := List.getElem?_idxOf hy
  rw [h,hy'] at hx'
  exact (Option.some.inj hx').symm

omit [Fintype V] in
private theorem pathSuccRightUnique {L : List V} (hn : L.Nodup) {x y z : V}
    (h : (∃ P B : List _, L = P ++ x :: y :: B)) (h' : (∃ P B : List _, L = P ++ x :: z :: B)) : y = z :=
  eq_of_same_idx (pathSuccGivesMem h).2 (pathSuccGivesMem h').2
    ((pathSuccIndex hn h).trans (pathSuccIndex hn h').symm)

omit [Fintype V] in
private theorem pathSuccLeftUnique {L : List V} (hn : L.Nodup) {x y z : V}
    (h : (∃ P B : List _, L = P ++ x :: z :: B)) (h' : (∃ P B : List _, L = P ++ y :: z :: B)) : x = y := by
  apply eq_of_same_idx (pathSuccGivesMem h).1 (pathSuccGivesMem h').1
  have hx := pathSuccIndex hn h
  have hy := pathSuccIndex hn h'
  omega

omit [Fintype V] [DecidableEq V] in
private theorem outside_path_list {C : Set V} (hc : (G.induce C).Connected)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.head? = some a ∧
      L.getLast? = some b ∧ (∀ x ∈ L, x ∈ C) := by
  obtain ⟨p,hp⟩ := (hc ⟨a,ha⟩ ⟨b,hb⟩).exists_isPath
  let q := p.map (SimpleGraph.Embedding.induce C).toHom
  refine ⟨q.support, ?_, q.isChain_adj_support, ?_, ?_, ?_⟩
  · rw [Walk.support_map]
    exact hp.support_nodup.map Subtype.val_injective
  · rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
    rfl
  · rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
    rfl
  · intro x hx
    rw [Walk.support_map,List.mem_map] at hx
    obtain ⟨z,_,rfl⟩ := hx
    exact z.property

/-- A vertex separator surrounding an off-path component has at least κ
vertices. -/
private theorem longest_chain_attachment_card (L : List V) (C : Set V) (a : V)
    (hC : C.Nonempty) (hdis : ∀ x ∈ C, x ∉ L)
    (hclosed : ∀ x ∈ C, ∀ y ∉ L, G.Adj x y → y ∈ C)
    (ha : a ∈ L) (hna : ∀ x ∈ C, ¬ G.Adj a x)
    (S : Finset V) (hS : ∀ x, x ∈ S ↔ x ∈ L ∧ ∃ y ∈ C, G.Adj x y) :
    vertexConnectivity G ≤ S.card := by
  by_contra! hlt
  have hConn := connected_of_card_lt_vertexConnectivity S hlt
  obtain ⟨c,hc⟩ := hC
  have hcs : c ∉ S := fun h => hdis c hc ((hS c).mp h).1
  have has : a ∉ S := by
    intro hs
    obtain ⟨_,hx,hax⟩ := ((hS a).mp hs).2
    exact hna _ hx hax
  let W := ↥((S : Set V)ᶜ)
  let K := G.induce ((S : Set V)ᶜ)
  let c' : W := ⟨c,hcs⟩
  let a' : W := ⟨a,has⟩
  have chain_closed {y : W} (hy : Relation.ReflTransGen K.Adj c' y) : y.val ∈ C := by
    induction hy with
    | refl => exact hc
    | tail _ hxy ih =>
      rename_i x y _
      have he : G.Adj x.val y.val := hxy
      have hyL : y.val ∉ L := fun h => y.property ((hS y.val).mpr ⟨h,x.val,ih,he.symm⟩)
      exact hclosed _ ih _ hyL he
  exact hdis a (chain_closed ((K.reachable_iff_reflTransGen _ _).mp (hConn c' a'))) ha

omit [Fintype V] [DecidableEq V] in
private theorem pathSucc_of_attachment {L : List V} {C : Set V} {x : V}
    (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hdis : ∀ x ∈ C, x ∉ L) (hx : x ∈ L) (hxc : ∃ c ∈ C, G.Adj x c) :
    ∃ y, (∃ P B : List _, L = P ++ x :: y :: B) := by
  obtain ⟨P,B,hL⟩ := List.append_of_mem hx
  obtain ⟨c,hcC,hAdj⟩ := hxc
  cases B with
  | nil =>
    have hl : L.getLast? = some x := by simp [hL]
    exact ((longest_chain_endpoints hn hc hm (hdis c hcC)).2 _ hl hAdj).elim
  | cons y B => exact ⟨y,P,B,hL⟩

omit [Fintype V] [DecidableEq V] in
private theorem pathSucc_not_attachment {L : List V} {C : Set V} {x y : V}
    (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hC : (G.induce C).Connected) (hdis : ∀ x ∈ C, x ∉ L)
    (hs : (∃ P B : List _, L = P ++ x :: y :: B)) (hx : ∃ c ∈ C, G.Adj x c) :
    ¬ ∃ d ∈ C, G.Adj y d := by
  intro hy
  obtain ⟨P,B,rfl⟩ := hs
  obtain ⟨c,hcC,hxc⟩ := hx
  obtain ⟨d,hdC,hyd⟩ := hy
  obtain ⟨M,hMn,hMc,hMh,hMl,hMC⟩ := outside_path_list hC hcC hdC
  let A := P ++ [x]
  let D := y :: B
  have hL : A ++ D = P ++ x :: y :: B := by simp [A,D,List.append_assoc]
  have hADn : (A ++ D).Nodup := by rwa [hL]
  have hADc : (A ++ D).IsChain G.Adj := by rwa [hL]
  have hDM : M.Disjoint (A ++ D) := by
    intro z hz hz'
    exact hdis z (hMC z hz) (hL ▸ hz')
  exact longest_chain_no_detour_gap hADn.of_append_left hADn.of_append_right hMn
    hADc.left_of_append hADc.right_of_append hMc hADn.disjoint
    (fun _ ha hm => hDM hm (List.mem_append_left _ ha))
    (fun _ hm hd => hDM hm (List.mem_append_right _ hd))
    (by simp [A]) rfl hMh hMl hxc hyd.symm (by rw [hL]; exact hm)

omit [Fintype V] in
private theorem pathSucc_pair_no_adjacency_aux {L : List V} {C : Set V} {x x' y y' : V}
    (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hC : (G.induce C).Connected) (hdis : ∀ x ∈ C, x ∉ L)
    (hs : (∃ P B : List _, L = P ++ x :: y :: B)) (hs' : (∃ P B : List _, L = P ++ x' :: y' :: B))
    (hx : ∃ c ∈ C, G.Adj x c) (hx' : ∃ d ∈ C, G.Adj x' d)
    (hind : L.idxOf x < L.idxOf x') :
    ¬ G.Adj y y' := by
  have hney : x' ≠ y := fun he => pathSucc_not_attachment hn hc hm hC hdis hs hx (he ▸ hx')
  have hne : x' ≠ x := fun he => (Nat.ne_of_lt hind) (congrArg L.idxOf he).symm
  obtain ⟨P,B,hP⟩ := hs
  have hmem := (pathSuccGivesMem hs').1
  have hnod : (P ++ x :: y :: B).Nodup := hP ▸ hn
  have hnot : x' ∉ P := by
    intro hp
    have hxP : x ∉ P := fun h =>
      (List.nodup_append.mp hnod).2.2 _ h _ (by simp) rfl
    have hxi : L.idxOf x = P.length := by
      rw [hP,List.idxOf_append_of_notMem hxP]
      simp
    have hl : P.idxOf x' < P.length := List.idxOf_lt_length_iff.mpr hp
    rw [hxi,hP,List.idxOf_append_of_mem hp] at hind
    omega
  have hxB : x' ∈ B := by
    rw [hP,List.mem_append,List.mem_cons,List.mem_cons] at hmem
    exact ((hmem.resolve_left hnot).resolve_left hne).resolve_left hney
  obtain ⟨Q,R,hBR⟩ := List.append_of_mem hxB
  have hR : R ≠ [] := by
    intro he
    have hl : L.getLast? = some x' := by
      rw [hP,hBR,he]
      simp [List.getLast?_cons]
    obtain ⟨d,hd,hdx⟩ := hx'
    exact (longest_chain_endpoints hn hc hm (hdis d hd)).2 _ hl hdx
  cases R with
  | nil => contradiction
  | cons t D =>
    let A := P ++ [x]
    let B' := (y :: Q) ++ [x']
    have hEq : L = (A ++ B') ++ t :: D := by
      simp only [hP,hBR,A,B',List.append_assoc,List.cons_append,List.nil_append]
    have hsT : (∃ P B : List _, L = P ++ x' :: t :: B) := by
      refine ⟨P ++ [x,y] ++ Q,D,?_⟩
      simp [hP,hBR,List.append_assoc]
    have he : t = y' := pathSuccRightUnique hn hsT hs'
    obtain ⟨c,hcC,hxc⟩ := hx
    obtain ⟨d,hdC,hxd⟩ := hx'
    obtain ⟨M,hMn,hMc,hMh,hMl,hMC⟩ := outside_path_list hC hcC hdC
    have hdisM : M.Disjoint ((A ++ B') ++ t :: D) :=
      fun z hz hz' => hdis z (hMC z hz) (hEq.symm ▸ hz')
    rw [← he]
    exact longest_chain_no_detour_chord (by simp [A]) (by simp [B'])
      (by change ((y :: Q) ++ [x']).getLast? = some x';
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or])
      rfl hMh hMl (hEq ▸ hn) (hEq ▸ hc) hMn hMc hdisM hxc hxd.symm
      (by rw [← hEq]; exact hm)

/-- A longest path with an outside component forces an independent set of at
least two more vertices than the vertex connectivity. -/
private theorem indepNum_at_least_of_longest_outside (L : List V) (a : V) (C : Set V)
    (hhead : L.head? = some a) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hC : (G.induce C).Connected) (hdis : ∀ x ∈ C, x ∉ L)
    (hclosed : ∀ x ∈ C, ∀ y ∉ L, G.Adj x y → y ∈ C) :
    vertexConnectivity G + 2 ≤ G.indepNum := by
  classical
  let S := L.toFinset.filter (fun x => ∃ y ∈ C, G.Adj x y)
  have hS (x : V) : x ∈ S ↔ x ∈ L ∧ ∃ y ∈ C, G.Adj x y := by simp [S]
  have haL : a ∈ L := List.mem_of_mem_head? hhead
  have hna (x : V) (hx : x ∈ C) : ¬ G.Adj a x :=
    (longest_chain_endpoints hn hc hm (hdis x hx)).1 _ hhead
  obtain ⟨c⟩ := hC.nonempty
  have hκ := longest_chain_attachment_card L C a ⟨c.val,c.property⟩ hdis hclosed haL hna S hS
  have hsucc (x : S) : ∃ y, (∃ P B : List _, L = P ++ x.val :: y :: B) :=
    pathSucc_of_attachment hn hc hm hdis ((hS x.val).mp x.property).1 ((hS x.val).mp x.property).2
  choose f hf using hsucc
  have hfi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact pathSuccLeftUnique hn (hf x) (he ▸ hf y)
  let Y := S.attach.image f
  have hY : Y.card = S.card := by simp [Y,card_image_of_injective _ hfi]
  have hfL (x : V) (hx : x ∈ Y) : x ∈ L := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (pathSuccGivesMem (hf y)).2
  have hfc (x : V) (hx : x ∈ Y) : ¬ G.Adj x c.val := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    intro he
    exact pathSucc_not_attachment hn hc hm hC hdis (hf y) ((hS y.val).mp y.property).2
      ⟨c.val,c.property,he⟩
  have hfa (x : V) (hx : x ∈ Y) : ¬ G.Adj a x := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨P,B,hPB⟩ := hf y
    obtain ⟨z,hz,haz⟩ := ((hS y.val).mp y.property).2
    apply longest_chain_head_misses_successor P B a y.val (f y) z
    · rwa [← hPB]
    · rwa [← hPB]
    · rwa [← hPB]
    · rw [← hPB]; exact hm
    · rw [← hPB]; exact hdis z hz
    · exact haz
  have hYa : a ∉ Y := by
    intro he
    obtain ⟨x,_,hfx⟩ := mem_image.mp he
    have hidx := pathSuccIndex hn (hf x)
    rw [hfx] at hidx
    have ha0 : L.idxOf a = 0 := by
      cases L with
      | nil => simp at hhead
      | cons h t =>
        have he : h = a := Option.some.inj hhead
        subst h
        simp
    omega
  have hYc : c.val ∉ Y := fun h => hdis c.val c.property (hfL _ h)
  have hYind : G.IsIndepSet (Y : Set V) := by
    intro x hx y hy hne
    obtain ⟨x',_,rfl⟩ := mem_image.mp hx
    obtain ⟨y',_,rfl⟩ := mem_image.mp hy
    have hxc := ((hS x'.val).mp x'.property).2
    have hyc := ((hS y'.val).mp y'.property).2
    rcases lt_trichotomy (L.idxOf x'.val) (L.idxOf y'.val) with h | h | h
    · exact pathSucc_pair_no_adjacency_aux hn hc hm hC hdis (hf x') (hf y') hxc hyc h
    · have hxy : x' = y' := Subtype.ext (eq_of_same_idx
        (pathSuccGivesMem (hf x')).1 (pathSuccGivesMem (hf y')).1 h)
      exact (hne (congrArg f hxy)).elim
    · exact fun he => pathSucc_pair_no_adjacency_aux hn hc hm hC hdis (hf y') (hf x') hyc hxc h he.symm
  have hI : G.IsIndepSet (↑(insert c.val Y) : Set V) := by
    rw [coe_insert]
    apply Set.Pairwise.insert_of_notMem hYc hYind
    intro x hx
    exact ⟨fun he => hfc x hx he.symm,hfc x hx⟩
  have hca : a ≠ c.val := fun he => hdis c.val c.property (he ▸ haL)
  have haI : a ∉ insert c.val Y := by simp [hca,hYa]
  have hI' : G.IsIndepSet (↑(insert a (insert c.val Y)) : Set V) := by
    rw [coe_insert]
    apply Set.Pairwise.insert_of_notMem haI hI
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hna _ c.property,fun h => hna _ c.property h.symm⟩
    · exact ⟨hfa x hx,fun h => hfa x hx h.symm⟩
  have hbig := hI'.card_le_indepNum
  rw [card_insert_of_notMem haI,card_insert_of_notMem hYc,hY] at hbig
  omega

/-- The traceability form of the Chvátal–Erdős theorem. -/
private theorem hamiltonian_of_indepNum_le_vertexConnectivity_add_one
    (hG : G.Connected) (hα : G.indepNum ≤ vertexConnectivity G + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let _ : Nonempty V := hG.nonempty
  obtain ⟨L,hLe,hn,hc,hm⟩ := exists_longest_chain (G := G)
  let a := L.head hLe
  have ha : L.head? = some a := List.head?_eq_some_head hLe
  let p := Walk.ofSupport L hLe hc
  have hp : p.support = L := Walk.support_ofSupport hLe hc
  have hpath : p.IsPath := by
    apply Walk.IsPath.mk'
    rwa [hp]
  refine ⟨_,_,p,hpath.isHamiltonian_of_mem ?_⟩
  intro x
  rw [hp]
  by_contra hx
  let T := {x | x ∉ L}
  let K := G.induce T
  let q : T := ⟨x,hx⟩
  let i := K.connectedComponentMk q
  let C : Set V := Subtype.val '' i.supp
  have hdis (z : V) (hz : z ∈ C) : z ∉ L := by
    obtain ⟨y,_,rfl⟩ := hz
    exact y.property
  have hclosed (z : V) (hz : z ∈ C) (y : V) (hy : y ∉ L) (he : G.Adj z y) : y ∈ C := by
    obtain ⟨s,hs,rfl⟩ := hz
    let t : T := ⟨y,hy⟩
    have hst : K.Adj s t := he
    exact ⟨t,i.mem_supp_of_adj_mem_supp hs hst,rfl⟩
  have hC : (G.induce C).Connected := by
    let f : i.supp → C := fun x => ⟨x.val.val,x.val,x.property,rfl⟩
    have hinj : Function.Injective f := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : C => x.val) h))
    have hsurj : Function.Surjective f := by
      rintro ⟨x,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    let iso : K.induce i.supp ≃g G.induce C :=
      ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, by intro a b; rfl⟩
    exact iso.connected_iff.mp i.maximal_connected_induce_supp.1
  have h := indepNum_at_least_of_longest_outside L a C ha hn hc hm hC hdis hclosed
  omega

end

section

open SimpleGraph Finset

/-- A maximum independent set lies in one connected component of the complement.
A vertex in a different component is a common neighbor in the original graph.
Together they induce a star on one more vertex than the independence number. -/
private theorem indepNum_add_one_le_tree_of_compl_disconnected
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hd : ¬ Gᶜ.Connected) :
    G.indepNum + 1 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨S,hS⟩ := G.maximumIndepSet_exists
  have card := G.maximumIndepSet_card_eq_indepNum S hS
  rw [← card]
  have common : ∃ z, ∀ y ∈ S, G.Adj z y := by
    by_cases hne : S.Nonempty
    · obtain ⟨x,hx⟩ := hne
      obtain ⟨z,hz⟩ : ∃ z, ¬ Gᶜ.Reachable x z := by
        by_contra! h
        exact hd (Gᶜ.connected_iff_exists_forall_reachable.mpr ⟨x,h⟩)
      refine ⟨z,fun y hy => ?_⟩
      have hxy : Gᶜ.Reachable x y := by
        by_cases he : x = y
        · exact he ▸ Reachable.rfl
        · exact ((G.compl_adj x y).mpr ⟨he,hS.isIndepSet hx hy he⟩).reachable
      have hn : ¬Gᶜ.Reachable y z := fun h => hz (hxy.trans h)
      have e := (Gᶜ.reachable_or_compl_adj y z).resolve_left hn
      simpa using e.symm
    · exact ⟨Classical.arbitrary V,fun y hy => (hne ⟨y,hy⟩).elim⟩
  obtain ⟨z,hz⟩ := common
  exact star_bound z S hS.isIndepSet hz

/-- The conjecture's tree bound implies the Chvátal–Erdős numerical
traceability condition when the complement is disconnected. -/
private theorem indepNum_le_connectivity_add_one_of_compl_disconnected
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hd : ¬ Gᶜ.Connected)
    (h : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    G.indepNum ≤ vertexConnectivity G + 1 := by
  have := indepNum_add_one_le_tree_of_compl_disconnected G hd
  omega

end
section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem tree_add_leaves (T S : Finset V) (v : V)
    (hT : (G.induce (↑T : Set V)).IsTree) (hv : v ∈ T)
    (hdis : Disjoint S T) (hi : G.IsIndepSet (S : Set V))
    (ha : ∀ x ∈ S, G.Adj x v)
    (hu : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S hx ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => ha x (mem_insert_of_mem hx))
      (fun x hx y hy => hu x (mem_insert_of_mem hx) y hy)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [hx, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hv)
    have hxa := ha a (mem_insert_self _ _)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hxa (by
      intro y hy he
      rcases mem_union.mp hy with hy | hy
      · exact hu _ (mem_insert_self _ _) _ hy he
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hy) he.ne he).elim)
    rwa [union_insert]

omit [Fintype V] [DecidableEq V] in
private theorem tree_singleton (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

/-- Append two disjoint independent leaf classes to a connecting induced
tree. Each class has a single possible neighbor in the core. -/
private theorem leaf_sets_on_induced_tree (B S T : Finset V) (u v : V)
    (hB : (G.induce (B : Set V)).IsTree) (hu : u ∈ B) (hv : v ∈ B)
    (hSB : Disjoint S B) (hTB : Disjoint T B)
    (hSi : G.IsIndepSet (S : Set V)) (hTi : G.IsIndepSet (T : Set V))
    (hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y)
    (hS : ∀ x ∈ S, G.Adj x u) (hT : ∀ y ∈ T, G.Adj y v)
    (hSu : ∀ x ∈ S, ∀ y ∈ B, G.Adj x y → y = u)
    (hTv : ∀ x ∈ T, ∀ y ∈ B, G.Adj x y → y = v) :
    B.card + S.card + T.card ≤ largestInducedTreeSize G := by
  have hBS := tree_add_leaves B S u hB hu hSB hSi hS hSu
  have hTBS : Disjoint T (B ∪ S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hy with hb | hs
    · exact Finset.disjoint_left.mp hTB hx hb
    · exact (hST x hs x hx).1 rfl
  have hBST := tree_add_leaves (B ∪ S) T v hBS (mem_union.mpr (Or.inl hv))
    hTBS hTi hT (by
      intro x hx y hy hxy
      rcases mem_union.mp hy with hy | hy
      · exact hTv x hx y hy hxy
      · exact ((hST y hy x hx).2 hxy.symm).elim)
  have hb := card_le_largestInducedTreeSize hBST
  simpa only [card_union_of_disjoint hTBS.symm,card_union_of_disjoint hSB.symm] using hb

omit [Fintype V] in
/-- Two distinct nonadjacent vertices meeting the same connected set have
an induced connecting tree inside the set and those vertices. -/
private theorem connector_tree_of_common_component (u v : V) (C : Set V)
    (hne : u ≠ v) (hno : ¬ G.Adj u v) (hc : (G.induce C).Connected)
    (huC : ∃ x ∈ C, G.Adj u x) (hvC : ∃ x ∈ C, G.Adj v x) :
    ∃ B : Finset V, 3 ≤ B.card ∧ u ∈ B ∧ v ∈ B ∧
      (∀ x ∈ B, x = u ∨ x = v ∨ x ∈ C) ∧ (G.induce (B : Set V)).IsTree := by
  classical
  obtain ⟨a,ha,hua⟩ := huC
  obtain ⟨b,hb,hvb⟩ := hvC
  let S := insert u (insert v C)
  let K := G.induce S
  let u' : S := ⟨u,by simp [S]⟩
  let v' : S := ⟨v,by simp [S]⟩
  let a' : S := ⟨a,by simp [S,ha]⟩
  let b' : S := ⟨b,by simp [S,hb]⟩
  let i : G.induce C →g K :=
    ⟨fun x => ⟨x.val, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ x.property)⟩,
      fun h => h⟩
  have haReach : K.Reachable a' b' := (hc ⟨a,ha⟩ ⟨b,hb⟩).map i
  have huAdj : K.Adj u' a' := hua
  have hvAdj : K.Adj v' b' := hvb
  have hr : K.Reachable u' v' := huAdj.reachable.trans (haReach.trans hvAdj.symm.reachable)
  obtain ⟨p,hp,hpLen⟩ := hr.exists_path_of_dist
  let B₀ := p.support.toFinset
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let B := B₀.map f
  have hdist0 : K.dist u' v' ≠ 0 :=
    fun he => hne (congrArg Subtype.val (hr.dist_eq_zero_iff.mp he))
  have hdist1 : K.dist u' v' ≠ 1 := fun he =>
    hno (show K.Adj u' v' from dist_eq_one_iff_adj.mp he)
  have hBc : B.card = K.dist u' v' + 1 := by
    dsimp [B,B₀]
    rw [card_map,List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support,hpLen]
  have hBu : u ∈ B := mem_map.mpr ⟨u',List.mem_toFinset.mpr p.start_mem_support,rfl⟩
  have hBv : v ∈ B := mem_map.mpr ⟨v',List.mem_toFinset.mpr p.end_mem_support,rfl⟩
  have hSet (x : V) (hx : x ∈ B) : x = u ∨ x = v ∨ x ∈ C := by
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    have hy : y.val ∈ insert u (insert v C) := y.property
    rcases Set.mem_insert_iff.mp hy with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_insert_iff.mp h)
  have htree : (K.induce (B₀ : Set S)).IsTree :=
    p.induce_support_isTree_of_length_eq_dist hpLen
  let g : ↥(B₀ : Set S) → ↥(B : Set V) := fun a => ⟨a.val.val,
    mem_map.mpr ⟨a.val,a.property,rfl⟩⟩
  have hgi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥(B : Set V) => x.val) he))
  have hgs : Function.Surjective g := by
    intro a
    obtain ⟨x,hx,he⟩ := mem_map.mp a.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let iso : K.induce (B₀ : Set S) ≃g G.induce (B : Set V) :=
    ⟨Equiv.ofBijective g ⟨hgi,hgs⟩,by intro x y; rfl⟩
  exact ⟨B,by omega,hBu,hBv,hSet,iso.isTree_iff.mp htree⟩

/-- An edge with two sets of private, independent neighbors induces a tree
on the two centers and all selected neighbors. -/
private theorem double_star_bound (u v : V) (huv : G.Adj u v) (S T : Finset V)
    (hS : G.IsIndepSet (S : Set V)) (hT : G.IsIndepSet (T : Set V))
    (hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y)
    (hs : ∀ x ∈ S, G.Adj u x ∧ ¬ G.Adj v x)
    (ht : ∀ y ∈ T, G.Adj v y ∧ ¬ G.Adj u y)
    (hSv : v ∉ S) (hTu : u ∉ T) :
    S.card + T.card + 2 ≤ largestInducedTreeSize G := by
  let B : Finset V := {u,v}
  have hB : (G.induce (↑B : Set V)).IsTree :=
    (tree_singleton v).induce_insert_of_unique_adj
      (by simpa using huv.ne) (mem_singleton_self v) huv (by simp)
  have hSB : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact (hs _ hx).1.ne rfl
    · exact hSv hx
  have hTB : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact hTu hy
    · exact (ht _ hy).1.ne rfl
  have hBS : (G.induce (↑(B ∪ S) : Set V)).IsTree :=
    tree_add_leaves B S u hB (by simp [B]) hSB hS (fun x hx => (hs x hx).1.symm) (by
      intro x hx y hy hxy
      simp only [B,mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · rfl
      · exact ((hs x hx).2 hxy.symm).elim)
  have hTBS : Disjoint T (B ∪ S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hy with hb | hs'
    · exact Finset.disjoint_left.mp hTB hx hb
    · exact (hST x hs' x hx).1 rfl
  have hBST : (G.induce (↑((B ∪ S) ∪ T) : Set V)).IsTree :=
    tree_add_leaves (B ∪ S) T v hBS (by simp [B]) hTBS hT (fun y hy => (ht y hy).1.symm) (by
      intro y hy x hx hey
      rcases mem_union.mp hx with hxb | hxs
      · simp only [B,mem_insert,mem_singleton] at hxb
        rcases hxb with rfl | rfl
        · exact ((ht y hy).2 hey.symm).elim
        · rfl
      · exact ((hST x hxs y hy).2 hey.symm).elim)
  have hcardB : B.card = 2 := by
    dsimp [B]
    rw [card_insert_of_notMem (show u ∉ ({v} : Finset V) from by simpa using huv.ne),
      card_singleton]
  have hb := card_le_largestInducedTreeSize hBST
  rw [card_union_of_disjoint hTBS.symm,card_union_of_disjoint hSB.symm,hcardB] at hb
  omega

open scoped Classical in
/-- Every component of the complement of a separator meets at least κ
separator vertices, provided another component is present. -/
private theorem component_neighbour_count {I : Type*} [Nontrivial I]
    (U : Finset V) (C : I → Set V) (hn : ∀ i, (C i).Nonempty)
    (hout : ∀ i x, x ∈ C i → x ∉ U)
    (hcover : ∀ x ∉ U, ∃ i, x ∈ C i)
    (hsep : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (i : I) :
    vertexConnectivity G ≤ (U.filter fun u => ∃ x ∈ C i, G.Adj u x).card := by
  classical
  let N := U.filter fun u => ∃ x ∈ C i, G.Adj u x
  change vertexConnectivity G ≤ N.card
  by_contra! hN
  have hK := connected_of_card_lt_vertexConnectivity N hN
  let W := ↥((N : Set V)ᶜ)
  let S : Finset W := univ.filter fun x => x.val ∈ C i
  have hSn : S.Nonempty := by
    obtain ⟨x,hx⟩ := hn i
    have hxN : x ∉ N := fun h => hout i x hx (mem_filter.mp h).1
    exact ⟨⟨x,hxN⟩, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hSu : S ≠ univ := by
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨y,hy⟩ := hn j
    have hyN : y ∉ N := fun h => hout j y hy (mem_filter.mp h).1
    let q : W := ⟨y,hyN⟩
    intro he
    have hm : q ∈ S := he ▸ mem_univ _
    exact (hsep hj.symm (mem_filter.mp hm).2 hy).1 rfl
  obtain ⟨y,hy,x,hx,hyx⟩ := hK.exists_adj_finset_compl hSn hSu
  have hxi : x.val ∈ C i := (mem_filter.mp hx).2
  have hyi : y.val ∉ C i := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hadj : G.Adj y.val x.val := induce_adj.mp hyx
  by_cases hyU : y.val ∈ U
  · exact y.property (mem_filter.mpr ⟨hyU,x.val,hxi,hadj⟩)
  · obtain ⟨j,hyj⟩ := hcover y.val hyU
    have hne : i ≠ j := fun he => hyi (he ▸ hyj)
    exact (hsep hne hxi hyj).2 hadj.symm

omit [Fintype V] in
private theorem touching_representatives {I : Type*} (C : I → Set V) (J : Finset I)
    (u : V)
    (hsep : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (hmeet : ∀ i ∈ J, ∃ x ∈ C i, G.Adj u x) :
    ∃ B : Finset V, B.card = J.card ∧ G.IsIndepSet (B : Set V) ∧
      (∀ x ∈ B, ∃ i ∈ J, x ∈ C i) ∧ (∀ x ∈ B, G.Adj u x) := by
  classical
  have hex (i : J) : ∃ x ∈ C i.val, G.Adj u x := hmeet i.val i.property
  choose f hf hAdj using hex
  have hfi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact (hsep hn (hf i) (hf j)).1 he
  let B := J.attach.image f
  refine ⟨B,by simp [B,card_image_of_injective _ hfi],?_,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (hsep (fun h => hne (congrArg f (Subtype.ext h))) (hf i) (hf j)).2
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i.val,i.property,hf i⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hAdj i

/-- Separator incidence obeys a pairwise difference bound for each pair of distinct
centers that is adjacent or meets a common component. -/
private theorem separator_incidence_partial {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (U : Finset V) (C : I → Set V)
    (hn : ∀ i, (C i).Nonempty)
    (hout : ∀ i x, x ∈ C i → x ∉ U)
    (hcover : ∀ x ∉ U, ∃ i, x ∈ C i)
    (hsep : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ R : U → Finset I,
      (∀ u i, i ∈ R u ↔ ∃ x ∈ C i, G.Adj u.val x) ∧
      (∀ i, vertexConnectivity G ≤ (univ.filter fun u : U => i ∈ R u).card) ∧
      (∀ u, (R u).card ≤ vertexConnectivity G + 1) ∧
      (∀ u v, u ≠ v →
        (G.Adj u.val v.val ∨ ∃ i, (G.induce (C i)).Connected ∧
          (∃ x ∈ C i, G.Adj u.val x) ∧ (∃ x ∈ C i, G.Adj v.val x)) →
        (((R u \ R v) ∪ (R v \ R u))).card ≤ vertexConnectivity G) := by
  classical
  let R (u : U) := univ.filter fun i => ∃ x ∈ C i, G.Adj u.val x
  have hR (u : U) (i : I) : i ∈ R u ↔ ∃ x ∈ C i, G.Adj u.val x := by simp [R]
  refine ⟨R,hR,?_,?_,?_⟩
  · intro i
    have h := component_neighbour_count U C hn hout hcover (fun he hx hy => hsep he hx hy) i
    let emb : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have he : (univ.filter fun u : U => i ∈ R u).map emb =
        U.filter (fun u => ∃ x ∈ C i, G.Adj u x) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨y.property,(hR y i).mp (mem_filter.mp hy).2⟩
      · intro hx
        obtain ⟨hxU,hxc⟩ := mem_filter.mp hx
        refine mem_map.mpr ⟨⟨x,hxU⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        exact (hR _ i).mpr hxc
    rwa [← he,card_map] at h
  · intro u
    obtain ⟨B,hB,hBin,_,hBAdj⟩ := touching_representatives C (R u) u.val
      (fun he hx hy => hsep he hx hy) (fun i hi => (hR u i).mp hi)
    have hstar := star_bound u.val B hBin hBAdj
    omega
  · intro u v huv hcompat
    let Iu := R u \ R v
    let Iv := R v \ R u
    have hdis : Disjoint Iu Iv := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    obtain ⟨S,hSc,hSi,hSF,hSa⟩ := touching_representatives C Iu u.val
      (fun he hx hy => hsep he hx hy) (fun i hi => (hR u i).mp (mem_sdiff.mp hi).1)
    obtain ⟨T,hTc,hTi,hTF,hTa⟩ := touching_representatives C Iv v.val
      (fun he hx hy => hsep he hx hy) (fun i hi => (hR v i).mp (mem_sdiff.mp hi).1)
    have hST (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : x ≠ y ∧ ¬ G.Adj x y := by
      obtain ⟨i,hi,hxc⟩ := hSF x hx
      obtain ⟨j,hj,hyc⟩ := hTF y hy
      have hne : i ≠ j := fun he => Finset.disjoint_left.mp hdis (he ▸ hi) hj
      exact hsep hne hxc hyc
    have hS (x : V) (hx : x ∈ S) : G.Adj u.val x ∧ ¬ G.Adj v.val x := by
      refine ⟨hSa x hx,?_⟩
      obtain ⟨i,hi,hxc⟩ := hSF x hx
      exact fun he => (mem_sdiff.mp hi).2 ((hR v i).mpr ⟨x,hxc,he⟩)
    have hT (x : V) (hx : x ∈ T) : G.Adj v.val x ∧ ¬ G.Adj u.val x := by
      refine ⟨hTa x hx,?_⟩
      obtain ⟨i,hi,hxc⟩ := hTF x hx
      exact fun he => (mem_sdiff.mp hi).2 ((hR u i).mpr ⟨x,hxc,he⟩)
    have hSv : v.val ∉ S := by
      intro hx
      obtain ⟨i,_,hxc⟩ := hSF _ hx
      exact hout i _ hxc v.property
    have hTu : u.val ∉ T := by
      intro hx
      obtain ⟨i,_,hxc⟩ := hTF _ hx
      exact hout i _ hxc u.property
    have htree : S.card + T.card + 2 ≤ largestInducedTreeSize G := by
      by_cases hAdj : G.Adj u.val v.val
      · exact double_star_bound u.val v.val hAdj S T hSi hTi hST hS hT hSv hTu
      obtain ⟨i,hCi,huI,hvI⟩ := hcompat.resolve_left hAdj
      have hune : u.val ≠ v.val := fun he => huv (Subtype.ext he)
      obtain ⟨B,hBc,hBu,hBv,hBC,hBtree⟩ :=
        connector_tree_of_common_component u.val v.val (C i) hune hAdj hCi huI hvI
      have leftFar (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ C i) :
          x ≠ y ∧ ¬ G.Adj x y := by
        obtain ⟨j,hj,hxC⟩ := hSF x hx
        have hji : j ≠ i := fun he => (mem_sdiff.mp hj).2 (he.symm ▸ (hR v i).mpr hvI)
        exact hsep hji hxC hy
      have rightFar (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ C i) :
          x ≠ y ∧ ¬ G.Adj x y := by
        obtain ⟨j,hj,hxC⟩ := hTF x hx
        have hji : j ≠ i := fun he => (mem_sdiff.mp hj).2 (he.symm ▸ (hR u i).mpr huI)
        exact hsep hji hxC hy
      have hSB : Disjoint S B := by
        apply Finset.disjoint_left.mpr
        intro x hx hb
        rcases hBC x hb with he | he | he
        · exact (hSa x hx).ne he.symm
        · exact hSv (he ▸ hx)
        · exact (leftFar x hx x he).1 rfl
      have hTB : Disjoint T B := by
        apply Finset.disjoint_left.mpr
        intro x hx hb
        rcases hBC x hb with he | he | he
        · exact hTu (he ▸ hx)
        · exact (hTa x hx).ne he.symm
        · exact (rightFar x hx x he).1 rfl
      have hSu (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ B) (he : G.Adj x y) :
          y = u.val := by
        rcases hBC y hy with hu | hv | hc
        · exact hu
        · exact ((hS x hx).2 (hv ▸ he.symm)).elim
        · exact ((leftFar x hx y hc).2 he).elim
      have hTv (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ B) (he : G.Adj x y) :
          y = v.val := by
        rcases hBC y hy with hu | hv | hc
        · exact ((hT x hx).2 (hu ▸ he.symm)).elim
        · exact hv
        · exact ((rightFar x hx y hc).2 he).elim
      have hh := leaf_sets_on_induced_tree B S T u.val v.val hBtree hBu hBv hSB hTB
        hSi hTi hST (fun x hx => (hSa x hx).symm) (fun x hx => (hTa x hx).symm) hSu hTv
      omega
    change (Iu ∪ Iv).card ≤ _
    rw [card_union_of_disjoint hdis,← hSc,← hTc]
    omega

end
namespace Graph199
open SimpleGraph Finset
section
universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A walk crossing a level must visit its designated vertex if all ascending
edges cross one level and land on that vertex. -/
private theorem hit_rank {S : Set V} {d : ℕ} (rank : S → ℕ)
    (center : Fin (d+1) ↪ S)
    (hstep : ∀ x y : S, (G.induce S).Adj x y → rank x < rank y →
      rank y = rank x+1 ∧ ∃ j : Fin (d+1), rank y = j.val ∧ y = center j)
    {x y : S} (p : (G.induce S).Walk x y) (i : Fin (d+1))
    (hx : rank x < i.val) (hy : i.val ≤ rank y) : center i ∈ p.support := by
  induction p with
  | nil => omega
  | @cons a b c hab p ih =>
    by_cases hb : rank b < i.val
    · exact List.mem_cons_of_mem _ (ih hb hy)
    · have he : rank a < rank b := by omega
      obtain ⟨hne,j,hj,hbj⟩ := hstep a b hab he
      have hji : j = i := Fin.ext (by omega)
      subst j
      exact List.mem_cons_of_mem _ (hbj ▸ p.start_mem_support)

/-- An induced graph with mandatory level crossings has an induced path
through all designated vertices from its first to its last level. -/
private theorem ranked_connector {S : Set V} {d : ℕ} (rank : S → ℕ)
    (center : Fin (d+1) ↪ S) (hc : ∀ i, rank (center i) = i.val)
    (hstep : ∀ x y : S, (G.induce S).Adj x y → rank x < rank y →
      rank y = rank x+1 ∧ ∃ j : Fin (d+1), rank y = j.val ∧ y = center j)
    (hreach : (G.induce S).Reachable (center 0) (center (Fin.last d))) :
    ∃ B : Finset V, (∀ x ∈ B, x ∈ S) ∧ (∀ i, (center i).val ∈ B) ∧
      d+1 ≤ B.card ∧ (G.induce (B : Set V)).IsTree := by
  classical
  obtain ⟨p,_,hpLen⟩ := hreach.exists_path_of_dist
  let B₀ := p.support.toFinset
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let B := B₀.map f
  have hmem (i : Fin (d+1)) : center i ∈ p.support := by
    by_cases h0 : i = 0
    · subst i
      exact p.start_mem_support
    · apply hit_rank rank center hstep p i
      · rw [hc]
        have hp : i.val ≠ 0 := fun he => h0 (Fin.ext he)
        change 0 < i.val
        omega
      · rw [hc]
        change i.val ≤ d
        omega
  have hSet (x : V) (hx : x ∈ B) : x ∈ S := by
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  have hcenter (i : Fin (d+1)) : (center i).val ∈ B :=
    mem_map.mpr ⟨center i,List.mem_toFinset.mpr (hmem i),rfl⟩
  have hcard : d+1 ≤ B.card := by
    have hsub : univ.map (center.trans f) ⊆ B := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact hcenter i
    simpa using card_le_card hsub
  have htree : ((G.induce S).induce (B₀ : Set S)).IsTree :=
    p.induce_support_isTree_of_length_eq_dist hpLen
  let g : ↥(B₀ : Set S) → ↥(B : Set V) := fun a => ⟨a.val.val,
    mem_map.mpr ⟨a.val,a.property,rfl⟩⟩
  have hgi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥(B : Set V) => x.val) he))
  have hgs : Function.Surjective g := by
    intro a
    obtain ⟨x,hx,he⟩ := mem_map.mp a.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let iso : (G.induce S).induce (B₀ : Set S) ≃g G.induce (B : Set V) :=
    ⟨Equiv.ofBijective g ⟨hgi,hgs⟩,by intro x y; rfl⟩
  exact ⟨B,hSet,hcenter,hcard,iso.isTree_iff.mp htree⟩
end

section
universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Connect consecutive centers using disjoint intermediate vertex sets.
Each intermediate set can meet only its two incident centers. -/
private theorem connector_of_ordered_blocks {d : ℕ}
    (center : Fin (d+1) ↪ V) (block : Fin d → Set V)
    (havoid : ∀ i j, center i ∉ block j)
    (hdis : ∀ i j, i ≠ j → Disjoint (block i) (block j))
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ block i, ∀ y ∈ block j, ¬ G.Adj x y)
    (hclose : ∀ i j, G.Adj (center i) (center j) →
      i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hincident : ∀ i j, ∀ x ∈ block j, G.Adj (center i) x →
      i.val = j.val ∨ i.val = j.val+1)
    (hconnect : ∀ j : Fin d, G.Adj (center j.castSucc) (center j.succ) ∨
      ((G.induce (block j)).Connected ∧
        (∃ x ∈ block j, G.Adj (center j.castSucc) x) ∧
        (∃ x ∈ block j, G.Adj (center j.succ) x))) :
    ∃ B : Finset V, (∀ x ∈ B, (∃ i, x = center i) ∨ (∃ j, x ∈ block j)) ∧
      (∀ i, center i ∈ B) ∧ d+1 ≤ B.card ∧
      (G.induce (B : Set V)).IsTree := by
  classical
  let S : Set V := {x | (∃ i, x = center i) ∨ (∃ j, x ∈ block j)}
  let c : Fin (d+1) ↪ S :=
    ⟨fun i => ⟨center i,Or.inl ⟨i,rfl⟩⟩, fun i j he => center.injective (congrArg Subtype.val he)⟩
  let index (x : V) (n : ℕ) :=
    (∃ i : Fin (d+1), x = center i ∧ n = i.val) ∨
    (∃ j : Fin d, x ∈ block j ∧ n = j.val)
  have hex (x : S) : ∃ n, index x.val n := by
    rcases x.property with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact ⟨i.val,Or.inl ⟨i,hi,rfl⟩⟩
    · exact ⟨j.val,Or.inr ⟨j,hj,rfl⟩⟩
  have huniq {x : V} {n m : ℕ} (hn : index x n) (hm : index x m) : n = m := by
    rcases hn with ⟨i,rfl,rfl⟩ | ⟨i,hi,rfl⟩
    · rcases hm with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · rw [center.injective hj]
      · exact False.elim (havoid i j hj)
    · rcases hm with ⟨j,rfl,rfl⟩ | ⟨j,hj,rfl⟩
      · exact False.elim (havoid j i hi)
      · by_cases he : i = j
        · rw [he]
        · exact False.elim (Set.disjoint_left.mp (hdis i j he) hi hj)
  let rank (x : S) : ℕ := (hex x).choose
  have hindex (x : S) : index x.val (rank x) := (hex x).choose_spec
  have hc (i : Fin (d+1)) : rank (c i) = i.val :=
    huniq (hindex (c i)) (Or.inl ⟨i,rfl,rfl⟩)
  have hs x y (he : (G.induce S).Adj x y) (hlt : rank x < rank y) :
      rank y = rank x+1 ∧ ∃ i : Fin (d+1), rank y = i.val ∧ y = c i := by
    have he' : G.Adj x.val y.val := he
    rcases hindex x with ⟨i,hi,hir⟩ | ⟨i,hi,hir⟩ <;>
      rcases hindex y with ⟨j,hj,hjr⟩ | ⟨j,hj,hjr⟩
    · have hh := hclose i j (hi ▸ hj ▸ he')
      exact ⟨by omega, j,hjr,Subtype.ext hj⟩
    · have hh := hincident i j y.val hj (hi ▸ he')
      omega
    · have hh := hincident j i x.val hi (hj ▸ he'.symm)
      exact ⟨by omega, j,hjr,Subtype.ext hj⟩
    · have hne : i ≠ j := by
        intro heq
        subst j
        omega
      exact False.elim (hcross i j hne x.val hi y.val hj he')
  have hreachStep (j : Fin d) : (G.induce S).Reachable (c j.castSucc) (c j.succ) := by
    rcases hconnect j with he | ⟨hj,⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩
    · exact (show (G.induce S).Adj (c j.castSucc) (c j.succ) from he).reachable
    · let e : G.induce (block j) →g G.induce S :=
        ⟨fun x => ⟨x.val,Or.inr ⟨j,x.property⟩⟩, fun h => h⟩
      have hr := (hj ⟨a,ha⟩ ⟨b,hb⟩).map e
      have hae : (G.induce S).Adj (c j.castSucc) (e ⟨a,ha⟩) := hea
      have hbe : (G.induce S).Adj (c j.succ) (e ⟨b,hb⟩) := heb
      exact hae.reachable.trans (hr.trans hbe.symm.reachable)
  have huu (i : Fin (d+1)) : (G.induce S).Reachable (c 0) (c i) := by
    induction i using Fin.induction with
    | zero => exact ⟨Walk.nil⟩
    | succ i ih => exact ih.trans (hreachStep i)
  exact ranked_connector rank c hc hs (huu (Fin.last d))


/-- The centers and blocks in a closed interval of an ordered connector
contain an induced tree through all interval centers. -/
private theorem connector_of_ordered_interval {d : ℕ}
    (center : Fin (d+1) ↪ V) (block : Fin d → Set V)
    (havoid : ∀ i j, center i ∉ block j)
    (hdis : ∀ i j, i ≠ j → Disjoint (block i) (block j))
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ block i, ∀ y ∈ block j, ¬ G.Adj x y)
    (hclose : ∀ i j, G.Adj (center i) (center j) →
      i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hincident : ∀ i j, ∀ x ∈ block j, G.Adj (center i) x →
      i.val = j.val ∨ i.val = j.val+1)
    (hconnect : ∀ j : Fin d, G.Adj (center j.castSucc) (center j.succ) ∨
      ((G.induce (block j)).Connected ∧
        (∃ x ∈ block j, G.Adj (center j.castSucc) x) ∧
        (∃ x ∈ block j, G.Adj (center j.succ) x)))
    (l n : ℕ) (hlt : l+n ≤ d) :
    ∃ B : Finset V,
      (∀ x ∈ B, (∃ i, l ≤ i.val ∧ i.val ≤ l+n ∧ x = center i) ∨
        (∃ j, l ≤ j.val ∧ j.val < l+n ∧ x ∈ block j)) ∧
      (∀ i, l ≤ i.val → i.val ≤ l+n → center i ∈ B) ∧
      n+1 ≤ B.card ∧ (G.induce (B : Set V)).IsTree := by
  let ci (i : Fin (n+1)) : Fin (d+1) := ⟨l+i.val, by have hi := i.isLt; omega⟩
  let bi (j : Fin n) : Fin d := ⟨l+j.val, by have hj := j.isLt; omega⟩
  let c : Fin (n+1) ↪ V :=
    ⟨fun i => center (ci i),fun i j he => Fin.ext (by
      have h := Fin.ext_iff.mp (center.injective he)
      change l+i.val = l+j.val at h
      omega)⟩
  let b (j : Fin n) := block (bi j)
  have hinjb : Function.Injective bi := by
    intro i j he
    apply Fin.ext
    have h := Fin.ext_iff.mp he
    change l+i.val = l+j.val at h
    omega
  have hc j : (bi j).castSucc = ci (Fin.castSucc j) := Fin.ext rfl
  have hs j : (bi j).succ = ci (Fin.succ j) := Fin.ext (by simp [ci,bi,Nat.add_assoc])
  have hbnd i j (he : G.Adj (c i) (c j)) :
      i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by
    have h := hclose (ci i) (ci j) he
    change l+i.val ≤ l+j.val+1 ∧ l+j.val ≤ l+i.val+1 at h
    omega
  have hinc i j x (hm : x ∈ b j) (he : G.Adj (c i) x) :
      i.val = j.val ∨ i.val = j.val+1 := by
    have h := hincident (ci i) (bi j) x hm he
    change l+i.val = l+j.val ∨ l+i.val = l+j.val+1 at h
    omega
  have hcon (j : Fin n) : G.Adj (c j.castSucc) (c j.succ) ∨
      ((G.induce (b j)).Connected ∧
        (∃ x ∈ b j, G.Adj (c j.castSucc) x) ∧
        (∃ x ∈ b j, G.Adj (c j.succ) x)) := by
    have h := hconnect (bi j)
    rw [hc,hs] at h
    exact h
  obtain ⟨B,hB,hcent,hcard,htree⟩ := connector_of_ordered_blocks c b
    (fun i j => havoid (ci i) (bi j))
    (fun i j he => hdis (bi i) (bi j) (fun hh => he (hinjb hh)))
    (fun i j he => hcross (bi i) (bi j) (fun hh => he (hinjb hh)))
    hbnd hinc hcon
  refine ⟨B,?_,?_,hcard,htree⟩
  · intro x hx
    rcases hB x hx with ⟨i,hi⟩ | ⟨j,hj⟩
    · have he := i.isLt
      exact Or.inl ⟨ci i, by change l ≤ l+i.val; omega,
        by change l+i.val ≤ l+n; omega, hi⟩
    · have he := j.isLt
      exact Or.inr ⟨bi j, by change l ≤ l+j.val; omega,
        by change l+j.val < l+n; omega, hj⟩
  · intro i hl hr
    let j : Fin (n+1) := ⟨i.val-l,by omega⟩
    have he : ci j = i := Fin.ext (by change l+(i.val-l) = i.val; omega)
    simpa only [show c j = center (ci j) from rfl,he] using hcent j
end

section
/-- Choose the larger of keeping a center with its private leaves, and
replacing it with leaves from its overlap with the neighboring center. -/
private def endpointKeeps {C : Type*} [DecidableEq C] (R N : Finset C) : Bool :=
  decide ((R ∩ N).card ≤ (R \ N).card + 1)

/-- The leaves chosen at one endpoint. -/
private def endpointPool {C : Type*} [DecidableEq C] (R N : Finset C) : Finset C :=
  if endpointKeeps R N then R \ N else R ∩ N

/-- The number of vertices lost from the core when making the choice. -/
private def endpointDrop {C : Type*} [DecidableEq C] (R N : Finset C) : ℕ :=
  if endpointKeeps R N then 0 else 1

private theorem endpoint_pool_subset {C : Type*} [DecidableEq C] (R N : Finset C) :
    endpointPool R N ⊆ R := by
  unfold endpointPool
  split
  · exact sdiff_subset
  · exact inter_subset_left

/-- The endpoint choice retains at least half the endpoint row and center,
with a rounding gain when that total is odd. -/
private theorem endpoint_pool_gain {C : Type*} [DecidableEq C] (R N : Finset C) :
    R.card + 1 + 2 * endpointDrop R N ≤ 2 * (endpointPool R N).card + 2 := by
  have h := card_sdiff_add_card_inter R N
  simp only [endpointPool,endpointDrop,endpointKeeps,decide_eq_true_eq]
  split <;> omega
end

section
open SimpleGraph Finset
variable {V I : Type*} {G : SimpleGraph V}

/-- On a chordless sequence of separator vertices, choose one bridging component
for each pair which is not an edge. Distinct bridges are separated, and the only
separator vertices with neighbors in a bridge are its two incident centers. -/
private theorem chosen_bridging_blocks {d : ℕ} (c : Fin (d+1) ↪ V) (C : I → Set V)
    (R : Fin (d+1) → Finset I)
    (touch : ∀ i k, k ∈ R i ↔ ∃ x ∈ C k, G.Adj (c i) x)
    (outside : ∀ i k, c i ∉ C k)
    (separate : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (conn : ∀ k, (G.induce (C k)).Connected)
    (consec : ∀ j : Fin d, G.Adj (c j.castSucc) (c j.succ) ∨
      ∃ k, k ∈ R j.castSucc ∧ k ∈ R j.succ)
    (near : ∀ i j k, k ∈ R i → k ∈ R j →
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) :
    ∃ B : Fin d → Set V,
      (∀ i j, c i ∉ B j) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y) ∧
      (∀ i j, ∀ x ∈ B j, G.Adj (c i) x → i.val = j.val ∨ i.val = j.val+1) ∧
      (∀ j : Fin d, G.Adj (c j.castSucc) (c j.succ) ∨
        ((G.induce (B j)).Connected ∧ (∃ x ∈ B j, G.Adj (c j.castSucc) x) ∧
         (∃ x ∈ B j, G.Adj (c j.succ) x))) ∧
      (∀ j x, x ∈ B j → ∃ k, x ∈ C k ∧ k ∈ R j.castSucc ∧ k ∈ R j.succ) := by
  classical
  have hex (j : Fin d) : ∃ S : Set V,
      (S = ∅ ∧ G.Adj (c j.castSucc) (c j.succ)) ∨
        ∃ k, S = C k ∧ k ∈ R j.castSucc ∧ k ∈ R j.succ := by
    rcases consec j with e | ⟨k,h1,h2⟩
    · exact ⟨∅,Or.inl ⟨rfl,e⟩⟩
    · exact ⟨C k,Or.inr ⟨k,rfl,h1,h2⟩⟩
  choose B hB using hex
  have spec j x (hx : x ∈ B j) : ∃ k, x ∈ C k ∧ k ∈ R j.castSucc ∧ k ∈ R j.succ := by
    rcases hB j with ⟨h,_⟩ | ⟨k,h,h1,h2⟩
    · simp [h] at hx
    · exact ⟨k,h ▸ hx,h1,h2⟩
  have apart {i j : Fin d} (hne : i ≠ j) {x y : V} (hx : x ∈ B i) (hy : y ∈ B j) :
      x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨k,hx,k1,k2⟩ := spec _ _ hx
    obtain ⟨l,hy,l1,l2⟩ := spec _ _ hy
    apply separate k l _ x hx y hy
    rintro rfl
    have h := near _ _ k k1 l2
    have h' := near _ _ k l1 k2
    simp only [Fin.val_castSucc,Fin.val_succ] at h h'
    exact hne (Fin.ext (by omega))
  refine ⟨B,?_,?_,?_,?_,?_,spec⟩
  · intro i j hx
    obtain ⟨k,hk,_⟩ := spec _ _ hx
    exact outside _ _ hk
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hx hy => (apart hij hx hy).1 rfl)
  · intro i j hij x hx y hy
    exact (apart hij hx hy).2
  · intro i j x hx hadj
    obtain ⟨k,hk,h1,h2⟩ := spec _ _ hx
    have h' := (touch i k).mpr ⟨x,hk,hadj⟩
    have c1 := near _ _ _ h' h1
    have c2 := near _ _ _ h' h2
    simp only [Fin.val_castSucc,Fin.val_succ] at c1 c2
    omega
  · intro j
    rcases hB j with ⟨_,e⟩ | ⟨k,e,h1,h2⟩
    · exact Or.inl e
    · rw [e]
      exact Or.inr ⟨conn k,(touch _ k).mp h1,(touch _ k).mp h2⟩
end

section
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {ι : Type*} [DecidableEq ι]

omit [Fintype V] [DecidableEq ι] in
private theorem choose_component_leaves (C : ι → Set V) (J : Finset ι) (u : V)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (hJ : ∀ i ∈ J, ∃ x ∈ C i, G.Adj x u) :
    ∃ S : Finset V, S.card = J.card ∧ G.IsIndepSet (S : Set V) ∧
      ∀ x ∈ S, G.Adj x u ∧ ∃ i ∈ J, x ∈ C i := by
  classical
  let pick (i : J) : V := Classical.choose (hJ i i.property)
  have hmem (i : J) : pick i ∈ C i := (Classical.choose_spec (hJ i i.property)).1
  have hadj (i : J) : G.Adj (pick i) u := (Classical.choose_spec (hJ i i.property)).2
  have hinj : Function.Injective pick := by
    intro i j h
    apply Subtype.ext
    by_contra hne
    exact (hsep i j hne (pick i) (hmem i) (pick j) (hmem j)).1 h
  let S := J.attach.image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_attach]
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hij : (i : ι) ≠ j := fun h => hxy (congrArg pick (Subtype.ext h))
    exact (hsep i j hij _ (hmem i) _ (hmem j)).2
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨hadj i, i, i.property, hmem i⟩

/-- Attach one leaf from each of two disjoint pools of components to the designated
vertices of a core induced tree. The two designated vertices may coincide. -/
private theorem component_leaf_pools_bound (B : Finset V) (C : ι → Set V) (J₁ J₂ : Finset ι)
    (u v : V) (hB : (G.induce (B : Set V)).IsTree) (hu : u ∈ B) (hv : v ∈ B)
    (hJ : Disjoint J₁ J₂)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (hdis : ∀ i ∈ J₁ ∪ J₂, Disjoint (C i) (B : Set V))
    (h₁ : ∀ i ∈ J₁, ∃ x ∈ C i, G.Adj x u)
    (h₂ : ∀ i ∈ J₂, ∃ x ∈ C i, G.Adj x v)
    (honly₁ : ∀ i ∈ J₁, ∀ x ∈ C i, ∀ y ∈ B, G.Adj x y → y = u)
    (honly₂ : ∀ i ∈ J₂, ∀ x ∈ C i, ∀ y ∈ B, G.Adj x y → y = v) :
    B.card + J₁.card + J₂.card ≤ largestInducedTreeSize G := by
  obtain ⟨S, hSc, hSind, hSmem⟩ := choose_component_leaves C J₁ u hsep h₁
  obtain ⟨T, hTc, hTind, hTmem⟩ := choose_component_leaves C J₂ v hsep h₂
  have hSB : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hxi⟩ := (hSmem x hx).2
    exact Set.disjoint_left.mp (hdis i (mem_union.mpr (Or.inl hi))) hxi hb
  have hTB : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hxi⟩ := (hTmem x hx).2
    exact Set.disjoint_left.mp (hdis i (mem_union.mpr (Or.inr hi))) hxi hb
  have hST (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨i, hi, hxi⟩ := (hSmem x hx).2
    obtain ⟨j, hj, hyj⟩ := (hTmem y hy).2
    have hij : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hJ hi hj
    exact hsep i j hij x hxi y hyj
  rw [← hSc, ← hTc]
  apply leaf_sets_on_induced_tree B S T u v hB hu hv hSB hTB hSind hTind hST
    (fun x hx => (hSmem x hx).1) (fun y hy => (hTmem y hy).1)
  · intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := (hSmem x hx).2
    exact honly₁ i hi x hxi y hy hxy
  · intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := (hTmem x hx).2
    exact honly₂ i hi x hxi y hy hxy
end

section
open Finset SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq I] {G : SimpleGraph V}

/-- A sequence whose nonconsecutive centers neither see each other nor meet
the same component forces a large induced tree. At either end, the tree uses
either the endpoint and its private leaves or leaves from the shared components. -/
private theorem large_tree_of_distant_rows {d : ℕ} (hd : 2 ≤ d)
    (c : Fin (d+1) ↪ V) (C : I → Set V) (R : Fin (d+1) → Finset I)
    (touch : ∀ i k, k ∈ R i ↔ ∃ x ∈ C k, G.Adj (c i) x)
    (outside : ∀ i k, c i ∉ C k)
    (separate : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y)
    (conn : ∀ k, (G.induce (C k)).Connected)
    (consec : ∀ j : Fin d, G.Adj (c j.castSucc) (c j.succ) ∨
      ∃ k, k ∈ R j.castSucc ∧ k ∈ R j.succ)
    (close : ∀ i j, G.Adj (c i) (c j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (near : ∀ i j k, k ∈ R i → k ∈ R j → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) :
    2*d + (R 0).card + (R (Fin.last d)).card ≤ 2 * largestInducedTreeSize G := by
  classical
  let a : Fin (d+1) := 0
  let b : Fin (d+1) := ⟨1,by omega⟩
  let y : Fin (d+1) := ⟨d-1,by omega⟩
  let z : Fin (d+1) := Fin.last d
  let JL := endpointPool (R a) (R b)
  let JR := endpointPool (R z) (R y)
  let l := endpointDrop (R a) (R b)
  let r := endpointDrop (R z) (R y)
  let n := d-l-r
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hy : y.val = d-1 := rfl
  have hz : z.val = d := rfl
  have hl (hk : endpointKeeps (R a) (R b) = true) : l = 0 := by simp [l,endpointDrop,hk]
  have hl' (hk : endpointKeeps (R a) (R b) = false) : l = 1 := by simp [l,endpointDrop,hk]
  have hr (hk : endpointKeeps (R z) (R y) = true) : r = 0 := by simp [r,endpointDrop,hk]
  have hr' (hk : endpointKeeps (R z) (R y) = false) : r = 1 := by simp [r,endpointDrop,hk]
  have hlb : l ≤ 1 := by cases h : endpointKeeps (R a) (R b) <;> simp [l,endpointDrop,h]
  have hrb : r ≤ 1 := by cases h : endpointKeeps (R z) (R y) <;> simp [r,endpointDrop,h]
  have hend : l+n = d-r := by dsimp [n]; omega
  let eL : Fin (d+1) := ⟨l,by omega⟩
  let eR : Fin (d+1) := ⟨d-r,by omega⟩
  have heL : eL.val = l := rfl
  have heR : eR.val = d-r := rfl
  have hLsub : JL ⊆ R a := endpoint_pool_subset _ _
  have hRsub : JR ⊆ R z := endpoint_pool_subset _ _
  have hJustL i k (hk : k ∈ JL) (hm : k ∈ R i) (hi : l ≤ i.val) :
      i = eL := by
    have h := near a i k (hLsub hk) hm
    apply Fin.ext
    rw [heL]
    cases hK : endpointKeeps (R a) (R b)
    · have := hl' hK
      omega
    · have hh : k ∉ R b := (mem_sdiff.mp (by simpa [JL,endpointPool,hK] using hk)).2
      have hne : i.val ≠ 1 := fun he => hh (Fin.ext (he.trans hb.symm) ▸ hm)
      have := hl hK
      omega
  have hJustR i k (hk : k ∈ JR) (hm : k ∈ R i) (hi : i.val ≤ l+n) :
      i = eR := by
    have h := near z i k (hRsub hk) hm
    apply Fin.ext
    rw [heR]
    cases hK : endpointKeeps (R z) (R y)
    · have := hr' hK
      omega
    · have hh : k ∉ R y := (mem_sdiff.mp (by simpa [JR,endpointPool,hK] using hk)).2
      have hne : i.val ≠ d-1 := fun he => hh (Fin.ext (he.trans hy.symm) ▸ hm)
      have := hr hK
      omega
  have hMeetL k (hk : k ∈ JL) : k ∈ R eL := by
    cases hK : endpointKeeps (R a) (R b)
    · have he : eL = b := Fin.ext (by rw [heL,hl' hK,hb])
      rw [he]
      exact (mem_inter.mp (by simpa [JL,endpointPool,hK] using hk)).2
    · have he : eL = a := Fin.ext (by rw [heL,hl hK,ha])
      rw [he]
      exact hLsub hk
  have hMeetR k (hk : k ∈ JR) : k ∈ R eR := by
    cases hK : endpointKeeps (R z) (R y)
    · have he : eR = y := Fin.ext (by rw [heR,hr' hK,hy])
      rw [he]
      exact (mem_inter.mp (by simpa [JR,endpointPool,hK] using hk)).2
    · have he : eR = z := Fin.ext (by rw [heR,hr hK,hz,Nat.sub_zero])
      rw [he]
      exact hRsub hk
  obtain ⟨B,hav,hdis,hcross,hinc,hcon,hBspec⟩ :=
    chosen_bridging_blocks c C R touch outside separate conn consec near
  obtain ⟨D,hD,hDcent,hDcard,hDtree⟩ :=
    connector_of_ordered_interval c B hav hdis hcross close hinc hcon l n (by omega)
  have hleft : c eL ∈ D := hDcent eL (by rw [heL]) (by rw [heL]; omega)
  have hright : c eR ∈ D := hDcent eR (by omega) (by rw [heR,hend])
  have hpool : Disjoint JL JR := by
    apply Finset.disjoint_left.mpr
    intro k hL hR
    have hh := near a z k (hLsub hL) (hRsub hR)
    omega
  have hblock (k : I) (hk : k ∈ JL ∨ k ∈ JR) (j : Fin d)
      (hlj : l ≤ j.val) (hrj : j.val < l+n)
      {x : V} (hx : x ∈ C k) {w : V} (hw : w ∈ B j) : x ≠ w ∧ ¬ G.Adj x w := by
    obtain ⟨t,ht,htL,htR⟩ := hBspec j w hw
    refine separate k t ?_ x hx w ht
    rintro rfl
    rcases hk with hk | hk
    · have e1 := congrArg Fin.val (hJustL _ _ hk htL (by simpa using hlj))
      have e2 := congrArg Fin.val (hJustL _ _ hk htR (by simp; omega))
      simp only [Fin.val_castSucc,Fin.val_succ] at e1 e2
      omega
    · have e1 := congrArg Fin.val (hJustR _ _ hk htL (by simp; omega))
      have e2 := congrArg Fin.val (hJustR _ _ hk htR (by simp; omega))
      simp only [Fin.val_castSucc,Fin.val_succ] at e1 e2
      omega
  have hOutside k (hk : k ∈ JL ∪ JR) : Disjoint (C k) (D : Set V) := by
    apply Set.disjoint_left.mpr
    intro x hx hxD
    rcases hD x hxD with ⟨i,_,_,rfl⟩ | ⟨j,hj,hj',hxB⟩
    · exact outside i k hx
    · exact (hblock k (mem_union.mp hk) j hj hj' hx hxB).1 rfl
  have hOnlyL k (hk : k ∈ JL) x (hx : x ∈ C k) w (hw : w ∈ D) (he : G.Adj x w) :
      w = c eL := by
    rcases hD w hw with ⟨i,hi,_,rfl⟩ | ⟨j,hj,hj',hwB⟩
    · rw [hJustL i k hk ((touch i k).mpr ⟨x,hx,he.symm⟩) hi]
    · exact False.elim ((hblock k (Or.inl hk) j hj hj' hx hwB).2 he)
  have hOnlyR k (hk : k ∈ JR) x (hx : x ∈ C k) w (hw : w ∈ D) (he : G.Adj x w) :
      w = c eR := by
    rcases hD w hw with ⟨i,_,hi,rfl⟩ | ⟨j,hj,hj',hwB⟩
    · rw [hJustR i k hk ((touch i k).mpr ⟨x,hx,he.symm⟩) hi]
    · exact False.elim ((hblock k (Or.inr hk) j hj hj' hx hwB).2 he)
  have ht := component_leaf_pools_bound D C JL JR (c eL) (c eR) hDtree
    hleft hright hpool separate hOutside (fun k hk => by
      obtain ⟨x,hx,he⟩ := (touch _ _).mp (hMeetL k hk)
      exact ⟨x,hx,he.symm⟩)
    (fun k hk => by
      obtain ⟨x,hx,he⟩ := (touch _ _).mp (hMeetR k hk)
      exact ⟨x,hx,he.symm⟩) hOnlyL hOnlyR
  have hGainL := endpoint_pool_gain (R a) (R b)
  have hGainR := endpoint_pool_gain (R z) (R y)
  change (R a).card + 1 + 2*l ≤ 2*JL.card + 2 at hGainL
  change (R z).card + 1 + 2*r ≤ 2*JR.card + 2 at hGainR
  change 2*d + (R a).card + (R z).card ≤ _
  omega
end

section
open SimpleGraph Finset

/-- A geodesic can be indexed by an embedding, with edges exactly at
consecutive indices. -/
private theorem shortest_indexed_connector {U : Type*} {K : SimpleGraph U} {a b : U}
    (hr : K.Reachable a b) :
    ∃ d, ∃ center : Fin (d + 1) ↪ U, d = K.dist a b ∧
      center 0 = a ∧ center (Fin.last d) = b ∧
      (∀ i : Fin d, K.Adj (center i.castSucc) (center i.succ)) ∧
      (∀ i j : Fin (d+1), i.val + 1 < j.val → ¬ K.Adj (center i) (center j)) := by
  obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
  let d := p.length
  have hdist (i : Fin (d + 1)) : K.dist a (p.getVert i.val) = i.val := by
    have hsub := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i.val)
    have hi : i.val ≤ p.length := Nat.le_of_lt_succ i.isLt
    simpa [Walk.take_length, min_eq_left hi] using hsub.symm
  let center : Fin (d+1) ↪ U := ⟨fun i => p.getVert i.val, by
    intro i j he
    apply Fin.ext
    exact (hdist i).symm.trans <| (congrArg (K.dist a) he).trans (hdist j)⟩
  refine ⟨d, center, hp, ?_, ?_, ?_, ?_⟩
  · exact p.getVert_zero
  · exact p.getVert_length
  · intro i
    exact p.adj_getVert_succ i.isLt
  · intro i j hij he
    have hstep := he.diff_dist_adj (u := a)
    change K.Adj (p.getVert i.val) (p.getVert j.val) at he
    change K.dist a (p.getVert j.val) = K.dist a (p.getVert i.val) ∨
      K.dist a (p.getVert j.val) = K.dist a (p.getVert i.val) + 1 ∨
      K.dist a (p.getVert j.val) = K.dist a (p.getVert i.val) - 1 at hstep
    rw [hdist j, hdist i] at hstep
    omega

/-- Two reachable vertices with no edge and no common neighbor have a
geodesic of length at least three. -/
private theorem connector_dist_ge_three {U : Type*} {K : SimpleGraph U} {a b : U}
    (hr : K.Reachable a b) (hne : a ≠ b) (hn : ¬ K.Adj a b)
    (hcommon : ∀ x, ¬ (K.Adj a x ∧ K.Adj x b)) : 3 ≤ K.dist a b := by
  by_contra! h
  rcases (show K.dist a b = 0 ∨ K.dist a b = 1 ∨ K.dist a b = 2 by omega) with hz | ho | ht
  · exact hne (hr.dist_eq_zero_iff.mp hz)
  · exact hn (dist_eq_one_iff_adj.mp ho)
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hlen : p.length = 2 := hp.trans ht
    have ha := p.adj_getVert_succ (i := 0) (by omega)
    have hb := p.adj_getVert_succ (i := 1) (by omega)
    have he := p.getVert_length
    rw [hlen] at he
    exact hcommon (p.getVert 1) ⟨by simpa using ha, by simpa [he] using hb⟩

/-- Distinct separator rows are compatible if their vertices are adjacent
or the rows name a common outside component. -/
private def separatorCompatibility {U C : Type*} [DecidableEq C]
    (K : SimpleGraph U) (R : U → Finset C) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (K.Adj u v ∨ (R u ∩ R v).Nonempty)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with he | hi
    · exact Or.inl he.symm
    · exact Or.inr (by simpa only [inter_comm] using hi)⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

@[simp]
private theorem separatorCompatibility_adj {U C : Type*} [DecidableEq C]
    (K : SimpleGraph U) (R : U → Finset C) (u v : U) :
    (separatorCompatibility K R).Adj u v ↔
      u ≠ v ∧ (K.Adj u v ∨ (R u ∩ R v).Nonempty) := Iff.rfl

/-- Nonconsecutive centers in a shortest compatibility path have no edge
and no common component label. -/
private theorem separator_shortest_connector {U C : Type*} [DecidableEq C]
    (K : SimpleGraph U) (R : U → Finset C) {a b : U}
    (hr : (separatorCompatibility K R).Reachable a b) :
    ∃ d, ∃ center : Fin (d+1) ↪ U, d = (separatorCompatibility K R).dist a b ∧
      center 0 = a ∧ center (Fin.last d) = b ∧
      (∀ i : Fin d, K.Adj (center i.castSucc) (center i.succ) ∨
        (R (center i.castSucc) ∩ R (center i.succ)).Nonempty) ∧
      (∀ i j : Fin (d+1), i.val + 1 < j.val →
        ¬ K.Adj (center i) (center j) ∧ Disjoint (R (center i)) (R (center j))) := by
  obtain ⟨d, center, hd, ha, hb, hstep, hno⟩ := shortest_indexed_connector hr
  refine ⟨d,center,hd,ha,hb,fun i => (hstep i).2, ?_⟩
  intro i j hij
  have hne : center i ≠ center j := fun h => by
    have hv : i.val = j.val := congrArg Fin.val (center.injective h)
    omega
  refine ⟨fun h => hno i j hij ⟨hne,Or.inl h⟩, ?_⟩
  apply Finset.disjoint_left.mpr
  intro c hc h'c
  exact hno i j hij ⟨hne,Or.inr ⟨c, Finset.mem_inter.mpr ⟨hc,h'c⟩⟩⟩
end

section
open SimpleGraph Finset

universe u

/-- Data extracted from a shortest compatibility connector between disjoint
full and almost-full separator rows. The outside sets are the actual
components of the graph left after deletion. -/
private structure DistantRowConnector {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) {I : Type u} [Fintype I] [DecidableEq I]
    (C : I → Set V) (R : U → Finset I) (d : ℕ) (center : Fin (d+1) ↪ U) : Prop where
  component_nonempty : ∀ i, (C i).Nonempty
  component_outside : ∀ i x, x ∈ C i → x ∉ U
  component_cover : ∀ x ∉ U, ∃ i, x ∈ C i
  component_separated : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j →
    x ≠ y ∧ ¬ G.Adj x y
  component_connected : ∀ i, (G.induce (C i)).Connected
  touches : ∀ u i, i ∈ R u ↔ ∃ x ∈ C i, G.Adj u.val x
  column_bound : ∀ i, vertexConnectivity G ≤ (univ.filter fun u : U => i ∈ R u).card
  row_bound : ∀ u, (R u).card ≤ vertexConnectivity G + 1
  difference_bound : ∀ u v : U, u ≠ v →
    (G.Adj u.val v.val ∨ (R u ∩ R v).Nonempty) →
    ((R u \ R v) ∪ (R v \ R u)).card ≤ vertexConnectivity G
  length_bound : 3 ≤ d
  first_full : (R (center 0)).card = vertexConnectivity G + 1
  last_near_full : vertexConnectivity G ≤ (R (center (Fin.last d))).card
  endpoints_disjoint : Disjoint (R (center 0)) (R (center (Fin.last d)))
  consecutive : ∀ i : Fin d, G.Adj (center i.castSucc).val (center i.succ).val ∨
    (R (center i.castSucc) ∩ R (center i.succ)).Nonempty
  separated_centers : ∀ i j : Fin (d+1), i.val + 1 < j.val →
    ¬ G.Adj (center i).val (center j).val ∧ Disjoint (R (center i)) (R (center j))

private theorem compatible_size_bound {U I : Type*} [DecidableEq I]
    (R : U → Finset I) (K : SimpleGraph U) (k : ℕ)
    (hdist : ∀ u v, u ≠ v → (K.Adj u v ∨ (R u ∩ R v).Nonempty) →
      ((R u \ R v) ∪ (R v \ R u)).card ≤ k)
    {a b : U} (h : (separatorCompatibility K R).Adj a b) :
    (R a).card + (R b).card ≤ k + 2 * (R a ∩ R b).card := by
  have hb := hdist a b h.1 h.2
  have hdis : Disjoint (R a \ R b) (R b \ R a) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  rw [card_union_of_disjoint hdis] at hb
  have ha := card_sdiff_add_card_inter (R a) (R b)
  have hc := card_sdiff_add_card_inter (R b) (R a)
  rw [inter_comm (R b)] at hc
  omega

/-- Disjoint rows whose total size exceeds 2k have no compatibility edge
and no common compatibility neighbor. -/
private theorem distant_rows_of_disjoint_large_sets {U I : Type*} [DecidableEq I]
    (R : U → Finset I) (K : SimpleGraph U) (k : ℕ)
    (hdist : ∀ u v, u ≠ v → (K.Adj u v ∨ (R u ∩ R v).Nonempty) →
      ((R u \ R v) ∪ (R v \ R u)).card ≤ k)
    {a b : U} (hdisj : Disjoint (R a) (R b)) (hlarge : 2*k < (R a).card + (R b).card) :
    a ≠ b ∧ ¬ (separatorCompatibility K R).Adj a b ∧
      ∀ w, ¬ ((separatorCompatibility K R).Adj a w ∧
        (separatorCompatibility K R).Adj w b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst b
    have hz : R a = ∅ := disjoint_self.mp hdisj
    simp [hz] at hlarge
  · intro he
    have hb := compatible_size_bound R K k hdist he
    have hz : R a ∩ R b = ∅ := disjoint_iff_inter_eq_empty.mp hdisj
    simp only [hz, card_empty, mul_zero, add_zero] at hb
    omega
  · intro w he
    have hl := compatible_size_bound R K k hdist he.1
    have hr := compatible_size_bound R K k hdist he.2
    have hlt : (R w).card < (R a ∩ R w).card + (R w ∩ R b).card := by omega
    obtain ⟨x,hx⟩ := inter_nonempty_of_card_lt_card_add_card inter_subset_right inter_subset_left hlt
    obtain ⟨hL,hR⟩ := mem_inter.mp hx
    exact Finset.disjoint_left.mp hdisj (mem_inter.mp hL).1 (mem_inter.mp hR).2

/-- In the ambient graph the distant-row profile gives an induced tree
with at least four more vertices than the vertex connectivity. -/
private theorem large_tree_of_distant_row_profile {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Type u} [Fintype I] [DecidableEq I] {U : Finset V}
    {C : I → Set V} {R : U → Finset I} {d : ℕ} {center : Fin (d+1) ↪ U}
    (D : DistantRowConnector G U C R d center) :
    vertexConnectivity G + 4 ≤ largestInducedTreeSize G := by
  let c : Fin (d+1) ↪ V := center.trans ⟨Subtype.val,Subtype.val_injective⟩
  let S (i : Fin (d+1)) := R (center i)
  have ht (i : Fin (d+1)) (k : I) : k ∈ S i ↔ ∃ x ∈ C k, G.Adj (c i) x :=
    D.touches (center i) k
  have ho (i : Fin (d+1)) (k : I) : c i ∉ C k := by
    intro hi
    exact D.component_outside k _ hi (center i).property
  have hc (j : Fin d) : G.Adj (c j.castSucc) (c j.succ) ∨
      ∃ k, k ∈ S j.castSucc ∧ k ∈ S j.succ := by
    rcases D.consecutive j with h | ⟨k,hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,mem_inter.mp hk⟩
  have hclose (i j : Fin (d+1)) (h : G.Adj (c i) (c j)) :
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    constructor
    · by_contra! he
      exact (D.separated_centers j i he).1 h.symm
    · by_contra! he
      exact (D.separated_centers i j he).1 h
  have hnear (i j : Fin (d+1)) (k : I) (hi : k ∈ S i) (hj : k ∈ S j) :
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    constructor
    · by_contra! he
      exact Finset.disjoint_left.mp (D.separated_centers j i he).2 hj hi
    · by_contra! he
      exact Finset.disjoint_left.mp (D.separated_centers i j he).2 hi hj
  have htree := large_tree_of_distant_rows (G := G) (by have := D.length_bound; omega)
    c C S ht ho (fun _ _ he _ hx _ hy => D.component_separated he hx hy)
    D.component_connected hc hclose hnear
  change 2*d + (R (center 0)).card + (R (center (Fin.last d))).card ≤
    2 * largestInducedTreeSize G at htree
  rw [D.first_full] at htree
  have hl := D.last_near_full
  have hd := D.length_bound
  omega

end
end Graph199
/- Intersection forcing for the incidence matrix of an independent set. -/
namespace TightRows
open Finset

private theorem area {U I : Type*} [DecidableEq I] (F : Finset U) (R : U → Finset I)
    (T : Finset I) :
    ∑ u ∈ F, (R u ∩ T).card = ∑ x ∈ T, (F.filter fun u => x ∈ R u).card := by
  classical
  have hrow (u : U) : (R u ∩ T).card = ∑ x ∈ T, if x ∈ R u then 1 else 0 := by
    rw [← sum_filter]; simp [filter_mem_eq_inter, inter_comm]
  simp_rw [hrow]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  simp

private theorem missing_low {U I : Type*} [Fintype I] [DecidableEq I]
    (F N : Finset U) (row : U → Finset I) (S : Finset I)
    {a c k l L e : ℕ} (hac : c < a) (hl : 0 < l) (hL : l ≤ L)
    (hfc : F.card = k+L+e) (hq : N.card+l < k)
    (hsize : ∀ i ∈ F, (row i).card = a+c)
    (hff : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → a ≤ (row i ∩ row j).card)
    (hnf : ∀ i ∈ N, ∀ j ∈ F, c+1 ≤ (row i ∩ row j).card)
    (hcol : ∀ x, k ≤ (F.filter fun i => x ∈ row i).card + N.card + l)
    (hbudget : ∀ T : Finset I, (∑ i ∈ F, (row i ∩ T).card) +
      (∑ i ∈ N, (row i ∩ T).card) ≤ k*T.card+e)
    (hground : a+c+S.card < Fintype.card I) (hS : S.Nonempty)
    (hmiss : ∃ j ∈ F, Disjoint (row j) S) :
    ∃ i ∈ F, ¬Disjoint (row i) S ∧ (row i ∩ S).card < c := by
  classical
  by_contra hnone
  obtain ⟨j₀, hj₀, hd₀⟩ := hmiss
  let D := F.filter fun u => Disjoint (row u) S
  let T : Finset I := univ.filter fun x => ∀ j ∈ D, x ∈ row j
  have hDF : D ⊆ F := filter_subset _ _
  have hjD : j₀ ∈ D := mem_filter.mpr ⟨hj₀, hd₀⟩
  have hsub {j} (hj : j ∈ D) : T ⊆ row j := fun x hx => (mem_filter.mp hx).2 j hj
  have hcap {i} (hi : i ∈ F) (hmeet : ¬Disjoint (row i) S) :
      c ≤ (row i ∩ S).card := by
    by_contra! hh
    exact hnone ⟨i,hi,hmeet,hh⟩
  have heq {i j} (hi : i ∈ F) (hm : ¬Disjoint (row i) S) (hj : j ∈ D) :
      (row i ∩ S).card = c ∧ row i ⊆ row j ∪ S := by
    have hd := (mem_filter.mp hj).2
    have hne : i ≠ j := by rintro rfl; exact hm hd
    have ha := hff i hi j (hDF hj) hne
    have hc := hcap hi hm
    have hsz := hsize i hi
    have hs : Disjoint (row i ∩ row j) (row i ∩ S) := hd.mono inter_subset_right inter_subset_right
    have hsu : (row i ∩ row j) ∪ (row i ∩ S) ⊆ row i := union_subset inter_subset_left inter_subset_left
    have hle := card_le_card hsu
    have hcard := card_union_of_disjoint hs
    have hids := eq_of_subset_of_card_le hsu (by omega)
    refine ⟨by omega, ?_⟩
    intro x hx
    rw [← hids] at hx
    rcases mem_union.mp hx with hh | hh
    · exact mem_union_left _ (mem_inter.mp hh).2
    · exact mem_union_right _ (mem_inter.mp hh).2
  have hleft {i} (hi : i ∈ F) (hm : ¬Disjoint (row i) S) : row i \ S ⊆ row i ∩ T := by
    intro x hx
    obtain ⟨hxi, hxs⟩ := mem_sdiff.mp hx
    refine mem_inter.mpr ⟨hxi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro j hj
    exact (mem_union.mp ((heq hi hm hj).2 hxi)).resolve_right hxs
  have hlarge {i} (hi : i ∈ F) (hm : ¬Disjoint (row i) S) : a ≤ (row i ∩ T).card := by
    have h₁ := card_le_card (hleft hi hm)
    have h₂ := card_sdiff_add_card_inter (row i) S
    have h₃ := (heq hi hm hjD).1
    have h₄ := hsize i hi
    omega
  obtain ⟨x,hx⟩ := hS
  have hxdeg := hcol x
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F.filter fun i => x ∈ row i).card by omega)
  have hm : ¬Disjoint (row i) S := fun hh => disjoint_left.mp hh (mem_filter.mp hi).2 hx
  have hTlow := (hlarge (mem_filter.mp hi).1 hm).trans (card_le_card inter_subset_right)
  have hThi := (card_le_card (hsub hjD)).trans_eq (hsize j₀ hj₀)
  let z := T.card-a
  have hz : T.card = a+z := by dsimp [z]; omega
  have hzc : z ≤ c := by omega
  have hlen : (T ∪ S).card < Fintype.card I := lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨v,hv⟩ : ∃ v, v ∉ T ∪ S := by
    by_contra! hh
    have heqU := eq_univ_of_forall hh
    rw [heqU, card_univ] at hlen
    omega
  have hvT : v ∉ T := fun hh => hv (mem_union_left _ hh)
  have hvS : v ∉ S := fun hh => hv (mem_union_right _ hh)
  have vrows : F.filter (fun j => v ∈ row j) ⊆ D := by
    intro j hj
    obtain ⟨hjF,hvj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hjF, ?_⟩
    by_contra hmeet
    exact hvT (mem_inter.mp (hleft hjF hmeet (mem_sdiff.mpr ⟨hvj,hvS⟩))).2
  have hd : k ≤ D.card+N.card+l := by
    have h₁ := card_le_card vrows
    have h₂ := hcol v
    omega
  have hnear (j) (hj : j ∈ N) : z+1 ≤ (row j ∩ T).card := by
    have hdiff := card_sdiff_add_card_inter (row j₀) T
    rw [inter_eq_right.mpr (hsub hjD)] at hdiff
    have hp := hsize j₀ hj₀
    have hin : row j ∩ row j₀ ⊆ (row j ∩ T) ∪ (row j₀ \ T) := by
      intro x hx
      by_cases hxT : x ∈ T
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxT⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxT⟩)
    have hle := (hnf j hj j₀ hj₀).trans ((card_le_card hin).trans (card_union_le _ _))
    omega
  have hFD : F.filter (fun j => j ∈ D) = D := by
    ext j
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hj => hDF hj)
  have hflows : F.card*a + D.card*z ≤ ∑ j ∈ F, (row j ∩ T).card := calc
    _ = ∑ j ∈ F, (a+(if j ∈ D then z else 0)) := by
      rw [sum_add_distrib, ← sum_filter, hFD]; simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      split_ifs with hjd
      · rw [inter_eq_right.mpr (hsub hjd),hz]
      · have hmj : ¬ Disjoint (row j) S := fun hdj => hjd (mem_filter.mpr ⟨hj,hdj⟩)
        simpa using hlarge hj hmj
  have hnlow : N.card*(z+1) ≤ ∑ j ∈ N, (row j ∩ T).card := calc
    _ = ∑ _j ∈ N, (z+1) := by simp
    _ ≤ _ := sum_le_sum hnear
  have hbound := (add_le_add hflows hnlow).trans (hbudget T)
  rw [hfc,hz] at hbound
  have hdz := Nat.mul_le_mul_right z hd
  have hlz := Nat.mul_le_mul_left l hzc
  have hlA := Nat.mul_le_mul_right a hL
  have heA := Nat.mul_le_mul_left e (show 1 ≤ a by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left hac hl
  nlinarith only [hbound,hdz,hlz,hlA,heA,hlt,Nat.zero_le N.card]

end TightRows

namespace TightClosure

/-- Even without a component-deletion assumption, (5) and (7) rule out
a single row with deficit at least k - 1. -/
private theorem deficit_bound {k f h L e : ℕ} (hk : 2 ≤ k)
    (hf : f = k+L+e) (hfixed : k*(f+h)+h+2*L ≤ k*(2*k-1)) :
    L+2 ≤ k := by
  by_contra! hlarge
  have hL : k ≤ L+1 := by omega
  have hdeg : 2*k-1 ≤ f+h := by omega
  have hmul := Nat.mul_le_mul_left k hdeg
  omega

end TightClosure
namespace TightWeighted
open Finset

/-- If every missing incidence has row weight strictly larger than its column
multiplicity times its penalty, the total column weight-to-penalty ratio
strictly exceeds the number of full rows. -/
private theorem exchange {A S : Type*} (F : Finset A) (H : Finset S)
    (missing : A → S → Prop) [DecidableRel missing] (weight penalty : S → ℚ)
    (hF : F.Nonempty) (hw : ∀ s ∈ H, 0 < weight s) (hp : ∀ s ∈ H, 0 < penalty s)
    (hne : ∀ i ∈ F, (H.filter (missing i)).Nonempty)
    (hstrict : ∀ i ∈ F, ∀ s ∈ H, missing i s →
      penalty s * ((F.filter (fun j => missing j s)).card : ℚ) <
      ∑ t ∈ H.filter (missing i), weight t) :
    (F.card : ℚ) < ∑ s ∈ H, weight s / penalty s := by
  classical
  let D (s : S) : ℚ := (F.filter fun i => missing i s).card
  let W (i : A) : ℚ := ∑ t ∈ H.filter (missing i), weight t
  let part (s : S) := weight s / (penalty s * D s)
  have hloc (i : A) (hi : i ∈ F) : 1 < ∑ s ∈ H.filter (missing i), part s := by
    obtain ⟨s, hs⟩ := hne i hi
    obtain ⟨hsh, hms⟩ := mem_filter.mp hs
    have hdpos (t : S) (ht : missing i t) : 0 < D t := by
      change (0 : ℚ) < ((F.filter fun j => missing j t).card : ℚ)
      exact_mod_cast card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, ht⟩⟩
    have hW : 0 < W i := lt_trans (mul_pos (hp s hsh) (hdpos s hms))
      (hstrict i hi s hsh hms)
    calc
      (1 : ℚ) = W i / W i := (div_self hW.ne').symm
      _ = ∑ t ∈ H.filter (missing i), weight t / W i := by
        rw [← sum_div]
      _ < _ := sum_lt_sum_of_nonempty (hne i hi) (fun t ht => by
        obtain ⟨hth, hm⟩ := mem_filter.mp ht
        exact div_lt_div_of_pos_left (hw t hth)
          (mul_pos (hp t hth) (hdpos t hm)) (hstrict i hi t hth hm))
  calc
    (F.card : ℚ) = ∑ _i ∈ F, (1 : ℚ) := by simp
    _ < ∑ i ∈ F, ∑ s ∈ H.filter (missing i), part s :=
      sum_lt_sum_of_nonempty hF hloc
    _ = ∑ s ∈ H, ∑ i ∈ F.filter (fun j => missing j s), part s := by
      simp_rw [sum_filter]
      exact sum_comm
    _ ≤ ∑ s ∈ H, weight s / penalty s := by
      apply sum_le_sum
      intro s hs
      simp only [sum_const, nsmul_eq_mul]
      change D s * (weight s / (penalty s * D s)) ≤ weight s / penalty s
      by_cases hz : D s = 0
      · simp [hz, le_of_lt (div_pos (hw s hs) (hp s hs))]
      · apply le_of_eq
        field_simp [hz, (hp s hs).ne']

end TightWeighted

/- Rowwise excess bounds for the weighted exchange in the tight leaf. -/
namespace TightWeighted
open Finset

private theorem weighted_impossible {A S : Type*} [DecidableEq A]
    (F : Finset A) (H : Finset S) (missing : A → S → Prop) [DecidableRel missing]
    (w p : S → ℚ) (extra : A → A → ℚ) (base star factor : ℚ)
    (hF : F.Nonempty) (hstar : 0 ≤ star) (hbase : star < base)
    (hw : ∀ s ∈ H, 0 < w s) (hp : ∀ s ∈ H, 0 < p s ∧ p s ≤ star)
    (hratio : ∀ s ∈ H, w s ≤ factor*p s)
    (hcount : factor * H.card ≤ F.card)
    (hnn : ∀ i ∈ F, ∀ j ∈ F.erase i, 0 ≤ extra i j)
    (hpair : ∀ i ∈ F, ∀ s ∈ H, missing i s →
      ∀ j ∈ F.erase i, missing j s → p s ≤ extra i j)
    (hbudget : ∀ i ∈ F, base + ∑ j ∈ F.erase i, extra i j ≤
      ∑ s ∈ H.filter (missing i), w s) : False := by
  classical
  have hn (i) (hi : i ∈ F) : 0 ≤ ∑ j ∈ F.erase i, extra i j :=
    sum_nonneg (hnn i hi)
  have hne (i) (hi : i ∈ F) : (H.filter (missing i)).Nonempty := by
    by_contra h
    have hh := not_nonempty_iff_eq_empty.mp h
    have hb := hbudget i hi
    rw [hh, sum_empty] at hb
    linarith [hn i hi]
  have hs (i) (hi : i ∈ F) (s) (hs : s ∈ H) (hm : missing i s) :
      p s * ((F.filter fun j => missing j s).card : ℚ) <
        ∑ t ∈ H.filter (missing i), w t := by
    let D := F.filter fun j => missing j s
    have hiD : i ∈ D := mem_filter.mpr ⟨hi,hm⟩
    have hsub : D.erase i ⊆ F.erase i := erase_subset_erase _ (filter_subset _ _)
    have hc : ((D.erase i).card : ℚ) + 1 = D.card := by
      exact_mod_cast card_erase_add_one hiD
    have hE : ((D.erase i).card : ℚ) * p s ≤ ∑ j ∈ F.erase i, extra i j := calc
      _ = ∑ _j ∈ D.erase i, p s := by simp
      _ ≤ ∑ j ∈ D.erase i, extra i j := sum_le_sum (fun j hj =>
        hpair i hi s hs hm j (hsub hj) (mem_filter.mp (mem_of_mem_erase hj)).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn i hi j hj)
    change p s * (D.card : ℚ) < _
    rw [← hc]
    nlinarith only [hE, (hp s hs).2, hbase, hbudget i hi]
  have hstrict := exchange F H missing w p hF hw (fun s h => (hp s h).1) hne hs
  have hupper : (∑ s ∈ H, w s / p s) ≤ factor * H.card := calc
    _ ≤ ∑ _s ∈ H, factor := sum_le_sum (fun s h =>
      (div_le_iff₀ (hp s h).1).mpr (hratio s h))
    _ = _ := by simp [mul_comm]
  linarith

end TightWeighted

/- Parity bounds and the two polynomial signs in the weighted incidence argument. -/
namespace TightArithmetic

/-- Integer form of the even range restriction. -/
private theorem even_range {c R l m h e : ℤ} (hc : 3 ≤ c) (hR : 1 ≤ R)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hm : m ≤ l)
    (hn : h+2*l+2*m+e ≤ 2*c+R)
    (hb : (c+1)*R+3*c-e ≤ l+c*m) :
    7 ≤ c ∧ 3*R+11 ≤ 2*c := by
  have h15 : 12*c ≤ (c+1)*(2*c-3*R-h)-(c-3)*e := by
    nlinarith [mul_nonneg (show 0 ≤ c-1 by omega) (sub_nonneg.mpr hm),
      mul_nonneg (show 0 ≤ c+1 by omega) (sub_nonneg.mpr hn)]
  have hbase : 12*c ≤ (c+1)*(2*c-3*R) := by
    nlinarith [mul_nonneg (show 0 ≤ c+1 by omega) hh, mul_nonneg (sub_nonneg.mpr hc) he]
  have hc7 : 7 ≤ c := by
    by_contra! h
    have hsmall : c ≤ 6 := by omega
    nlinarith [mul_nonneg (show 0 ≤ c by omega) (sub_nonneg.mpr hsmall),
      mul_nonneg (show 0 ≤ c+1 by omega) (sub_nonneg.mpr hR)]
  refine ⟨hc7, ?_⟩
  by_contra! h
  have hh' : 2*c-3*R ≤ 10 := by omega
  have := mul_le_mul_of_nonneg_left hh' (show 0 ≤ c+1 by omega)
  nlinarith

/-- Integer form of the odd range restriction. -/
private theorem odd_range {c R l m h e : ℤ} (hc : 3 ≤ c) (hR : 1 ≤ R)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hm : m ≤ l)
    (hn : h+2*l+3*m+e ≤ 2*c+1+R)
    (hb : (c+2)*R+5*c+2-e ≤ h+2*l+c*m) :
    12 ≤ c ∧ 2*R+10 ≤ c := by
  have h18 : 25*c+10 ≤ (c+2)*(2*c+1-4*R)-(c-3)*e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ h+2*(l-m) by omega),
      mul_nonneg (show 0 ≤ c+2 by omega) (sub_nonneg.mpr hn)]
  have hbase : 25*c+10 ≤ (c+2)*(2*c+1-4*R) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) he]
  have hc12 : 12 ≤ c := by
    by_contra! h
    have hsmall : c ≤ 11 := by omega
    nlinarith [mul_nonneg (show 0 ≤ c by omega) (sub_nonneg.mpr hsmall),
      mul_nonneg (show 0 ≤ c+2 by omega) (sub_nonneg.mpr hR)]
  refine ⟨hc12, ?_⟩
  by_contra! h
  have hh' : 2*c+1-4*R ≤ 19 := by omega
  have := mul_le_mul_of_nonneg_left hh' (show 0 ≤ c+2 by omega)
  nlinarith

private def evenP (c R : ℚ) := (6*c-8*R-2)*(2*c+(c+2)*R+3)-7*(c+1)*(2*c-2)
private def oddP (c R : ℚ) := (10*c-12*R-3)*(4*c+6+(c+3)*R)-11*(c+2)*(2*c-1)

private theorem between {p : ℚ → ℚ} {R U a : ℚ} (h₁ : 1 ≤ R) (h₂ : R ≤ U)
    (ha : 0 ≤ a) (p₁ : 0 < p 1) (p₂ : 0 < p U)
    (ident : (U-1)*p R = (U-R)*p 1 + (R-1)*p U + a*(U-1)*(R-1)*(U-R)) :
    0 < p R := by
  rcases eq_or_lt_of_le h₁ with rfl | hr
  · exact p₁
  have hU : 0 < U-1 := by linarith
  have hpos : 0 < (U-1)*p R := by
    rw [ident]
    have ht := mul_pos (sub_pos.mpr hr) p₂
    have hA := mul_nonneg (sub_nonneg.mpr h₂) p₁.le
    have hB := mul_nonneg (mul_nonneg (mul_nonneg ha hU.le) (sub_nonneg.mpr h₁))
      (sub_nonneg.mpr h₂)
    linarith
  exact (mul_pos_iff_of_pos_left hU).mp hpos

private theorem even_positive {c R : ℚ} (hc : 7 ≤ c) (hR : 1 ≤ R) (hb : 3*R+11 ≤ 2*c) :
    0 < evenP c R := by
  let U := (2*c-11)/3
  apply between (U := U) (a := 8*c+16) hR (by dsimp [U]; linarith) (by linarith)
  · rw [show evenP c 1 = 4*(c-3)*(c+3) by unfold evenP; ring]
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  · rw [show evenP c U = 4*(c+5)*(c*c+4*c-47)/9 by unfold evenP U; ring]
    have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ c by linarith)
    have hpoly : 0 < c*c+4*c-47 := by linarith
    positivity
  · unfold evenP U
    ring

private theorem odd_positive {c R : ℚ} (hc : 12 ≤ c) (hR : 1 ≤ R) (hb : 2*R+10 ≤ c) :
    0 < oddP c R := by
  let U := (c-10)/2
  apply between (U := U) (a := 12*c+36) hR (by dsimp [U]; linarith) (by linarith)
  · let x := c-12
    have hx : 0 ≤ x := sub_nonneg.mpr hc
    rw [show oddP c 1 = 28*x^2+654*x+3703 by unfold oddP x; ring]
    positivity
  · let x := c-12
    have hx : 0 ≤ x := sub_nonneg.mpr hc
    rw [show oddP c U = (4*x^3+161*x^2+2055*x+7406)/2 by unfold oddP U x; ring]
    positivity
  · unfold oddP U
    ring

/-- The positive polynomial gives the strict lower bound required by the exchange. -/
private theorem even_budget {c R C : ℚ} (hc : 7 ≤ c) (hR : 1 ≤ R) (hb : 3*R+11 ≤ 2*c)
    (hC : (c+1)*(4*c+R-1)-(2*c)^2+1
      - 7*(c+1)/(6*c-8*R-2)*(2*c-2) ≤ C) : c-R-3 < C := by
  have hd : 0 < 6*c-8*R-2 := by linarith
  have hpos := even_positive hc hR hb
  unfold evenP at hpos
  have hfrac : 7*(c+1)/(6*c-8*R-2)*(2*c-2) < 2*c+(c+2)*R+3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith only [hpos]
  nlinarith only [hfrac,hC]

private theorem odd_budget {c R C : ℚ} (hc : 12 ≤ c) (hR : 1 ≤ R) (hb : 2*R+10 ≤ c)
    (hC : (c+2)*(4*c+R+1)-(2*c+1)^2+1
      - 11*(c+2)/(10*c-12*R-3)*(2*c-1) ≤ C) : c-R-4 < C := by
  have hd : 0 < 10*c-12*R-3 := by linarith
  have hpos := odd_positive hc hR hb
  unfold oddP at hpos
  have hfrac : 11*(c+2)/(10*c-12*R-3)*(2*c-1) < 4*c+6+(c+3)*R := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith only [hpos]
  nlinarith only [hfrac,hC]

end TightArithmetic

/- Interfaces from row cardinalities and a fixed-row budget to the weighted contradiction. -/
namespace TightBudget
open Finset

/-- Two rows sharing a missing set must overlap in the remaining columns. -/
private theorem shared_miss {I : Type*} [Fintype I] [DecidableEq I] (A B S : Finset I)
    (hA : Disjoint A S) (hB : Disjoint B S) :
    A.card+B.card+S.card ≤ Fintype.card I + (A ∩ B).card := by
  have hd : Disjoint (A ∪ B) S := disjoint_union_left.mpr ⟨hA,hB⟩
  have hb := card_le_univ ((A ∪ B) ∪ S)
  rw [card_union_of_disjoint hd] at hb
  have hi := card_union_add_card_inter A B
  omega

/-- Charge a chosen row weight against either an actual intersection or a
missing selected pair. The unretained rows have weight zero in the application. -/
private theorem retained_budget {U S : Type*} [DecidableEq U] [DecidableEq S]
    (F : Finset U) (L H : Finset S) (missing : U → S → Prop) [DecidableRel missing]
    (w : S → ℚ) (full : U → U → ℚ) (low : U → S → ℚ) (a near cap : ℚ)
    (hH : H ⊆ L)
    (hnn : ∀ i ∈ F, ∀ s ∈ L, 0 ≤ low i s)
    (hpay : ∀ i ∈ F, ∀ s ∈ L, (s ∉ H ∨ ¬missing i s) → w s ≤ low i s)
    (hcap : ∀ i ∈ F, (∑ j ∈ F.erase i, full i j) + near + (∑ s ∈ L, low i s) ≤ cap)
    (i : U) (hi : i ∈ F) :
    (((F.card : ℚ)-1)*a+near+(∑ s ∈ L, w s)-cap) + (∑ j ∈ F.erase i, (full i j-a)) ≤
      ∑ s ∈ H.filter (missing i), w s := by
  classical
  have hfilter : L.filter (fun s => s ∈ H ∧ missing i s) = H.filter (missing i) := by
    ext s
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hH h.1,h⟩⟩
  have hw : ∑ s ∈ L, w s ≤ ∑ s ∈ L, (low i s + if s ∈ H ∧ missing i s then w s else 0) := by
    apply sum_le_sum
    intro s hs
    split_ifs with h
    · linarith [hnn i hi s hs]
    · simpa using hpay i hi s hs (not_and_or.mp h)
  rw [sum_add_distrib, ← sum_filter, hfilter] at hw
  have hc : ((F.erase i).card : ℚ)+1 = F.card := by exact_mod_cast card_erase_add_one hi
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  nlinarith only [hw,hcap i hi,congrArg (fun x : ℚ => x*a) hc]

private theorem even_ceiling {s δ c : ℕ} (hk : s+δ=2*c) (hd : 1 ≤ δ) :
    c+1 ≤ (s+2)/2+δ ∧ 2*((s+2)/2)+δ ≤ 2*c+2 := by omega

private theorem odd_ceiling {s δ c : ℕ} (hk : s+δ=2*c+1) (hd : 1 ≤ δ) :
    c+2 ≤ (s+2)/2+δ ∧ 2*((s+2)/2)+δ ≤ 2*c+3 := by omega

/-- Cap the loss of each actual retained or discarded even-parity row. -/
private theorem even_loss {c R δ b : ℚ} (keep : Prop) [Decidable keep]
    (hc : 7 ≤ c) (hR : 1 ≤ R) (hr : 3*R+11 ≤ 2*c) (hd : 1 ≤ δ)
    (hlow : c+1-b ≤ δ) (hhigh : 2*b+δ ≤ 2*c+2)
    (hdiscard : ¬keep → 4*(c-R-δ) < b) :
    c+1-(if keep then b else 0) ≤ 7*(c+1)/(6*c-8*R-2)*δ := by
  have hden : 0 < 6*c-8*R-2 := by linarith
  have hrate : 1 ≤ 7*(c+1)/(6*c-8*R-2) := (le_div_iff₀ hden).mpr (by linarith)
  by_cases hh : keep
  · rw [if_pos hh]
    have hm := mul_le_mul_of_nonneg_right hrate (show 0 ≤ δ by linarith)
    linarith
  · rw [if_neg hh, sub_zero, div_mul_eq_mul_div, le_div_iff₀ hden]
    have hb : 6*c-8*R-2 ≤ 7*δ := by linarith [hdiscard hh]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ c+1 by linarith)]

/-- Cap the loss of each actual retained or discarded odd-parity row. -/
private theorem odd_loss {c R δ b : ℚ} (keep : Prop) [Decidable keep]
    (hc : 12 ≤ c) (hR : 1 ≤ R) (hr : 2*R+10 ≤ c) (hd : 1 ≤ δ)
    (hlow : c+2-b ≤ δ) (hhigh : 2*b+δ ≤ 2*c+3)
    (hdiscard : ¬keep → 6*(c-R-δ) < b) :
    c+2-(if keep then b else 0) ≤ 11*(c+2)/(10*c-12*R-3)*δ := by
  have hden : 0 < 10*c-12*R-3 := by linarith
  have hrate : 1 ≤ 11*(c+2)/(10*c-12*R-3) := (le_div_iff₀ hden).mpr (by linarith)
  by_cases hh : keep
  · rw [if_pos hh]
    have hm := mul_le_mul_of_nonneg_right hrate (show 0 ≤ δ by linarith)
    linarith
  · rw [if_neg hh, sub_zero, div_mul_eq_mul_div, le_div_iff₀ hden]
    have hb : 10*c-12*R-3 ≤ 11*δ := by linarith [hdiscard hh]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ c+2 by linarith)]

/-- The exact retained-weight baseline bounds the expression in (27). -/
private theorem total_loss {S : Type*} (Low : Finset S) (w δ : S → ℚ)
    {a b ρ f h r e k : ℚ}
    (hr : f+h+Low.card=r-1) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hne : a-b ≤ 1) (hrate : 1 ≤ ρ) (hbound : (∑ s ∈ Low, δ s)+e+h ≤ k-2)
    (hloss : ∀ s ∈ Low, a-w s ≤ ρ*δ s) :
    a*(r-2)-k^2+1-ρ*(k-2) ≤ (f-1)*a+h*b+(∑ s ∈ Low, w s)-(k^2-1)-e := by
  have hl := sum_le_sum hloss
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hl
  have hm := mul_le_mul_of_nonneg_right hne hh
  have hrh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ ρ by linarith)
  have heh := mul_le_mul_of_nonneg_right hrate (add_nonneg he hh)
  nlinarith only [hl, hm, hrh, heh, congrArg (fun x : ℚ => x*a) hr]

end TightBudget

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

private structure Profile (row : U → Finset I) (k r : ℕ) where
  F : Finset U
  N : Finset U
  Lo : Finset U
  e : ℕ
  L : ℕ
  full : ∀ i, i ∈ F ↔ (row i).card=k+1
  near : ∀ i, i ∈ N ↔ (row i).card=k
  low : ∀ i, i ∈ Lo ↔ (row i).card<k
  counts : F.card+N.card+Lo.card+1=r
  extra : (Fintype.card I-r)*k ≤ e
  full_count : F.card=k+L+e
  deficit : (∑ i ∈ Lo, (k-(row i).card))=L
  total_deficit : (∑ i, (k+1-(row i).card)) + k+1+e = r
  fixed : ∀ i ∈ F, (∑ j ∈ F.erase i, (row i ∩ row j).card) +
    N.card*(k/2+1) + (∑ j ∈ Lo, (row i ∩ row j).card) + 1 ≤ k*k+e
  full_cover : ∀ x, k ≤ (F.filter fun i => x ∈ row i).card + N.card + Lo.card
  area : ∀ T : Finset I, (∑ i ∈ F, (row i ∩ T).card) +
      (∑ i ∈ N, (row i ∩ T).card) ≤ k*T.card+e

/-- Partition rows by their degree and account for the fixed full-row budget. -/
private theorem exists_profile (row : U → Finset I) (k r : ℕ)
    (hI : r ≤ Fintype.card I) (hU : Fintype.card U+1=r)
    (hcol : ∀ x, k ≤ (univ.filter fun i => x ∈ row i).card)
    (hrow : ∀ i, (row i).card ≤ k+1)
    (hnear : ∀ i j, (row i).card=k+1 → (row j).card=k →
      k/2+1 ≤ (row i ∩ row j).card) : Nonempty (Profile row k r) := by
  classical
  let F := univ.filter fun i => (row i).card=k+1
  let N := univ.filter fun i => (row i).card=k
  let Lo := univ.filter fun i => (row i).card<k
  let d (x : I) := (univ.filter fun i => x ∈ row i).card
  let e := (∑ x, (d x-k)) + (Fintype.card I-r)*k
  let L := ∑ i ∈ Lo, (k-(row i).card)
  have hF (i) : i ∈ F ↔ (row i).card=k+1 := by simp [F]
  have hN (i) : i ∈ N ↔ (row i).card=k := by simp [N]
  have hLo (i) : i ∈ Lo ↔ (row i).card<k := by simp [Lo]
  have hpart (g : U → ℕ) :
      (∑ i ∈ F, g i)+(∑ i ∈ N, g i)+(∑ i ∈ Lo, g i)=∑ i, g i := by
    simp only [F,N,Lo,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hh := hrow i
    split_ifs <;> omega
  have hpartc : F.card+N.card+Lo.card=Fintype.card U := by simpa using hpart (fun _ => 1)
  have hcoll (x : I) : k+(d x-k)=d x := by have := hcol x; change k ≤ d x at this; omega
  have hsumcol : ∑ x, d x = r*k+e := by
    calc _ = ∑ x, (k+(d x-k)) := sum_congr rfl (fun x _ => (hcoll x).symm)
         _ = _ := by
           simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul,e]
           rw [Nat.sub_mul]
           have := Nat.mul_le_mul_right k hI
           omega
  have htot : ∑ i, (row i).card = r*k+e := by
    have eq := TightRows.area (univ : Finset U) row (univ : Finset I)
    simpa [d,hsumcol] using eq.trans (show (∑ x, d x)=r*k+e from hsumcol)
  have hlo : (∑ i ∈ Lo, (row i).card)+L=Lo.card*k := calc
    _ = ∑ i ∈ Lo, ((row i).card+(k-(row i).card)) := (sum_add_distrib ..).symm
    _ = ∑ _i ∈ Lo, k := sum_congr rfl (fun i hi => by have := (hLo i).mp hi; omega)
    _ = _ := by simp
  have hsumF : (∑ i ∈ F, (row i).card)=F.card*(k+1) := by
    calc
      _ = ∑ _i ∈ F, (k+1) := sum_congr rfl (fun i hi => (hF i).mp hi)
      _ = _ := by simp
  have hsumN : (∑ i ∈ N, (row i).card)=N.card*k := by
    calc
      _ = ∑ _i ∈ N, k := sum_congr rfl (fun i hi => (hN i).mp hi)
      _ = _ := by simp
  have hdegtot := hpart (fun i => (row i).card)
  rw [hsumF,hsumN,htot] at hdegtot
  have hc : F.card+N.card+Lo.card+1 = r := by omega
  have hfc : F.card=k+L+e := by
    nlinarith only [hlo,hdegtot,congrArg (fun t : ℕ => t*k) hc]
  have hD : (∑ i, (k+1-(row i).card)) + (∑ i, (row i).card) = Fintype.card U*(k+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : U, (k+1) := sum_congr rfl (fun i _ => by have := hrow i; omega)
      _ = _ := by simp
  have ha (T : Finset I) : ∑ i, (row i ∩ T).card ≤ k*T.card+e := by
    rw [TightRows.area]
    change (∑ x ∈ T, d x) ≤ _
    calc
      _ = ∑ x ∈ T, (k+(d x-k)) := sum_congr rfl (fun x _ => (hcoll x).symm)
      _ = T.card*k + ∑ x ∈ T, (d x-k) := by simp [sum_add_distrib]
      _ ≤ _ := by
        rw [mul_comm]
        exact Nat.add_le_add_left ((sum_le_univ_sum_of_nonneg (fun x => Nat.zero_le (d x-k))).trans (Nat.le_add_right _ _)) _
  refine ⟨⟨F,N,Lo,e,L,hF,hN,hLo,hc,Nat.le_add_left _ _,hfc,rfl,?_,?_,?_,?_⟩⟩
  · rw [htot] at hD
    nlinarith only [hD,hU,congrArg (fun t : ℕ => t*k) hU]
  · intro i hi
    have ht := ha (row i)
    have eq := hpart (fun j => (row j ∩ row i).card)
    rw [← eq,← add_sum_erase F _ hi] at ht
    have hne : N.card*(k/2+1) ≤ ∑ j ∈ N, (row i ∩ row j).card := calc
      _ = ∑ _j ∈ N, (k/2+1) := by simp
      _ ≤ _ := sum_le_sum (fun j hj => hnear i j ((hF i).mp hi) ((hN j).mp hj))
    simp only [inter_self, inter_comm _ (row i), (hF i).mp hi] at ht
    nlinarith only [ht,hne]
  · intro x
    have hcounts (Z : Finset U) : (∑ i ∈ Z, if x ∈ row i then 1 else 0) =
        (Z.filter fun i => x ∈ row i).card := by rw [← sum_filter]; simp
    have hx := hpart (fun i => if x ∈ row i then 1 else 0)
    simp only [hcounts] at hx
    have hn := card_filter_le N (fun i => x ∈ row i)
    have hl := card_filter_le Lo (fun i => x ∈ row i)
    have hd := hcol x
    omega
  · intro T
    have hh := hpart (fun j => (row j ∩ T).card)
    have hbound := ha T
    omega

end TightIncidence

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
variable {row : U → Finset I} {k r : ℕ}

private structure Metrics (P : Profile row k r) : Prop where
  low_count : P.Lo.card ≤ P.L
  row_budget : k*(P.F.card+P.N.card)+P.N.card+2*P.L ≤ k*(2*k-1)
  nonfull : P.N.card+P.Lo.card+2 ≤ k
  low_budget : 0<P.L → P.L+P.e+P.N.card+2 ≤ k
  min_size : ∀ i, 2 ≤ (row i).card

private theorem metrics (P : Profile row k r) (hk : 2 ≤ k)
    (hff : ∀ i ∈ P.F, ∀ j ∈ P.F, i ≠ j → k+1-k/2 ≤ (row i ∩ row j).card) : Metrics P := by
  have hlow : P.Lo.card ≤ P.L := calc
    _ = ∑ _i ∈ P.Lo, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ P.Lo, (k-(row i).card) := sum_le_sum (fun i hi => by have := (P.low i).mp hi; omega)
    _ = _ := P.deficit
  have hf := P.full_count
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.F.card by omega)
  have hffb : (P.F.erase i).card*(k+1-k/2) ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.F.erase i, (k+1-k/2) := by simp
    _ ≤ _ := sum_le_sum (fun j hj => hff i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  have hx := P.fixed i hi
  have hc := card_erase_add_one hi
  have h2a := Nat.mul_le_mul_left (P.F.erase i).card (show k+2≤2*(k+1-k/2) by omega)
  have h2b := Nat.mul_le_mul_left P.N.card (show k+1≤2*(k/2+1) by omega)
  have hk2 : 2*k-1+1=2*k := by omega
  have h7 : k*(P.F.card+P.N.card)+P.N.card+2*P.L ≤ k*(2*k-1) := by
    nlinarith only [hffb, hx, hf, hc, h2a, h2b, congrArg (fun t : ℕ => k*t) hc,
      congrArg (fun t : ℕ => k*t) hk2, Nat.zero_le (∑ j ∈ P.Lo, (row i ∩ row j).card)]
  have hq : P.N.card+P.Lo.card+2 ≤ k := by
    by_contra! hh
    have hsum : 2*k-1 ≤ P.F.card+P.N.card := by omega
    have hm := Nat.mul_le_mul_left k hsum
    omega
  have hbl (hl : 0<P.L) : P.L+P.e+P.N.card+2 ≤ k := by
    by_contra! hh
    have hsum : 2*k-1 ≤ P.F.card+P.N.card := by omega
    have hm := Nat.mul_le_mul_left k hsum
    omega
  refine ⟨hlow,h7,hq,hbl,?_⟩
  intro j
  by_cases hj : j ∈ P.Lo
  · have hd := single_le_sum (f := fun i => k-(row i).card) (fun i _ => Nat.zero_le _) hj
    rw [P.deficit] at hd
    have hL := TightClosure.deficit_bound hk hf h7
    omega
  · have hh := (P.low j).not.mp hj
    omega

/-- Equations (14) and (17) and the corresponding deficit upper bounds. -/
private theorem parity_counts (P : Profile row k r) (c R : ℕ) (hR : r=2*k+R+1)
    (hfull : ∀ i ∈ P.F, ∀ j ∈ P.F, i ≠ j → k+1-c ≤ (row i ∩ row j).card)
    (hsh : ∀ i ∈ P.F, ∀ j ∈ P.Lo, 2*c ≤ (row j).card+2 → c ≤ (row i ∩ row j).card)
    (hk : 3 ≤ k) (hc : c=k/2)
    (M : Finset U) (hM : M=P.Lo.filter (fun j => (row j).card+2<2*c)) :
    (k=2*c → ((c+1)*R+3*c ≤ P.Lo.card+c*M.card+P.e ∧
        P.N.card+2*P.Lo.card+2*M.card+P.e ≤ 2*c+R)) ∧
    (k=2*c+1 → ((c+2)*R+5*c+2 ≤ P.N.card+2*P.Lo.card+c*M.card+P.e ∧
        P.N.card+2*P.Lo.card+3*M.card+P.e ≤ 2*c+1+R)) := by
  have hf := P.full_count
  have hcounts := P.counts
  have hs : M ⊆ P.Lo := hM ▸ filter_subset _ _
  have hp := card_sdiff_add_card_eq_card hs
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.F.card by omega)
  have hb := P.fixed i hi
  have hffb : (P.F.erase i).card*(k+1-c) ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.F.erase i, (k+1-c) := by simp
    _ ≤ _ := sum_le_sum (fun j hj => hfull i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  have hshb : (P.Lo \ M).card*c ≤ ∑ j ∈ P.Lo, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.Lo \ M, c := by simp
    _ ≤ ∑ j ∈ P.Lo \ M, (row i ∩ row j).card := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hjL,hn⟩ := mem_sdiff.mp hj
      have h : ¬((row j).card+2<2*c) := fun hlt => hn (by rw [hM]; exact mem_filter.mpr ⟨hjL,hlt⟩)
      exact hsh i hi j hjL (le_of_not_gt h)
    _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have he := card_erase_add_one hi
  have hcs : (P.F.erase i).card+P.N.card+(P.Lo \ M).card+M.card+1=2*k+R := by omega
  have hde (v : ℕ) (hd : ∀ j ∈ M, v+1 ≤ k-(row j).card) : P.Lo.card+v*M.card ≤ P.L := by
    have hpart (j : U) (hj : j ∈ P.Lo) : 1+(if j ∈ M then v else 0) ≤ k-(row j).card := by
      split_ifs with h
      · have := hd j h; omega
      · have := (P.low j).mp hj; omega
    have hsum := sum_le_sum hpart
    have hflt : P.Lo.filter (fun j => j ∈ M) = M := by ext j; simp [and_iff_right_of_imp (fun hj => hs hj)]
    rw [sum_add_distrib, ← sum_filter, hflt, P.deficit] at hsum
    simpa [mul_comm] using hsum
  constructor
  · intro hpar
    have hd := hde 2 (fun j hj => by have hj' := (mem_filter.mp (hM ▸ hj)).2; omega)
    have ha : k+1-c=c+1 := by omega
    rw [ha] at hffb
    rw [← hc] at hb
    refine ⟨?_,by omega⟩
    rw [show 2*k+R=4*c+R by omega] at hcs
    rw [show k*k=(2*c)*(2*c) by rw [hpar]] at hb
    have hx := congrArg (fun t : ℕ => c*t) hcs
    nlinarith only [hffb,hshb,hb,hcs,hx,hp,he]
  · intro hpar
    have hd := hde 3 (fun j hj => by have hj' := (mem_filter.mp (hM ▸ hj)).2; omega)
    have ha : k+1-c=c+2 := by omega
    rw [ha] at hffb
    rw [← hc] at hb
    refine ⟨?_,by omega⟩
    rw [show 2*k+R=4*c+2+R by omega] at hcs
    rw [show k*k=(2*c+1)*(2*c+1) by rw [hpar]] at hb
    have hx := congrArg (fun t : ℕ => c*t) hcs
    nlinarith only [hffb,hshb,hb,hcs,hx,hp,he]

end TightIncidence

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
variable {row : U → Finset I} {k r : ℕ}

/-- The uniform contradiction, from the cardinalities of the actual row sets.
Only the one-variable rate estimate and endpoint calculation vary by parity. -/
private theorem weighted_finish (P : Profile row k r) (c R a factor cut : ℕ) (ρ : ℚ) (M : Finset U)
    (hk : 3 ≤ k) (hI : Fintype.card I=r) (hr : r=2*k+R+1) (ha : a+c=k+1)
    (hab : a≤k/2+2) (hM : M⊆P.Lo)
    (hff : ∀ i ∈ P.F, ∀ j ∈ P.F, i≠j → a≤(row i ∩ row j).card)
    (hmeet : ∀ i ∈ P.F, ∀ j ∈ P.Lo, ¬Disjoint (row i) (row j) →
      ((row j).card+2)/2 ≤ (row i ∩ row j).card)
    (hsh : ∀ i ∈ P.F, ∀ j ∈ P.Lo, j ∉ M → ¬Disjoint (row i) (row j))
    (hcut : ∀ j ∈ M, cut ≤ k-(row j).card)
    (hbl : P.L+P.e+P.N.card+2 ≤ k) (hcount : factor*M.card ≤ P.F.card)
    (hfact : 0<factor) (hstar : R+cut ≤ c) (hrate : 1≤ρ)
    (hloss : ∀ (s δ : ℕ), s+δ=k → 1≤δ → ∀ (keep : Prop) [Decidable keep],
      (¬keep → (factor : ℚ)*((c:ℚ)-R-δ) < (((s+2)/2 : ℕ) : ℚ)) →
      (a:ℚ) - (if keep then (((s+2)/2 : ℕ):ℚ) else 0) ≤ ρ*δ)
    (hpoly : ∀ C : ℚ, (a:ℚ)*((r:ℚ)-2)-(k:ℚ)^2+1-ρ*((k:ℚ)-2) ≤ C →
      (c:ℚ)-R-cut < C) : False := by
  classical
  let d (s : U) := k-(row s).card
  let w₀ (s : U) : ℚ := (((row s).card+2)/2 : ℕ)
  let p (s : U) : ℚ := (c:ℚ)-R-d s
  let keep (s : U) := s ∉ M ∨ w₀ s ≤ factor*p s
  let H := M.filter fun s => w₀ s ≤ factor*p s
  let w (s : U) : ℚ := if keep s then w₀ s else 0
  let O (i j : U) : ℚ := (row i ∩ row j).card
  let miss (i j : U) := Disjoint (row i) (row j)
  let b : ℚ := (k/2+1 : ℕ)
  let near : ℚ := P.N.card*b
  let cap : ℚ := (k:ℚ)^2-1+P.e
  let C := ((P.F.card:ℚ)-1)*a+near+(∑ s ∈ P.Lo, w s)-cap
  have hff' (i : U) (hi : i ∈ P.F) (j : U) (hj : j ∈ P.F) (hij : i ≠ j) :
      (a:ℚ) ≤ O i j := by dsimp only [O]; exact_mod_cast hff i hi j hj hij
  have hH : H ⊆ M := filter_subset _ _
  have hHL : H ⊆ P.Lo := hH.trans hM
  have hW (s) (hs : s ∈ H) : w s = w₀ s := if_pos (Or.inr (mem_filter.mp hs).2)
  have hw₀ (s) : 0<w₀ s := by
    change (0:ℚ) < (((row s).card+2)/2 : ℕ)
    exact_mod_cast (show 0<((row s).card+2)/2 by omega)
  have hpay (i) (hi : i ∈ P.F) (s) (hs : s ∈ P.Lo) (hh : s ∉ H ∨ ¬miss i s) : w s ≤ O i s := by
    by_cases h : keep s
    · change (if keep s then w₀ s else 0) ≤ _
      rw [if_pos h]
      have hm : ¬miss i s := by
        rcases hh with hn | hn
        · apply hsh i hi s hs
          intro hm
          exact hn (mem_filter.mpr ⟨hm,h.resolve_left (not_not.mpr hm)⟩)
        · exact hn
      dsimp only [w₀,O]
      exact_mod_cast hmeet i hi s hs hm
    · change (if keep s then w₀ s else 0) ≤ _
      rw [if_neg h]; exact Nat.cast_nonneg _
  have hcap (i) (hi : i ∈ P.F) : (∑ j ∈ P.F.erase i, O i j)+near+(∑ j ∈ P.Lo, O i j) ≤ cap := by
    have ht : (∑ j ∈ P.F.erase i, O i j)+near+(∑ j ∈ P.Lo, O i j)+1 ≤
        (k:ℚ)*k+P.e := by
      dsimp [O,near,b]
      exact_mod_cast P.fixed i hi
    dsimp [cap]
    linarith only [ht, show (k:ℚ)^2=k*k by ring]
  have hbas : (a:ℚ)*((r:ℚ)-2)-(k:ℚ)^2+1-ρ*((k:ℚ)-2) ≤ C := by
    have hsums : (∑ s ∈ P.Lo, (d s:ℚ))=P.L := by exact_mod_cast P.deficit
    have hcounts : (P.F.card:ℚ)+P.N.card+P.Lo.card+1=r := by exact_mod_cast P.counts
    have hnt : (a:ℚ) ≤ b+1 := by dsimp [b]; exact_mod_cast hab
    have hbl' : (P.L:ℚ)+P.e+P.N.card+2≤k := by exact_mod_cast hbl
    dsimp only [C,near,cap]
    convert TightBudget.total_loss P.Lo w (fun s => (d s:ℚ))
      (a := (a:ℚ)) (b := b) (ρ := ρ) (f := P.F.card) (h := P.N.card)
      (r := r) (e := P.e) (k := k) (by linarith only [hcounts]) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by linarith only [hnt]) hrate (by rw [hsums]; linarith only [hbl']) ?_ using 1 <;> try ring1
    intro s hs
    have hh := (P.low s).mp hs
    have he : (row s).card+d s=k := by dsimp [d]; omega
    have hd : 1≤d s := by dsimp [d]; omega
    exact hloss (row s).card (d s) he hd (keep s) (fun hn =>
      lt_of_not_ge (fun hp => hn (Or.inr hp)))
  have hpbound (s) (hs : s ∈ H) : 0 < p s ∧ p s ≤ (c:ℚ)-R-cut := by
    have hf := (mem_filter.mp hs).2
    have hfac : 0<(factor:ℚ) := by exact_mod_cast hfact
    have hd : (cut:ℚ) ≤ d s := by exact_mod_cast hcut s (hH hs)
    exact ⟨(mul_pos_iff_of_pos_left hfac).mp ((hw₀ s).trans_le hf), by dsimp [p]; linarith⟩
  have hbase := hpoly C hbas
  have hfpos := P.full_count
  apply TightWeighted.weighted_impossible P.F H miss w p (fun i j => O i j-a)
    C ((c:ℚ)-R-cut) factor (card_pos.mp (by omega)) (by
      have hr' : (R:ℚ)+cut≤c := by exact_mod_cast hstar
      linarith only [hr']) hbase
    (fun s hs => hW s hs ▸ hw₀ s) hpbound (fun s hs => hW s hs ▸ (mem_filter.mp hs).2)
  · exact_mod_cast (Nat.mul_le_mul_left factor (card_le_card hH)).trans hcount
  · intro i hi j hj
    exact sub_nonneg.mpr (hff' i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  · intro i hi s hs hm j hj hjm
    have hdis := TightBudget.shared_miss (row i) (row j) (row s) hm hjm
    rw [(P.full i).mp hi, (P.full j).mp (mem_of_mem_erase hj),hI] at hdis
    have hslo := (P.low s).mp (hHL hs)
    have hd : (row s).card+d s=k := by dsimp [d]; omega
    have hnat : a+c ≤ (row i ∩ row j).card + R+d s := by omega
    have hrat : (a:ℚ)+c ≤ O i j + R+d s := by dsimp only [O]; exact_mod_cast hnat
    dsimp only [p]; linarith only [hrat]
  · exact TightBudget.retained_budget P.F P.Lo H miss w O O a near cap hHL
      (fun _ _ _ _ => Nat.cast_nonneg _) hpay hcap

end TightIncidence

namespace TightIncidence
open Finset
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
variable {row : U → Finset I} {k r : ℕ}

private theorem independent_bound (P : Profile row k r) (hk : 3≤k) (hI : Fintype.card I=r)
    (hov : ∀ i j, i≠j → (row i).card=k+1 →
      (k≤(row j).card ∨ ¬Disjoint (row i) (row j)) → ((row j).card+2)/2≤(row i ∩ row j).card) :
    r ≤ 2*k+1 := by
  classical
  let c := k/2
  let a := k+1-c
  have hac : a+c=k+1 := by dsimp [a,c]; omega
  have hff (i) (hi : i∈P.F) (j) (hj : j∈P.F) (hne : i≠j) : a≤(row i ∩ row j).card := by
    have hj' := (P.full j).mp hj
    have hh := hov i j hne ((P.full i).mp hi) (Or.inl (by omega))
    dsimp [a,c]; omega
  have hnear (i) (hi : i∈P.N) (j) (hj : j∈P.F) : c+1 ≤ (row i ∩ row j).card := by
    have h₁ := (P.near i).mp hi
    have h₂ := (P.full j).mp hj
    have hn : i≠j := fun he => by subst j; omega
    have hh := hov j i hn.symm h₂ (Or.inl (by omega))
    rw [inter_comm] at hh
    dsimp [c]; omega
  have hmeet (i) (hi : i∈P.F) (j) (hj : j∈P.Lo) (hm : ¬Disjoint (row i) (row j)) :
      ((row j).card+2)/2 ≤ (row i ∩ row j).card := by
    have h₁ := (P.full i).mp hi
    have h₂ := (P.low j).mp hj
    exact hov i j (fun h => by subst j; omega) h₁ (Or.inr hm)
  have B := metrics P (by omega) hff
  have hl := B.low_count
  have hb := B.row_budget
  have hq := B.nonfull
  have hf := P.full_count
  have hc := P.counts
  by_contra! hlarge
  let R := r-(2*k+1)
  have hR : r=2*k+R+1 := by dsimp [R]; omega
  have hRp : 1≤R := by dsimp [R]; omega
  have hLo : 0<P.Lo.card := by
    by_contra! hzero
    have hn : 2*k-1<P.F.card+P.N.card := by omega
    have hm := Nat.mul_lt_mul_of_pos_left hn (show 0<k by omega)
    omega
  have hbl := B.low_budget (show 0<P.L by omega)
  have hlr : R+2≤P.Lo.card := by omega
  have hk6 : 6≤k := by
    by_contra! h
    have hk5 : k=5 := by omega
    have he : P.e=0 := by omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.F.card by omega)
    have h7 : 7 ≤ (P.F.erase i).card := by have := card_erase_add_one hi; omega
    have ha : a=4 := by dsimp [a,c]; omega
    have hx : (P.F.erase i).card*4 ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
      _ = ∑ _j ∈ P.F.erase i, 4 := by simp
      _ ≤ _ := sum_le_sum (fun j hj => ha ▸ hff i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
    have hf' := P.fixed i hi
    rw [show k*k=25 by rw [hk5]] at hf'
    omega
  have hc3 : 3≤c := by dsimp [c]; omega
  let M := P.Lo.filter fun j => (row j).card+2<2*c
  have hM : M⊆P.Lo := filter_subset _ _
  have hmcard := card_le_card hM
  have hsh (i) (hi : i∈P.F) (j) (hj : j∈P.Lo) (hnot : j∉M) : ¬Disjoint (row i) (row j) := by
    have hh : 2*c≤(row j).card+2 := le_of_not_gt (fun hl => hnot (mem_filter.mpr ⟨hj,hl⟩))
    intro hmiss
    have hsj := (P.low j).mp hj
    have hmin := B.min_size j
    obtain ⟨v,hv,hm,hs⟩ := TightRows.missing_low P.F P.N row (row j)
      (a:=a) (c:=c) (k:=k) (l:=P.Lo.card) (L:=P.L) (e:=P.e)
      (by dsimp [a,c]; omega) hLo hl hf (by omega)
      (fun i hi => ((P.full i).mp hi).trans hac.symm) hff hnear P.full_cover P.area
      (by omega) (card_pos.mp (by omega)) ⟨i,hi,hmiss⟩
    have hvt := hmeet v hv j hj hm
    omega
  have hsc (i) (hi : i∈P.F) (j) (hj : j∈P.Lo) (hs : 2*c≤(row j).card+2) : c≤(row i ∩ row j).card := by
    have hn : j∉M := fun h => (not_lt_of_ge hs) (mem_filter.mp h).2
    have h := hmeet i hi j hj (hsh i hi j hj hn)
    omega
  have H := parity_counts P c R hR hff hsc hk rfl M rfl
  have hdeep (j) (hj : j∈M) : (row j).card+2<2*c := (mem_filter.mp hj).2
  have hdef (v : ℕ) (hd : ∀ j∈M, v ≤ k-(row j).card) : v*M.card ≤ P.L := calc
    _ = ∑ _j ∈ M, v := by simp [mul_comm]
    _ ≤ ∑ j ∈ M, (k-(row j).card) := sum_le_sum hd
    _ ≤ ∑ j ∈ P.Lo, (k-(row j).card) := sum_le_sum_of_subset hM
    _ = _ := P.deficit
  have hRq : (1:ℚ)≤R := by exact_mod_cast hRp
  by_cases heven : k=2*c
  · obtain ⟨hE,hn⟩ := H.1 heven
    have hE' : ((c:ℤ)+1)*R+3*c ≤ P.Lo.card+(c:ℤ)*M.card+P.e := by exact_mod_cast hE
    have ⟨h7,hur⟩ := TightArithmetic.even_range (c:=(c:ℤ)) (R:=(R:ℤ))
      (l:=(P.Lo.card:ℤ)) (m:=(M.card:ℤ)) (h:=(P.N.card:ℤ)) (e:=(P.e:ℤ))
      (by exact_mod_cast hc3) (by exact_mod_cast hRp) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by exact_mod_cast hmcard) (by exact_mod_cast hn) (by linarith only [hE'])
    have h7q : (7:ℚ)≤c := by exact_mod_cast h7
    have hurq : 3*(R:ℚ)+11 ≤ 2*c := by exact_mod_cast hur
    have hurn : 3*R+11≤2*c := by exact_mod_cast hur
    have hd (j) (hj:j∈M) : 3≤k-(row j).card := by have := hdeep j hj; omega
    have h3m := hdef 3 hd
    have ha : a=c+1 := by omega
    let ρ : ℚ := 7*((c:ℚ)+1)/(6*c-8*R-2)
    apply weighted_finish P c R (c+1) 4 3 ρ M hk hI hR (by omega) (by dsimp [c]; omega)
      hM (fun i hi j hj h => ha ▸ hff i hi j hj h) hmeet hsh hd hbl (by omega)
      (by decide) (by omega)
    · dsimp [ρ]
      exact (le_div_iff₀ (by linarith : 0<6*(c:ℚ)-8*R-2)).mpr (by linarith)
    · intro s δ hsd hδ keep _ hdisc
      have he := TightBudget.even_ceiling (c:=c) (s:=s) (δ:=δ) (hsd.trans heven) hδ
      have hlq : (c:ℚ)+1 ≤ (((s+2)/2 : ℕ):ℚ)+δ := by exact_mod_cast he.1
      push_cast
      exact TightBudget.even_loss keep h7q hRq hurq (by exact_mod_cast hδ)
        (by linarith only [hlq]) (by exact_mod_cast he.2) hdisc
    · intro C hC
      have hkc : (k:ℚ)=2*c := by exact_mod_cast heven
      have hrc : (r:ℚ)=4*c+R+1 := by exact_mod_cast (show r=4*c+R+1 by omega)
      push_cast at hC ⊢
      rw [hkc,hrc] at hC
      apply TightArithmetic.even_budget h7q hRq hurq
      convert hC using 1; dsimp [ρ]; ring
  · have hodd : k=2*c+1 := by dsimp [c] at *; omega
    obtain ⟨hO,hn⟩ := H.2 hodd
    have hO' : ((c:ℤ)+2)*R+5*c+2 ≤ P.N.card+2*(P.Lo.card:ℤ)+(c:ℤ)*M.card+P.e := by exact_mod_cast hO
    have ⟨h12,hur⟩ := TightArithmetic.odd_range (c:=(c:ℤ)) (R:=(R:ℤ))
      (l:=(P.Lo.card:ℤ)) (m:=(M.card:ℤ)) (h:=(P.N.card:ℤ)) (e:=(P.e:ℤ))
      (by exact_mod_cast hc3) (by exact_mod_cast hRp) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by exact_mod_cast hmcard) (by exact_mod_cast hn) (by linarith only [hO'])
    have h12q : (12:ℚ)≤c := by exact_mod_cast h12
    have hurq : 2*(R:ℚ)+10 ≤ c := by exact_mod_cast hur
    have hurn : 2*R+10≤c := by exact_mod_cast hur
    have hd (j) (hj:j∈M) : 4≤k-(row j).card := by have := hdeep j hj; omega
    have h4m := hdef 4 hd
    have ha : a=c+2 := by omega
    let ρ : ℚ := 11*((c:ℚ)+2)/(10*c-12*R-3)
    apply weighted_finish P c R (c+2) 6 4 ρ M hk hI hR (by omega) (by dsimp [c]; omega)
      hM (fun i hi j hj h => ha ▸ hff i hi j hj h) hmeet hsh hd hbl (by omega)
      (by decide) (by omega)
    · dsimp [ρ]
      exact (le_div_iff₀ (by linarith : 0<10*(c:ℚ)-12*R-3)).mpr (by linarith)
    · intro s δ hsd hδ keep _ hdisc
      have he := TightBudget.odd_ceiling (c:=c) (s:=s) (δ:=δ) (hsd.trans hodd) hδ
      have hlq : (c:ℚ)+2 ≤ (((s+2)/2 : ℕ):ℚ)+δ := by exact_mod_cast he.1
      push_cast
      exact TightBudget.odd_loss keep h12q hRq hurq (by exact_mod_cast hδ)
        (by linarith only [hlq]) (by exact_mod_cast he.2) hdisc
    · intro C hC
      have hkc : (k:ℚ)=2*c+1 := by exact_mod_cast hodd
      have hrc : (r:ℚ)=4*c+R+3 := by exact_mod_cast (show r=4*c+R+3 by omega)
      push_cast at hC ⊢
      rw [hkc,hrc] at hC
      apply TightArithmetic.odd_budget h12q hRq hurq
      convert hC using 1; dsimp [ρ]; ring

end TightIncidence

namespace TightBipartite
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/- The predecessor construction comes from the parent reduction's proof of
the tight small-independence case. -/
private theorem chain_predecessors (L : List V) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (S : Finset V) (hS : ∀ y ∈ S, y ∈ L ∧ L.head? ≠ some y) :
    ∃ R : Finset V, R.card = S.card ∧
      ∀ x ∈ R, ∃ y ∈ S, G.Adj x y ∧ ∃ P Q : List V, L = P ++ x :: y :: Q := by
  classical
  have hpred (y : S) : ∃ x, ∃ P Q : List V, L = P ++ x :: y.val :: Q := by
    obtain ⟨P, Q, hL⟩ := List.append_of_mem (hS y.val y.property).1
    rcases P.eq_nil_or_concat' with h | ⟨P', x, h⟩
    · exact ((hS y.val y.property).2 (by simp [hL, h])).elim
    · exact ⟨x, P', Q, by simp [hL, h, List.append_assoc]⟩
  choose f P Q h using hpred
  have hindex (y : S) : L.idxOf y.val = L.idxOf (f y) + 1 := by
    have hn' := List.nodup_append.mp (h y ▸ hn : (P y ++ f y :: y.val :: Q y).Nodup)
    have hx : f y ∉ P y := fun hx => hn'.2.2 _ hx _ (by simp) rfl
    have hy : y.val ∉ P y := fun hy => hn'.2.2 _ hy _ (by simp) rfl
    have hxy : y.val ≠ f y := by
      intro e
      exact (List.nodup_cons.mp hn'.2.1).1 (by simp [e])
    rw [h y, List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
    simp [List.idxOf_cons_ne _ hxy.symm]
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hidx : L.idxOf x.val = L.idxOf y.val := by rw [hindex, hindex, hxy]
    have hx := List.getElem?_idxOf (hS x.val x.property).1
    have hy := List.getElem?_idxOf (hS y.val y.property).1
    rw [hidx, hy] at hx
    exact (Option.some.inj hx).symm
  refine ⟨S.attach.image f, by simp [card_image_of_injective _ hfi], ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hx
  have hc' : (P y ++ f y :: y.val :: Q y).IsChain G.Adj := h y ▸ hc
  exact ⟨y.val, y.property, List.isChain_cons_cons.mp hc'.right_of_append |>.1, P y, Q y, h y⟩
variable [Fintype V] [DecidableRel G.Adj]

/-- Close an original spanning path when its opposite endpoints satisfy
the bipartite degree-sum threshold. -/
private theorem close_path (A B : Finset V) (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hsize : 3 ≤ Fintype.card V) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hsum : A.card < (G.neighborFinset a).card + (G.neighborFinset b).card)
    (p : G.Walk a b) (hp : p.IsHamiltonian) : G.IsHamiltonian := by
  classical
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have hdS : p.support.head? = some a := by rw [List.head?_eq_some_head p.support_ne_nil]; simp
  have hdT : p.support.getLast? = some b := by rw [List.getLast?_eq_some_getLast p.support_ne_nil]; simp
  obtain ⟨R,hR,hpred⟩ := chain_predecessors p.support hp.isPath.support_nodup
    p.isChain_adj_support S (fun y hy => ⟨hp.mem_support y, fun h =>
      ((G.mem_neighborFinset a y).mp hy).ne (Option.some.inj (hdS.symm.trans h))⟩)
  have hRA : R ⊆ A := by
    intro x hx
    obtain ⟨y,hy,hxy,_⟩ := hpred x hx
    exact hAB.symm.mem_of_mem_adj (hAB.mem_of_mem_adj ha ((G.mem_neighborFinset a y).mp hy)) hxy.symm
  have hTA : T ⊆ A := fun x hx => hAB.symm.mem_of_mem_adj hb ((G.mem_neighborFinset b x).mp hx)
  have hint : ¬Disjoint R T := by
    intro hh
    have hc := card_le_card (union_subset hRA hTA)
    rw [card_union_of_disjoint hh, hR] at hc
    exact (not_lt_of_ge hc) hsum
  obtain ⟨x,hxR,hxT⟩ := not_disjoint_iff.mp hint
  obtain ⟨y,hyS,hxy,P,Q,hsplit⟩ := hpred x hxR
  let U := P ++ [x]
  let W := y :: Q
  have hs : p.support = U ++ W := by simpa [U,W] using hsplit
  have hUne : U ≠ [] := by simp [U]
  have hWne : W ≠ [] := by simp [W]
  rw [hs, List.head?_append_of_ne_nil _ hUne] at hdS
  rw [hs, List.getLast?_append_of_ne_nil _ hWne] at hdT
  have hc : (U ++ W).IsChain G.Adj := hs ▸ p.isChain_adj_support
  have hwc : W.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hc.right_of_append.imp fun _ _ h => h.symm)
  let M := U ++ W.reverse
  have hm : M.IsChain G.Adj := by
    apply hc.left_of_append.append hwc
    intro z hz v hv
    have hz' : x = z := by simpa [U] using hz
    have hv' : b = v := by simpa [List.head?_reverse, hdT] using hv
    rw [← hz',← hv']
    exact ((G.mem_neighborFinset b x).mp hxT).symm
  have hper : M.Perm p.support := hs ▸ (List.reverse_perm W).append_left U
  have hmne : M ≠ [] := by simp [M,U]
  have hmh : M.head hmne = a := by
    have h : M.head? = some a := (List.head?_append_of_ne_nil _ hUne).trans hdS
    exact Option.some.inj ((List.head?_eq_some_head hmne).symm.trans h)
  have hme : M.getLast hmne = y := by
    have h : M.getLast? = some y := by simp [M,W]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hmne).symm.trans h)
  let w := Walk.ofSupport M hmne hm
  have hws : w.support=M := Walk.support_ofSupport _ _
  have hwn : w.IsPath := Walk.IsPath.mk' (hws.symm ▸ hper.nodup_iff.mpr hp.isPath.support_nodup)
  have hwh : w.IsHamiltonian := hwn.isHamiltonian_of_mem (fun z => hws.symm ▸ hper.mem_iff.mpr (hp.mem_support z))
  have hclose : G.Adj (M.getLast hmne) (M.head hmne) := by
    rw [hme,hmh]
    exact ((G.mem_neighborFinset a y).mp hyS).symm
  intro _
  refine ⟨_, Walk.cons hclose w, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
  · refine (Walk.cons_isCycle_iff w hclose).mpr ⟨hwn,fun he => ?_⟩
    have hl := hwn.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    have hn := hwh.length_eq
    omega
  · rw [Walk.length_cons,hwh.length_eq]
    omega


open scoped Sym2 in
/-- Reverse a single bipartite closure addition, expressed by containment
of every edge of the larger graph except the specified pair. -/
private theorem undo_edge (A B : Finset V) (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hsize : 3 ≤ Fintype.card V) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hsum : A.card < (G.neighborFinset a).card + (G.neighborFinset b).card)
    {H : SimpleGraph V} (hold : ∀ e ∈ H.edgeSet, e ≠ s(a,b) → e ∈ G.edgeSet)
    (hH : H.IsHamiltonian) : G.IsHamiltonian := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,hp⟩ := hH.exists_isHamiltonianCycle a
  have use_first (w : H.Walk a a) (hw : w.IsHamiltonianCycle) (hsnd : w.snd = b) :
      G.IsHamiltonian := by
    have hnd : (s(a,w.snd)::w.tail.edges).Nodup := by
      rw [← Walk.edges_cons (w.adj_snd hw.not_nil) w.tail, Walk.cons_tail_eq _ hw.not_nil]
      exact hw.isCycle.isTrail.edges_nodup
    have hkeep (e) (he : e ∈ w.tail.reverse.edges) : e ∈ G.edgeSet := by
      have he' : e ∈ w.tail.edges := by simpa using he
      apply hold e (w.tail.edges_subset_edgeSet he')
      rintro rfl
      exact (List.nodup_cons.mp hnd).1 (hsnd.symm ▸ he')
    let t := w.tail.reverse.transfer G hkeep
    have ht : t.IsHamiltonian := by
      intro x
      change (w.tail.reverse.transfer G hkeep).support.count x = 1
      rw [Walk.support_transfer, Walk.support_reverse, List.count_reverse]
      exact hw.isHamiltonian_tail x
    exact close_path (a := a) (b := w.snd) A B hAB hsize ha (by simpa only [hsnd] using hb)
      (hsnd.symm ▸ hsum) t ht
  by_cases hmem : s(a,b) ∈ p.edges
  · have hn : b ∈ p.toSubgraph.neighborSet a := Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
    rw [hp.isCycle.neighborSet_toSubgraph_endpoint] at hn
    rcases (show b=p.snd ∨ b=p.penultimate from hn) with hs | hs
    · exact use_first p hp hs.symm
    · apply use_first p.reverse (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨hp.isCycle.reverse, by simpa using hp.length_eq⟩)
      simpa using hs.symm
  · have hedge (e) (he : e ∈ p.edges) : e ∈ G.edgeSet :=
      hold e (p.edges_subset_edgeSet he) (fun h => hmem (h ▸ he))
    intro _
    refine ⟨a,p.transfer G hedge,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
    · exact hp.isCycle.transfer hedge
    · simpa using hp.length_eq

end TightBipartite

namespace TightMatrix
open SimpleGraph Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private def graph (R : X → Finset Y) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x,.inr y | .inr y,.inl x => y ∈ R x
    | _,_ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro v; cases v <;> exact id⟩

private def leftSide (X Y : Type*) [Fintype X] : Finset (X ⊕ Y) := univ.map .inl
private def rightSide (X Y : Type*) [Fintype Y] : Finset (X ⊕ Y) := univ.map .inr

omit [DecidableEq X] [DecidableEq Y] in
private theorem bipart (R : X → Finset Y) :
    (graph R).IsBipartiteWith (leftSide X Y : Set (X ⊕ Y)) (rightSide X Y : Set (X ⊕ Y)) := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro (x|y) <;> simp [leftSide,rightSide, Function.Embedding.inl_apply,Function.Embedding.inr_apply]
  · rintro (x|y) (x'|y') <;> simp [graph,leftSide,rightSide,Function.Embedding.inl_apply,Function.Embedding.inr_apply]

private def col (R : X → Finset Y) (y : Y) := (univ.filter fun x => y ∈ R x).card

omit [DecidableEq X] [DecidableEq Y] in
private theorem row_degree (R : X → Finset Y) [DecidableRel (graph R).Adj] (x : X) :
    ((graph R).neighborFinset (.inl x)).card=(R x).card := by
  classical
  have h : (graph R).neighborFinset (.inl x)=(R x).map .inr := by
    ext z; rw [SimpleGraph.mem_neighborFinset]; cases z <;> simp [graph,Function.Embedding.inr_apply]
  rw [h,card_map]

omit [DecidableEq X] in
private theorem col_degree (R : X → Finset Y) [DecidableRel (graph R).Adj] (y : Y) :
    ((graph R).neighborFinset (.inr y)).card=col R y := by
  classical
  have h : (graph R).neighborFinset (.inr y)=(univ.filter fun x => y ∈ R x).map .inl := by
    ext z; rw [SimpleGraph.mem_neighborFinset]; cases z <;> simp [graph,Function.Embedding.inl_apply]
  rw [h,card_map]; rfl

private def blocks (e : X ≃ Y) (l : List X) : List (X ⊕ Y) :=
  l.flatMap (fun z => [Sum.inr (e z), Sum.inl z])

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem left_blocks (e : X ≃ Y) (l : List X) (x : X) :
    Sum.inl x ∈ blocks e l ↔ x ∈ l := by simp [blocks]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem right_blocks (e : X ≃ Y) (l : List X) (x : X) :
    Sum.inr (e x) ∈ blocks e l ↔ x ∈ l := by simp [blocks,eq_comm]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem nodup_blocks (e : X ≃ Y) {l : List X} (h : l.Nodup) : (blocks e l).Nodup := by
  induction l with
  | nil => simp [blocks]
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    change (Sum.inr (e x) :: Sum.inl x :: blocks e l).Nodup
    simp [List.nodup_cons,left_blocks,right_blocks,hx,ih ht]

/-- The explicit alternating cycle of the complete balanced matrix. -/
private theorem complete (heq : Fintype.card X=Fintype.card Y) (hsz : 2≤Fintype.card X)
    (R : X → Finset Y) (hfull : ∀ x, R x=univ) : (graph R).IsHamiltonian := by
  classical
  let e := Fintype.equivOfCardEq heq
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card X by omega)
  let l := (univ.erase z).toList
  let M := Sum.inl z :: (blocks e l ++ [Sum.inr (e z)])
  have hchain (a : X) (t : List X) :
      (Sum.inl a :: (blocks e t ++ [Sum.inr (e z)])).IsChain (graph R).Adj := by
    induction t generalizing a with
    | nil => simp [blocks,graph,hfull]
    | cons u t ih =>
      change (Sum.inl a :: Sum.inr (e u) :: Sum.inl u :: (blocks e t ++ [Sum.inr (e z)])).IsChain _
      exact List.isChain_cons_cons.mpr ⟨by simp [graph,hfull],
        List.isChain_cons_cons.mpr ⟨by simp [graph,hfull], ih u⟩⟩
  have hzn : z∉l := by simp [l]
  have hnod : M.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [left_blocks,hzn], List.nodup_append.mpr ⟨nodup_blocks e (nodup_toList _),
      by simp,?_⟩⟩
    intro x hx y hy he
    have hy' : y=Sum.inr (e z) := by simpa using hy
    rw [he,hy'] at hx
    exact hzn ((right_blocks e l z).mp hx)
  have hall (v : X ⊕ Y) : v ∈ M := by
    rcases v with x|y
    · by_cases hx : x=z <;> simp [M,left_blocks,l,hx]
    · obtain ⟨x,rfl⟩ := e.surjective y
      by_cases hx : x=z <;> simp [M,right_blocks,l,hx]
  have hne : M ≠ [] := by simp [M]
  let p := Walk.ofSupport M hne (hchain z l)
  have hp : p.IsHamiltonian := (Walk.IsPath.mk' (by
    simpa only [p,Walk.support_ofSupport] using hnod)).isHamiltonian_of_mem (fun x => by
      simpa only [p,Walk.support_ofSupport] using hall x)
  have hhd : M.head hne=Sum.inl z := by simp [M]
  have htl : M.getLast hne=Sum.inr (e z) := by simp [M]
  apply TightBipartite.close_path (leftSide X Y) (rightSide X Y) (bipart R)
    (by rw [Fintype.card_sum]; omega) (a := M.head hne) (b := M.getLast hne)
    (by rw [hhd]; simp [leftSide,Function.Embedding.inl_apply])
    (by rw [htl]; simp [rightSide,Function.Embedding.inr_apply]) ?_ p hp
  rw [hhd,htl,row_degree,col_degree,hfull]
  simp [leftSide,col,hfull]
  omega

open scoped Sym2 in
/-- Saturate the one-edge rule using a maximal nonhamiltonian supermatrix. -/
private theorem of_closed (R : X → Finset Y) (heq : Fintype.card X=Fintype.card Y)
    (hsz : 2≤Fintype.card X)
    (h : ∀ T : X → Finset Y, (∀ i, R i ⊆ T i) →
      (∀ i j, j ∉ T i → (T i).card+col T j ≤ Fintype.card X) →
      ∀ i, T i=univ) : (graph R).IsHamiltonian := by
  classical
  by_contra hn
  let cand := (univ : Finset (X → Finset Y)).filter
    fun T => (∀ i, R i ⊆ T i) ∧ ¬ (graph T).IsHamiltonian
  have hR : R ∈ cand := mem_filter.mpr ⟨mem_univ _, fun _ => Subset.rfl,hn⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image cand (fun T => ∑ x, (T x).card) ⟨R,hR⟩
  obtain ⟨hsup,hbad⟩ := (mem_filter.mp ht).2
  apply hbad (complete heq hsz T (h T hsup ?_))
  intro i j hmiss
  by_contra! hqual
  let T' := Function.update T i (insert j (T i))
  have hplus : ∀ x, T x ⊆ T' x := by
    intro x; by_cases hx : x=i
    · subst x; simp [T']
    · simp [T',Function.update_of_ne hx]
  have hg : (graph T').IsHamiltonian := by
    by_contra hh
    have hm := hmax T' (mem_filter.mpr ⟨mem_univ _,fun x => (hsup x).trans (hplus x), hh⟩)
    have hs : ∑ x, (T x).card < ∑ x, (T' x).card := by
      apply sum_lt_sum (fun x _ => card_le_card (hplus x))
      exact ⟨i,mem_univ _,by simp [T',hmiss]⟩
    omega
  apply hbad
  apply TightBipartite.undo_edge (leftSide X Y) (rightSide X Y) (bipart T)
    (by rw [Fintype.card_sum]; omega) (a := Sum.inl i) (b := Sum.inr j)
    (by simp [leftSide,Function.Embedding.inl_apply]) (by simp [rightSide,Function.Embedding.inr_apply])
    (by simpa only [row_degree,col_degree,leftSide,card_map,card_univ] using hqual) ?_ hg
  intro edge
  induction edge using Sym2.inductionOn with
  | _ z v =>
    rcases z with x|y <;> rcases v with x'|y'
    · simp [graph]
    · change y' ∈ T' x → _ → y' ∈ T x
      by_cases hx : x=i
      · subst x
        simp only [T',Function.update_self,mem_insert]
        rintro (rfl|hy) hh
        · exact (hh rfl).elim
        · exact hy
      · simp [T',Function.update_of_ne hx]; tauto
    · change y ∈ T' x' → _ → y ∈ T x'
      by_cases hx : x'=i
      · subst x'
        simp only [T',Function.update_self,mem_insert]
        rintro (rfl|hy) hh
        · exact (hh Sym2.eq_swap).elim
        · exact hy
      · simp [T',Function.update_of_ne hx]; tauto
    · simp [graph]

end TightMatrix

namespace TightMatrix
open SimpleGraph Finset TightIncidence
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

private def augment (row : U → Finset I) : Option U → Finset I
  | none => univ
  | some u => row u

private def someEmb (U : Type*) : U ↪ Option U := ⟨some, fun _ _ => Option.some.inj⟩

omit [Fintype U] [DecidableEq U] in
private theorem someEmb_apply (u : U) : someEmb U u = some u := rfl

private theorem aug_col (row : U → Finset I) (x : I) :
    col (augment row) x = col row x+1 := by
  classical
  let F := (univ.filter fun i : U => x ∈ row i)
  have he : (univ.filter fun i : Option U => x ∈ augment row i) =
      insert none (F.map (someEmb U)) := by
    ext i
    simp only [F,mem_filter,mem_univ,true_and,mem_insert,mem_map,someEmb_apply]
    cases i <;> simp [augment]
  have hnone : none ∉ F.map (someEmb U) := by simp [someEmb_apply]
  change (univ.filter fun i : Option U => x ∈ augment row i).card = F.card+1
  rw [he,card_insert_of_notMem hnone,card_map]

end TightMatrix
section
open SimpleGraph Finset Graph199

private theorem extract {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] [Nontrivial I] {G : SimpleGraph V}
    (U : Finset V) (C : I → Set V)
    (hCn : ∀ i, (C i).Nonempty)
    (hCo : ∀ i x, x ∈ C i → x ∉ U)
    (hCc : ∀ x ∉ U, ∃ i, x ∈ C i)
    (hCs : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (hconn : ∀ i, (G.induce (C i)).Connected) (hG : G.Connected)
    (hk : 0<vertexConnectivity G) (ht : largestInducedTreeSize G-2 ≤ vertexConnectivity G) :
    ∃ R : U → Finset I, (∀ u i, i ∈ R u ↔ ∃ x ∈ C i, G.Adj u.val x) ∧
      (∀ x, vertexConnectivity G ≤ (univ.filter fun i => x ∈ R i).card) ∧
      (∀ u, (R u).card ≤ vertexConnectivity G+1) ∧
      (∀ u v, u ≠ v → (R u).card=vertexConnectivity G+1 →
        (vertexConnectivity G≤(R v).card ∨ ¬Disjoint (R u) (R v)) →
        ((R v).card+2)/2 ≤ (R u ∩ R v).card) := by
  classical
  obtain ⟨R,hR,hcol,hrow,hdist⟩ := separator_incidence_partial U C hCn hCo hCc
    (fun he hx hy => hCs he hx hy) ht
  let Ksep := G.induce (U : Set V)
  let H := separatorCompatibility Ksep R
  have hcompat (u v : U) (huv : u ≠ v) (h : Ksep.Adj u v ∨ (R u ∩ R v).Nonempty) :
      ((R u \ R v) ∪ (R v \ R u)).card ≤ vertexConnectivity G := by
    apply hdist u v huv
    rcases h with h | ⟨i,hi⟩
    · exact Or.inl h
    · obtain ⟨hu,hv⟩ := mem_inter.mp hi
      exact Or.inr ⟨i,hconn i,(hR u i).mp hu,(hR v i).mp hv⟩
  have hlabel (x : V) : ∃ u : U, (x ∈ U → u.val = x) ∧
      (∀ i, x ∈ C i → i ∈ R u) := by
    by_cases hxu : x ∈ U
    · exact ⟨⟨x,hxu⟩,fun _ => rfl,fun i h => (hCo i x h hxu).elim⟩
    · obtain ⟨i,hi⟩ := hCc x hxu
      have hpos := hk.trans_le (hcol i)
      obtain ⟨u,hu⟩ := card_pos.mp hpos
      have hu' := (mem_filter.mp hu).2
      refine ⟨u,fun h => (hxu h).elim,?_⟩
      intro j hj
      have he : i = j := by
        by_contra h
        exact (hCs h hi hj).1 rfl
      exact he ▸ hu'
  choose f hf using hlabel
  have hedge (x y : V) (he : G.Adj x y) :
      Ksep.Adj (f x) (f y) ∨ (R (f x) ∩ R (f y)).Nonempty := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · exact Or.inl (by change G.Adj (f x).val (f y).val; rwa [(hf x).1 hx,(hf y).1 hy])
      · obtain ⟨i,hi⟩ := hCc y hy
        have hm := (hf y).2 i hi
        have hn : i ∈ R (f x) := (hR _ _).mpr ⟨y,hi,by rwa [(hf x).1 hx]⟩
        exact Or.inr ⟨i,mem_inter.mpr ⟨hn,hm⟩⟩
    · obtain ⟨i,hi⟩ := hCc x hx
      have hm := (hf x).2 i hi
      by_cases hy : y ∈ U
      · have hn : i ∈ R (f y) := (hR _ _).mpr ⟨x,hi,by rw [(hf y).1 hy]; exact he.symm⟩
        exact Or.inr ⟨i,mem_inter.mpr ⟨hm,hn⟩⟩
      · obtain ⟨j,hj⟩ := hCc y hy
        have hij : i = j := by
          by_contra hn
          exact (hCs hn hi hj).2 he
        subst j
        exact Or.inr ⟨i,mem_inter.mpr ⟨hm,(hf y).2 i hj⟩⟩
  have hreach (u v : U) : H.Reachable u v := by
    have hf' (x : U) : f x.val = x := Subtype.ext ((hf x.val).1 x.property)
    have hh {x y : V} (h : Relation.ReflTransGen G.Adj x y) :
        H.Reachable (f x) (f y) := by
      induction h with
      | refl => exact Reachable.rfl
      | @tail a b _ hab ih =>
        by_cases he : f a = f b
        · exact he ▸ ih
        · exact ih.trans (show H.Adj (f a) (f b) from ⟨he,hedge a b hab⟩).reachable
    have h := hh ((G.reachable_iff_reflTransGen _ _).mp (hG u.val v.val))
    rwa [hf',hf'] at h
  have hoverlap (a b : U) (ha : (R a).card = vertexConnectivity G + 1)
      (hb : vertexConnectivity G ≤ (R b).card) : (R a ∩ R b).Nonempty := by
    by_contra! hn
    have hdisj : Disjoint (R a) (R b) := disjoint_iff_inter_eq_empty.mpr hn
    have hlarge : 2 * vertexConnectivity G < (R a).card + (R b).card := by omega
    obtain ⟨hne, hnot, hno2⟩ :=
      distant_rows_of_disjoint_large_sets R Ksep _ hcompat hdisj hlarge
    have hdl := connector_dist_ge_three (hreach a b) hne hnot hno2
    obtain ⟨d, center, hde, hf, hl, hstep, hgap⟩ :=
      separator_shortest_connector Ksep R (hreach a b)
    have hd : 3 ≤ d := hde.symm ▸ hdl
    have profile : DistantRowConnector G U C R d center :=
      ⟨hCn, hCo, hCc, @hCs, hconn, hR, hcol, hrow, hcompat, hd,
       hf.symm ▸ ha, hl.symm ▸ hb, hf.symm ▸ hl.symm ▸ hdisj, hstep, hgap⟩
    have ht' := large_tree_of_distant_row_profile profile
    omega
  refine ⟨R,hR,hcol,hrow,?_⟩
  · intro u v huv hfull hhigh
    have hn : (R u ∩ R v).Nonempty := by
      rcases hhigh with h | h
      · exact hoverlap u v hfull h
      · exact not_disjoint_iff_nonempty_inter.mp h
    have hb := hcompat u v huv (Or.inr hn)
    have hdis : Disjoint (R u \ R v) (R v \ R u) :=
      disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
    rw [card_union_of_disjoint hdis] at hb
    have h₁ := card_sdiff_add_card_inter (R u) (R v)
    have h₂ := card_sdiff_add_card_inter (R v) (R u)
    rw [inter_comm (R v)] at h₂
    omega

end
namespace TightIncidence
open Finset
variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
    {row : U → Finset I} {k r : ℕ}

private theorem full_neighbor (P : Profile row k r) (B : Metrics P) (x : I) :
    ∃ i ∈ P.F, x ∈ row i := by
  have := P.full_cover x
  have := B.nonfull
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (P.F.filter fun i => x ∈ row i).card by omega)
  exact ⟨i,mem_filter.mp hi⟩

/-- A low row uses some of the intersection budget of a full row.
This strict version lets us reserve just one row for arbitrary ports. -/
private theorem low_strict (P : Profile row k r) (B : Metrics P) (hk : 3 ≤ k)
    (hff : ∀ i ∈ P.F, ∀ j ∈ P.F, i ≠ j → k+1-k/2 ≤ (row i ∩ row j).card) :
    P.L+3 ≤ k := by
  by_contra! h
  have hf := P.full_count
  obtain ⟨j,hj⟩ : P.Lo.Nonempty := by
    by_contra hn
    have he := P.deficit
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (row j).card by have := B.min_size j; omega)
  obtain ⟨i,hi,hix⟩ := full_neighbor P B x
  have hp : 0 < ∑ t ∈ P.Lo, (row i ∩ row t).card :=
    lt_of_lt_of_le (card_pos.mpr ⟨x,mem_inter.mpr ⟨hix,hx⟩⟩)
      (single_le_sum (f := fun t => (row i ∩ row t).card) (fun _ _ => Nat.zero_le _) hj)
  have hffb : (P.F.erase i).card*(k+1-k/2) ≤ ∑ j ∈ P.F.erase i, (row i ∩ row j).card := calc
    _ = ∑ _j ∈ P.F.erase i, (k+1-k/2) := by simp
    _ ≤ _ := sum_le_sum (fun j hj => hff i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
  have hx := P.fixed i hi
  have hc := card_erase_add_one hi
  have h2a := Nat.mul_le_mul_left (P.F.erase i).card (show k+2≤2*(k+1-k/2) by omega)
  have h2b := Nat.mul_le_mul_left P.N.card (show k+1≤2*(k/2+1) by omega)
  have hk2 : 2*k-1+1=2*k := by omega
  have h7 : k*(P.F.card+P.N.card)+P.N.card+2*P.L+2 ≤ k*(2*k-1) := by
    nlinarith only [hffb, hx, hf, hc, h2a, h2b, congrArg (fun t : ℕ => k*t) hc,
      congrArg (fun t : ℕ => k*t) hk2, hp]
  have hsum : 2*k-2 ≤ P.F.card+P.N.card := by omega
  have hm := Nat.mul_le_mul_left k hsum
  have ht : 2*k-2+1=2*k-1 := by omega
  nlinarith only [h7, hm, congrArg (fun t : ℕ => k*t) ht, h, hk, Nat.zero_le P.N.card]

private theorem limits (row : U → Finset I) (k r : ℕ) (hk : 2 ≤ k)
    (hI : r ≤ Fintype.card I) (hU : Fintype.card U+1=r)
    (hcol : ∀ x, k ≤ (univ.filter fun i => x ∈ row i).card)
    (hrow : ∀ i, (row i).card ≤ k+1)
    (hov : ∀ i j, i≠j → (row i).card=k+1 →
      (k≤(row j).card ∨ ¬Disjoint (row i) (row j)) → ((row j).card+2)/2≤(row i ∩ row j).card) :
    ∃ P : Profile row k r, Metrics P ∧ Fintype.card I=r ∧ r ≤ 2*k+1 ∧
      (∀ i j, i ≠ j → (k+1-(row i).card)+(k+1-(row j).card) < k) := by
  obtain ⟨P⟩ := exists_profile row k r hI hU hcol hrow
    (fun i j hi hj => by
      have hne : i≠j := fun he => by subst j; omega
      have hb := hov i j hne hi (Or.inl hj.ge)
      omega)
  have ff : ∀ i ∈ P.F, ∀ j ∈ P.F, i ≠ j → k+1-k/2 ≤ (row i ∩ row j).card := by
    intro i hi j hj hn
    have hi' := (P.full i).mp hi
    have hj' := (P.full j).mp hj
    have h := hov i j hn hi' (Or.inl (by omega))
    omega
  have B := metrics P hk ff
  have hf := P.full_count
  have hc := P.counts
  have hb := B.row_budget
  have he : P.e < k := by
    by_contra! h
    have ht := Nat.mul_le_mul_left k (show 2*k-1+1 ≤ P.F.card+P.N.card by omega)
    rw [Nat.mul_add,Nat.mul_one] at ht
    omega
  have eq : Fintype.card I=r := by
    by_contra hn
    have hm := Nat.mul_le_mul_right k (show 1 ≤ Fintype.card I-r by omega)
    rw [one_mul] at hm
    have := P.extra
    omega
  refine ⟨P,B,eq,?_,?_⟩
  · by_cases h : 3 ≤ k
    · exact independent_bound P h eq hov
    have := B.nonfull
    have := B.low_budget
    have hl : P.L = 0 := by by_contra hh; have := B.low_budget (by omega); omega
    omega
  intro i j hn
  by_cases h : 3 ≤ k
  · have hl := low_strict P B h ff
    let d (u : U) := k-(row u).card
    have hd : ∑ u, d u = P.L := by
      rw [← P.deficit]
      apply (sum_subset (subset_univ P.Lo) ?_).symm
      intro u _ hu
      have := (P.low u).not.mp hu
      dsimp [d]; omega
    have hh := sum_le_sum_of_subset (f := d) (subset_univ ({i,j} : Finset U))
    rw [hd,sum_pair hn] at hh
    dsimp [d] at hh
    omega
  · have hz := B.nonfull
    have alld (u : U) : (row u).card = k+1 := by
      have hn' : u ∉ P.N := fun h => by have := card_pos.mpr ⟨u,h⟩; omega
      have hl' : u ∉ P.Lo := fun h => by have := card_pos.mpr ⟨u,h⟩; omega
      have := (P.low u).not.mp hl'
      have := (P.near u).not.mp hn'
      have := hrow u
      omega
    rw [alld i, alld j]; omega

end TightIncidence
namespace TightMatrix
open Finset SimpleGraph TightIncidence
variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

private theorem small_loss {D E : U → ℕ} {k : ℕ} {p : U}
    (total : ∑ i, D i ≤ k) (loss : ∀ i, E i ≤ D i) (hp : E p = 0) :
    (∑ i, E i) + D p ≤ k := by
  have h := sum_le_sum (s := univ.erase p) (fun i _ => loss i)
  rw [← add_sum_erase univ E (mem_univ p),hp,zero_add]
  rw [← add_sum_erase univ D (mem_univ p)] at total
  omega

private theorem fill_full (row S : U → Finset I) (k r : ℕ)
    (hI : Fintype.card I=r) (hU : Fintype.card U+1=r)
    (hcol : ∀ x, k≤col row x) (hr : r≤2*k+1)
    (hl : (∑ i, (row i \ S i).card) < k)
    (T : Option U → Finset I) (hsup : ∀ i, augment S i ⊆ T i)
    (hclosed : ∀ i j, j ∉ T i → (T i).card+col T j ≤ Fintype.card (Option U))
    (u : U) (hu : k+1 ≤ (S u).card) : T (some u)=univ := by
  classical
  let M := (T (some u))ᶜ
  let E (i : U) := row i \ S i
  have hX : Fintype.card (Option U)=r := by simpa using hU
  have hdeg : (S u).card ≤ (T (some u)).card := card_le_card (hsup (some u))
  have hm : M.card+(T (some u)).card=r := (card_compl_add_card _).trans hI
  by_contra hn
  have hpos : 1 ≤ M.card := by
    have hh := card_lt_card (ssubset_univ_iff.mpr hn)
    rw [card_univ] at hh
    omega
  have cost (x : I) (hx : x ∈ M) : k+1-M.card ≤ col E x := by
    have hc := hclosed (some u) x (mem_compl.mp hx)
    have hsub : (univ.filter fun i => x ∈ augment row i) ⊆
        (univ.filter fun i => x ∈ T i) ∪ (univ.filter fun i => x ∈ E i).map (someEmb U) := by
      intro i hi
      by_cases h : x ∈ T i
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      cases i with
      | none => exact (h (hsup _ (mem_univ _))).elim
      | some i =>
        exact mem_union_right _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
          mem_sdiff.mpr ⟨(mem_filter.mp hi).2,fun ha => h (hsup (some i) ha)⟩⟩,rfl⟩)
    have hc' := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_map] at hc'
    change col (augment row) x ≤ col T x + col E x at hc'
    rw [aug_col] at hc'
    have := hcol x
    omega
  have hb : M.card*(k+1-M.card) < k := calc
    _ = ∑ _x ∈ M, (k+1-M.card) := by simp
    _ ≤ ∑ x ∈ M, col E x := sum_le_sum cost
    _ = ∑ i, (E i ∩ M).card := (TightRows.area univ E M).symm
    _ ≤ ∑ i, (E i).card := sum_le_sum (fun _ _ => card_le_card inter_subset_left)
    _ < _ := hl
  have h1 : M.card ≤ k := by omega
  have h2 : k+1-M.card+M.card = k+1 := by omega
  have h3 := Nat.zero_le ((M.card-1)*(k-M.card))
  have h4 : M.card-1+1=M.card := by omega
  have h5 : k-M.card+1=k+1-M.card := by omega
  nlinarith only [h2,hb,h3,h4,h5,congrArg (fun t => t*(k-M.card)) h4,congrArg (fun t => M.card*t) h5]

private theorem trimmed_cycle (row S : U → Finset I) (k r : ℕ) (hk : 2≤k)
    (hI : Fintype.card I=r) (hU : Fintype.card U+1=r)
    (P : Profile row k r) (B : Metrics P)
    (hcol : ∀ x, k≤col row x) (hr : r≤2*k+1)
    (pair : ∀ i j, i ≠ j → (k+1-(row i).card)+(k+1-(row j).card) < k)
    (p : U) (maxp : ∀ i, k+1-(row i).card ≤ k+1-(row p).card)
    (hp : S p = row p) (loss : ∀ i, (row i \ S i).card ≤ k+1-(row i).card) :
    (graph (augment S)).IsHamiltonian := by
  classical
  have hf := P.full_count
  have hc := P.counts
  have hkq := B.nonfull
  have hX : Fintype.card (Option U)=r := by simpa using hU
  apply of_closed _ (hX.trans hI.symm) (by omega)
  intro T hsup hclosed
  have hnone : T none=univ := eq_univ_of_forall (fun y => hsup none (mem_univ y))
  let D (i : U) := k+1-(row i).card
  let E (i : U) := (row i \ S i).card
  have ht : ∑ i, D i ≤ k := by
    have := P.total_deficit
    unfold D
    omega
  have he : E p = 0 := by simp [E,hp]
  have hdel : (∑ i, E i)+D p ≤ k := small_loss ht loss he
  have hl : (∑ i, E i) < k := by
    by_cases h : 0 < D p
    · omega
    have hz : ∑ i, E i = 0 := sum_eq_zero (fun i _ => by
      have h₁ : E i ≤ D i := loss i
      have h₂ : D i ≤ D p := maxp i
      omega)
    omega
  have hbound (i : U) : k+1 ≤ (S i).card + D i + E i := by
    have := card_sdiff_add_card_inter (row i) (S i)
    have : (row i ∩ S i).card ≤ (S i).card := card_le_card inter_subset_right
    unfold D E
    omega
  have hmin (i : U) : 2 ≤ (S i).card := by
    by_cases h : i = p
    · rw [h,hp]; exact B.min_size p
    have ha : D i + D p < k := pair i p h
    have hb : E i ≤ D i := loss i
    have hc' : D i ≤ D p := maxp i
    have := hbound i
    omega
  have hfull (i) (hi : i ∈ P.F) : T (some i)=univ := by
    apply fill_full row S k r hI hU hcol hr hl T hsup hclosed
    have hz : D i = 0 := by simp [D,(P.full i).mp hi]
    have := hbound i
    have : E i ≤ D i := loss i
    omega
  let J := univ.filter fun i : U => T (some i) ≠ univ
  have hJ (i) : i ∈ J ↔ T (some i) ≠ univ := by simp [J]
  have hsub : J ⊆ univ \ P.F := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (hJ i).mp hi (hfull i hh)⟩
  have hjmax : J.card ≤ k-2 := by
    have hcut := card_sdiff_add_card_eq_card (subset_univ P.F)
    rw [card_univ] at hcut
    have hle := card_le_card hsub
    omega
  have hcover (y : I) : r ≤ col T y + J.card := by
    have hdis : (univ : Finset (Option U)) ⊆
        (univ.filter fun i => y ∈ T i) ∪ J.map (someEmb U) := by
      intro i _
      cases i with
      | none => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hnone.symm ▸ mem_univ y⟩)
      | some i =>
        by_cases h : y ∈ T (some i)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
        · exact mem_union_right _ (mem_map.mpr ⟨i,(hJ i).mpr (fun he => h (he.symm ▸ mem_univ y)),rfl⟩)
    have hc' := (card_le_card hdis).trans (card_union_le _ _)
    rw [card_univ,card_map,hX] at hc'
    exact hc'
  have hsmall (i) (hi : i ∈ J) : (S i).card ≤ J.card := by
    obtain ⟨y,hy⟩ : ∃ y, y ∉ T (some i) := by
      by_contra! hh; exact (hJ i).mp hi (eq_univ_of_forall hh)
    have hcl := hclosed (some i) y hy
    have hcov := hcover y
    have hi' : (S i).card ≤ (T (some i)).card := card_le_card (hsup (some i))
    omega
  have hz : J.card = 0 := by
    by_contra h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
    have h2 : 2 ≤ J.card := (hmin i).trans (hsmall i hi)
    have hcst : J.card*(k+1-J.card) ≤ (∑ i ∈ J, D i)+(∑ i ∈ J, E i) := calc
      _ = ∑ _i ∈ J, (k+1-J.card) := by simp
      _ ≤ ∑ i ∈ J, (D i + E i) := sum_le_sum (fun i hi => by
        have := hbound i
        have := hsmall i hi
        omega)
      _ = _ := sum_add_distrib
    have hbot : 2*k ≤ J.card*(k+1-J.card)+2 := by
      have h₁ : J.card-2+2=J.card := by omega
      have h₂ : k+1-J.card=k-1-J.card+2 := by omega
      have h₃ : k-1-J.card+J.card+1=k := by omega
      nlinarith only [h₃, Nat.zero_le ((J.card-2)*(k-1-J.card)),
        congrArg (fun t => t*(k-1-J.card)) h₁,congrArg (fun t => J.card*t) h₂]
    have hDJ : ∑ i ∈ J, D i ≤ ∑ i, D i := sum_le_sum_of_subset (subset_univ J)
    have hEJ : ∑ i ∈ J, E i ≤ ∑ i, E i := sum_le_sum_of_subset (subset_univ J)
    by_cases hp' : p ∈ J
    · have := hsmall p hp'
      have := hbound p
      omega
    have hsub' : J ⊆ univ.erase p :=
      fun x hx => mem_erase.mpr ⟨fun he' => hp' (he' ▸ hx),mem_univ x⟩
    have hD' : ∑ i ∈ J, D i ≤ ∑ i ∈ univ.erase p, D i := sum_le_sum_of_subset hsub'
    have ht' := ht
    rw [← add_sum_erase univ D (mem_univ p)] at ht'
    have hmax : D p ≤ 1 := by omega
    have hcard : ∑ i ∈ J, D i ≤ J.card := calc
      _ ≤ ∑ _i ∈ J, (1 : ℕ) := sum_le_sum (fun i _ => (maxp i).trans hmax)
      _ = _ := by simp
    omega
  rintro (_|i)
  · exact hnone
  · by_contra hn
    have hpos := card_pos.mpr (show J.Nonempty from ⟨i,(hJ i).mpr hn⟩)
    omega

end TightMatrix

section
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}

/-- Choose a representative from each touched clique. A partial incidence
allows a second vertex as a leaf at its representative. -/
private theorem arm_count (v : V) (C : I → Set V)
    (out : ∀ i, v ∉ C i)
    (sep : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (cl : ∀ i x y, x ∈ C i → y ∈ C i → x ≠ y → G.Adj x y)
    (R S : Finset I) (sub : S ⊆ R)
    (hit : ∀ i ∈ R, ∃ x ∈ C i, G.Adj v x)
    (miss : ∀ i ∈ S, ∃ y ∈ C i, ¬ G.Adj v y) :
    R.card + S.card + 1 ≤ G.largestInducedTreeSize := by
  have grow (T : Finset I) (hT : T ⊆ R) :
      ∃ B : Finset V, v ∈ B ∧ (G.induce (B : Set V)).IsTree ∧
        (∀ x ∈ B, x = v ∨ ∃ i ∈ T, x ∈ C i) ∧ B.card = T.card + (T ∩ S).card + 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨{v},by simp,tree_singleton v,by simp,by simp⟩
    | @insert i T hn ih =>
      obtain ⟨B,hv,ht,loc,sz⟩ := ih ((subset_insert _ _).trans hT)
      obtain ⟨x,hx,ha⟩ := hit i (hT (mem_insert_self _ _))
      have away {y : V} (hy : y ∈ C i) (z : V) (hz : z ∈ B) :
          y ≠ z ∧ (G.Adj y z → z = v) := by
        rcases loc z hz with rfl | ⟨j,hj,hz'⟩
        · exact ⟨fun h => out i (h ▸ hy),fun _ => rfl⟩
        · have h := sep (show i ≠ j from fun he => hn (he.symm ▸ hj)) hy hz'
          exact ⟨h.1,fun e => (h.2 e).elim⟩
      have nx : x ∉ B := fun h => (away hx _ h).1 rfl
      have t := ht.induce_insert_of_unique_adj nx hv ha.symm (fun z hz => (away hx z hz).2)
      have loc' : ∀ z ∈ insert x B, z = v ∨ ∃ j ∈ insert i T, z ∈ C j := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact .inr ⟨i,mem_insert_self _ _,hx⟩
        rcases loc z hz with h | ⟨j,hj,hz'⟩
        · exact .inl h
        · exact .inr ⟨j,mem_insert_of_mem hj,hz'⟩
      by_cases hi : i ∈ S
      · obtain ⟨y,hy,hm⟩ := miss i hi
        have ne : y ≠ x := by rintro rfl; contradiction
        have ny : y ∉ insert x B := fun h =>
          (away hy _ ((mem_insert.mp h).resolve_left ne)).1 rfl
        have t' := t.induce_insert_of_unique_adj ny (mem_insert_self _ _) (cl i y x hy hx ne) (by
          intro z hz he
          rcases mem_insert.mp hz with rfl | hz
          · rfl
          · exact (hm (((away hy z hz).2 he) ▸ he.symm)).elim)
        refine ⟨_,mem_insert_of_mem (mem_insert_of_mem hv),t',?_,?_⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact .inr ⟨i,mem_insert_self _ _,hy⟩
          exact loc' z hz
        · have eq : insert i T ∩ S = insert i (T ∩ S) := by
            ext a; by_cases h : a = i <;> simp [h,hi]
          rw [card_insert_of_notMem ny,card_insert_of_notMem nx,card_insert_of_notMem hn,eq,
            card_insert_of_notMem (fun h => hn (mem_inter.mp h).1)]
          omega
      · refine ⟨_,mem_insert_of_mem hv,t,loc',?_⟩
        have eq : insert i T ∩ S = T ∩ S := by
          ext a; by_cases h : a = i <;> simp [h,hi]
        rw [card_insert_of_notMem nx,card_insert_of_notMem hn,eq]
        omega
  obtain ⟨B,_,h,_,sz⟩ := grow R Subset.rfl
  rw [inter_eq_right.mpr sub] at sz
  exact sz ▸ card_le_largestInducedTreeSize h

end

section
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem ports (B : Set V) (P Q : V → Prop)
    (hp : ∃ x ∈ B, P x) (hq : ∃ x ∈ B, Q x)
    (h : (∀ x ∈ B, P x) ∨ (∀ x ∈ B, Q x)) :
    ∃ b c, b ∈ B ∧ c ∈ B ∧ P b ∧ Q c ∧ (b ≠ c ∨ B = {b}) := by
  obtain ⟨b,hb,hpb⟩ := hp
  obtain ⟨c,hc,hqc⟩ := hq
  by_cases e : b = c
  · subst c
    by_cases hs : B = {b}
    · exact ⟨b,b,hb,hb,hpb,hqc,.inr hs⟩
    obtain ⟨y,hy,hn⟩ : ∃ y ∈ B, y ≠ b := by
      by_contra! bad
      exact hs (Set.ext fun y => ⟨bad y,fun h => (show y=b from h).symm ▸ hb⟩)
    rcases h with h | h
    · exact ⟨y,b,hy,hb,h y hy,hqc,.inl hn⟩
    · exact ⟨b,y,hb,hy,hpb,h y hy,.inl hn.symm⟩
  exact ⟨b,c,hb,hc,hpb,hqc,.inl e⟩

omit [Fintype V] [DecidableEq V] in
private theorem chain_of_clique (A : Set V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (L : List V) (hn : L.Nodup) (hmem : ∀ x ∈ L, x ∈ A) : L.IsChain G.Adj := by
  apply List.Pairwise.isChain
  apply List.pairwise_iff_get.mpr
  intro i j hij
  exact hA _ (hmem _ (List.get_mem _ _)) _ (hmem _ (List.get_mem _ _))
    (List.pairwise_iff_get.mp hn i j hij)


private theorem clique_path (B : Set V) (P Q : V → Prop)
    (cl : ∀ x y, x ∈ B → y ∈ B → x ≠ y → G.Adj x y)
    (hp : ∃ x ∈ B, P x) (hq : ∃ x ∈ B, Q x)
    (h : (∀ x ∈ B, P x) ∨ (∀ x ∈ B, Q x)) :
    ∃ (M : List V), ∃ b c, M.Nodup ∧ (∀ x, x ∈ M ↔ x ∈ B) ∧ M.IsChain G.Adj ∧
      M.head? = some b ∧ M.getLast? = some c ∧ P b ∧ Q c := by
  classical
  obtain ⟨b,c,hb,hc,hpb,hqc,hbc⟩ := ports B P Q hp hq h
  have hM : ∃ M : List V, M.Nodup ∧ (∀ x, x ∈ M ↔ x ∈ B) ∧
      M.head? = some b ∧ M.getLast? = some c := by
    rcases hbc with hn | hs
    · let M := b :: ((B.toFinset.erase b |>.erase c).toList ++ [c])
      refine ⟨M, ?_, ?_, by simp [M], ?_⟩
      · apply List.nodup_cons.mpr
        refine ⟨by simp [hn], List.nodup_append.mpr ⟨nodup_toList _, by simp, ?_⟩⟩
        intro x hx y hy
        have hyc : y = c := by simpa using hy
        subst y
        exact (mem_erase.mp (mem_toList.mp hx)).1
      · intro x
        by_cases hxb : x = b
        · simp [M, hxb, hb]
        by_cases hxc : x = c
        · simp [M, hxc, hc]
        · simp [M, hxb, hxc]
      · change ((b :: ((B.toFinset.erase b).erase c).toList) ++ [c]).getLast? = some c
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    · have he : c = b := Set.mem_singleton_iff.mp (hs ▸ hc)
      subst c
      exact ⟨[b], by simp, by intro x; simp [hs], by simp, by simp⟩
  obtain ⟨M, hMn, hMm, hMh, hMl⟩ := hM
  exact ⟨M,b,c,hMn,hMm,chain_of_clique B (fun x hx y hy => cl x y hx hy) M hMn
    (fun x hx => (hMm x).mp hx),hMh,hMl,hpb,hqc⟩

omit [Fintype V] [DecidableEq V] in
/-- Replace the internal vertices of a simple route by disjoint lists,
matching the incoming and outgoing conditions at each junction. -/
private theorem splice {Z : Type} (K : SimpleGraph Z) (d : Z) (B : Z → Set V)
    (P : Z → V → Prop)
    (sep : ∀ {a b x}, x ∈ B a → x ∈ B b → a = b)
    (link : ∀ a b x y, K.Adj a b → x ∈ B a → y ∈ B b → P a y → P b x → G.Adj x y)
    (piece : ∀ a b c, K.Adj a b → K.Adj b c → b ≠ d → (a = c → a = d) →
      ∃ (M : List V), ∃ x y, M.Nodup ∧ (∀ v, v ∈ M ↔ v ∈ B b) ∧ M.IsChain G.Adj ∧
        M.head? = some x ∧ M.getLast? = some y ∧ P a x ∧ P c y)
    (L : List Z) (a b : Z) (ha : a ∉ b::L ∨ a=d) (hd : d ∉ b::L)
    (hn : (b::L).Nodup) (hc : (a::b::(L ++ [d])).IsChain K.Adj) :
    ∃ (M : List V), ∃ x, M.Nodup ∧ (∀ v, v ∈ M ↔ ∃ z ∈ b::L, v ∈ B z) ∧ M.IsChain G.Adj ∧
      M.head? = some x ∧ x ∈ B b ∧ P a x := by
  induction L generalizing a b with
  | nil =>
    obtain ⟨ab,t⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨M,x,y,nd,mem,ch,hx,_,ax,_⟩ := piece a b d ab
      (List.isChain_cons_cons.mp t).1 (fun h => hd (by simp [h])) id
    exact ⟨M,x,nd,by simpa using mem,ch,hx,(mem x).mp (List.mem_of_mem_head? hx),ax⟩
  | cons c L ih =>
    obtain ⟨ab,t⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨nb,nd⟩ := List.nodup_cons.mp hn
    have bc := (List.isChain_cons_cons.mp t).1
    obtain ⟨M,x,y,mn,mm,mc,mx,my,ax,cy⟩ := piece a b c ab bc
      (fun h => hd (by simp [h])) (fun h => ha.resolve_left (by simp [h]))
    obtain ⟨N,w,nn,nm,nc,nw,wc,bw⟩ := ih b c (.inl nb) (fun h => hd (List.mem_cons_of_mem _ h)) nd t
    have yw := link b c y w bc ((mm y).mp (List.mem_of_mem_getLast? my)) wc bw cy
    refine ⟨M ++ N,x,List.nodup_append'.mpr ⟨mn,nn,?_⟩,?_,chain_join mc nc my nw yw,
      ?_,(mm x).mp (List.mem_of_mem_head? mx),ax⟩
    · intro v hv hv'
      obtain ⟨z,hz,hvz⟩ := (nm v).mp hv'
      exact nb ((sep ((mm v).mp hv) hvz).symm ▸ hz)
    · intro v
      rw [List.mem_append,mm,nm]
      simp only [List.mem_cons]
      grind
    · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at mx),mx]

end
namespace TightMatrix
open SimpleGraph Finset

private theorem lift_cycle {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] {G : SimpleGraph V}
    (U : Finset V) (C : I → Set V)
    (hCn : ∀ i, (C i).Nonempty)
    (hCo : ∀ i x, x ∈ C i → x ∉ U)
    (hCc : ∀ x ∉ U, ∃ i, x ∈ C i)
    (hCs : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (cl : ∀ i x y, x ∈ C i → y ∈ C i → x ≠ y → G.Adj x y)
    (row : U → Finset I) (special : U)
    (hit : ∀ u i, i ∈ row u → ∃ x ∈ C i, G.Adj u.val x)
    (solid : ∀ u i, i ∈ row u → u ≠ special → ∀ x ∈ C i, G.Adj u.val x)
    [Nontrivial (Option U ⊕ I)] (hham : (graph (augment row)).IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let Z := Option U ⊕ I
  let dummy : Z := Sum.inl none
  let K := graph (augment row)
  obtain ⟨p,hp⟩ := hham.exists_isHamiltonianCycle dummy
  let L := p.tail.support.dropLast
  have heq : L ++ [dummy] = p.tail.support := Walk.dropLast_support_concat _
  have hnd : (L ++ [dummy]).Nodup := heq.symm ▸ hp.isHamiltonian_tail.isPath.support_nodup
  have hd : dummy ∉ L := fun hh => (List.nodup_append.mp hnd).2.2 dummy hh dummy (by simp) rfl
  have hn := hnd.of_append_left
  have hall (z : Z) (hz : z≠dummy) : z∈L := by
    have hm := hp.isHamiltonian_tail.mem_support z
    rw [← heq, List.mem_append] at hm
    exact hm.resolve_right (by simpa using hz)
  have hc : (dummy :: (L ++ [dummy])).IsChain K.Adj := by
    rw [heq, Walk.cons_support_tail hp.1.not_nil]
    exact p.isChain_adj_support
  let B : Z → Set V
    | .inl none => ∅
    | .inl (some u) => {u.val}
    | .inr i => C i
  let P : Z → V → Prop
    | .inl (some u), x => G.Adj u.val x
    | _, _ => True
  have sep : ∀ {a b x}, x ∈ B a → x ∈ B b → a = b := by
    rintro ((_ | u) | i) ((_ | v) | j) x hx hy
    all_goals first | exact False.elim hx | exact False.elim hy | skip
    · have e : u.val = v.val := (show x = u.val from hx).symm.trans hy
      rw [Subtype.ext e]
    · exact (hCo j x hy ((show x = u.val from hx).symm ▸ u.property)).elim
    · exact (hCo i x hx ((show x = v.val from hy).symm ▸ v.property)).elim
    · by_cases e : i=j
      · rw [e]
      exact ((hCs e hx hy).1 rfl).elim
  have link : ∀ a b x y, K.Adj a b → x ∈ B a → y ∈ B b → P a y → P b x → G.Adj x y := by
    rintro ((_ | u) | i) ((_ | v) | j) x y e hx hy h₁ h₂
    all_goals first | exact False.elim e | exact False.elim hx | exact False.elim hy | skip
    · rw [show x=u.val from hx]; exact h₁
    · rw [show y=v.val from hy]; exact Adj.symm h₂
  have enter (z : Z) (i : I) (h : K.Adj z (.inr i)) :
      (∃ x ∈ C i, P z x) ∧ (z ≠ .inl (some special) → ∀ x ∈ C i, P z x) := by
    rcases z with (_ | u) | j
    · obtain ⟨x,hx⟩ := hCn i
      exact ⟨⟨x,hx,trivial⟩,fun _ _ _ => trivial⟩
    · exact ⟨hit u i h,fun hn => solid u i h (by rintro rfl; contradiction)⟩
    · exact False.elim h
  have piece : ∀ a b c, K.Adj a b → K.Adj b c → b ≠ dummy → (a = c → a = dummy) →
      ∃ (M : List V), ∃ x y, M.Nodup ∧ (∀ v, v ∈ M ↔ v ∈ B b) ∧ M.IsChain G.Adj ∧
        M.head? = some x ∧ M.getLast? = some y ∧ P a x ∧ P c y := by
    rintro a ((_ | u) | i) c ab bc ne diff
    · exact (ne rfl).elim
    · rcases a with a | j
      · exact False.elim ab
      rcases c with c | k
      · exact False.elim bc
      exact ⟨[u.val],_,_,by simp,by simp [B],.singleton _,rfl,rfl,trivial,trivial⟩
    · obtain ⟨ha,hA⟩ := enter a i ab
      obtain ⟨hb,hB⟩ := enter c i bc.symm
      apply clique_path (C i) (P a) (P c) (cl i) ha hb
      by_cases h : a = .inl (some special)
      · exact .inr (hB fun e => by have := diff (h.trans e.symm); simp [h,dummy] at this)
      exact .inl (hA h)
  have cover (x : V) : ∃ z ∈ L, x ∈ B z := by
    by_cases hx : x ∈ U
    · exact ⟨.inl (some ⟨x,hx⟩),hall _ (fun h => Option.some_ne_none _ (Sum.inl.inj h)),rfl⟩
    obtain ⟨i,hi⟩ := hCc x hx
    exact ⟨.inr i,hall _ (by simp [dummy]),hi⟩
  have go (M : List Z) (e : L=M) : ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
    rw [e] at hd hn hc cover
    cases M with
    | nil => exact False.elim (List.isChain_cons_cons.mp hc).1
    | cons b l =>
      obtain ⟨N,_,nd,mem,ch,_,_,_⟩ := splice K dummy B P sep link piece l dummy b (.inr rfl) hd hn hc
      exact OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2.from_chain ch nd
        (fun x => (mem x).mpr (cover x)) special.val
  exact go L rfl

end TightMatrix

section
open SimpleGraph Finset

/-- Every component of a separator violating toughness is a clique.
Protect the row with largest deficit, then allow only complete incidences
at the other rows. This reserves compatible ports for the lifting step. -/
private theorem separator_path {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] [Nontrivial I] {G : SimpleGraph V}
    (U : Finset V) (C : I → Set V) (hu : U.Nonempty) (big : U.card < Fintype.card I)
    (hCn : ∀ i, (C i).Nonempty)
    (hCo : ∀ i x, x ∈ C i → x ∉ U)
    (hCc : ∀ x ∉ U, ∃ i, x ∈ C i)
    (hCs : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y)
    (hconn : ∀ i, (G.induce (C i)).Connected) (hG : G.Connected)
    (hk : 2 ≤ vertexConnectivity G) (ht : largestInducedTreeSize G-2 ≤ vertexConnectivity G) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨R,hR,hcol,hrow,hov⟩ := extract U C hCn hCo hCc hCs hconn hG (by omega) ht
  have hU : Fintype.card U + 1 = U.card + 1 := by rw [Fintype.card_coe]
  obtain ⟨P,B,eq,hr,pair⟩ := TightIncidence.limits R _ _ hk (Nat.succ_le_of_lt big) hU hcol hrow hov
  have cl (i : I) : ∀ x y, x ∈ C i → y ∈ C i → x ≠ y → G.Adj x y := by
    obtain ⟨u,hu',hi⟩ := TightIncidence.full_neighbor P B i
    have full := (P.full u).mp hu'
    have strong := tight_cut_component_structure u.val (fun j : R u => C j.val)
      (G := G) (fun hn hx hy => hCs (fun he => hn (Subtype.ext he)) hx hy)
      (fun j h => hCo j.val _ h u.property) (fun j => hconn j.val)
      (fun j => (hR u j.val).mp j.property) (by rw [Fintype.card_coe]; omega)
    exact strong.2 ⟨i,hi⟩
  obtain ⟨w,hw⟩ := hu
  obtain ⟨p,_,hmax⟩ := exists_max_image (univ : Finset U)
    (fun u => vertexConnectivity G+1-(R u).card) ⟨⟨w,hw⟩,mem_univ _⟩
  let S (u : U) := (R u).filter fun i => u = p ∨ ∀ x ∈ C i, G.Adj u.val x
  have hp : S p = R p := by simp [S]
  have loss (u : U) : (R u \ S u).card ≤ vertexConnectivity G+1-(R u).card := by
    have miss (i : I) (h : i ∈ R u \ S u) : ∃ y ∈ C i, ¬ G.Adj u.val y := by
      obtain ⟨hi,hn⟩ := mem_sdiff.mp h
      by_contra! bad
      exact hn (mem_filter.mpr ⟨hi,.inr bad⟩)
    have bound := arm_count u.val C (fun i h => hCo i _ h u.property) hCs cl
      (R u) (R u \ S u) sdiff_subset (fun i => (hR u i).mp) miss
    omega
  have cyc := TightMatrix.trimmed_cycle R S _ _ hk eq hU P B hcol hr pair p
    (fun i => hmax i (mem_univ i)) hp loss
  have : Nontrivial (Option U ⊕ I) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_sum,Fintype.card_option]; omega)
  exact TightMatrix.lift_cycle U C hCn hCo hCc hCs cl S p
    (fun u i hi => (hR u i).mp (mem_filter.mp hi).1)
    (fun _ _ hi hn => (mem_filter.mp hi).2.resolve_left hn) cyc

private theorem tough_of_failure {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hk : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G-2 ≤ vertexConnectivity G)
    (bad : ¬ ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian)
    (U : Finset V) (hu : U.Nonempty) :
    Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card := by
  classical
  let W := ↥((U : Set V)ᶜ)
  let K := G.induce ((U : Set V)ᶜ)
  let I := K.ConnectedComponent
  let _ : Finite I := Finite.of_surjective K.connectedComponentMk Quot.mk_surjective
  let _ : Fintype I := Fintype.ofFinite I
  change Nat.card I ≤ _
  rw [Nat.card_eq_fintype_card]
  by_contra! big
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := card_pos.mpr hu
    omega)
  let C (i : I) : Set V := Subtype.val '' i.supp
  have hCn (i : I) : (C i).Nonempty := ⟨i.out.val,i.out,i.out_eq,rfl⟩
  have hCo (i : I) (x : V) (hx : x ∈ C i) : x ∉ U := by
    obtain ⟨y,_,rfl⟩ := hx
    exact y.property
  have hCc (x : V) (hx : x ∉ U) : ∃ i, x ∈ C i := by
    let y : W := ⟨x,hx⟩
    exact ⟨K.connectedComponentMk y,y,rfl,rfl⟩
  have hCs {i j : I} {x y : V} (hij : i ≠ j)
      (hx : x ∈ C i) (hy : y ∈ C j) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    change K.connectedComponentMk a = i at ha
    change K.connectedComponentMk b = j at hb
    have hne : K.connectedComponentMk a ≠ K.connectedComponentMk b := by rwa [ha,hb]
    exact ⟨fun he => hne (congrArg K.connectedComponentMk (Subtype.ext he)),
      fun he => hne (ConnectedComponent.connectedComponentMk_eq_of_adj (show K.Adj a b from he))⟩
  have hconn (i : I) : (G.induce (C i)).Connected := by
    let e : i.supp → C i := fun x => ⟨x.val.val,x.val,x.property,rfl⟩
    have hinj : Function.Injective e := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : C i => x.val) h))
    have hsurj : Function.Surjective e := by
      rintro ⟨x,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    let iso : K.induce i.supp ≃g G.induce (C i) :=
      ⟨Equiv.ofBijective e ⟨hinj,hsurj⟩,by intro a b; rfl⟩
    exact iso.connected_iff.mp i.maximal_connected_induce_supp.1
  exact bad (separator_path U C hu big hCn hCo hCc hCs hconn hG hk ht)

-- Independent-set counting adapted from reduction R1.H2.R1.H2.R1.H2.R1.
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
private theorem part_card_le_of_scattering (A B : Finset V)
    (hdis : Disjoint A B) (hind : G.IsIndepSet (B : Set V))
    (hcover : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hscatter : Nat.card (G.induce ((A : Set V)ᶜ)).ConnectedComponent ≤ A.card) :
    B.card ≤ A.card := by
  let S := ↥((A : Set V)ᶜ)
  let K := G.induce ((A : Set V)ᶜ)
  let f : B → S := fun x => ⟨x.val, fun hx => Finset.disjoint_left.mp hdis hx x.property⟩
  have hK : K = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro u v huv
    have he : G.Adj u.val v.val := huv
    have hu := (hcover u.val).resolve_left u.property
    have hv := (hcover v.val).resolve_left v.property
    exact (hind hu hv he.ne he).elim
  have hinj : Function.Injective (fun x : B => K.connectedComponentMk (f x)) := by
    intro x y hxy
    have hr := ConnectedComponent.eq.mp hxy
    rw [hK, reachable_bot] at hr
    exact Subtype.ext (congrArg (fun z : S => z.val) hr)
  let _ : Finite K.ConnectedComponent :=
    Finite.of_surjective K.connectedComponentMk Quot.mk_surjective
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  exact hc.trans hscatter

end

section
open SimpleGraph
open scoped Classical

def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected → G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x + G.degree y + 1 < Fintype.card V) →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    Gᶜ.Connected → 2 ≤ G.vertexConnectivity → G.vertexConnectivity + 3 ≤ G.indepNum →
    2 * G.indepNum ≤ Fintype.card V →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected → G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x + G.degree y + 1 < Fintype.card V) →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    Gᶜ.Connected → 2 ≤ G.vertexConnectivity → G.indepNum = G.vertexConnectivity + 2 →
    2 * G.indepNum ≤ Fintype.card V →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2.H1 := by
  classical
  intro hlarge hboundary V _ _ _ G hc ht hdeg
  by_cases small : G.vertexConnectivity ≤ 1
  · exact conjecture199_of_connectivity_le_one hc ht small
  have hk : 2 ≤ G.vertexConnectivity := by omega
  by_cases ha : G.indepNum ≤ G.vertexConnectivity + 1
  · exact hamiltonian_of_indepNum_le_vertexConnectivity_add_one hc ha
  have hco : Gᶜ.Connected := by
    by_contra h
    exact ha (indepNum_le_connectivity_add_one_of_compl_disconnected G h ht)
  by_contra bad
  have tough := tough_of_failure hc hk ht bad
  have bound : 2 * G.indepNum ≤ Fintype.card V := by
    obtain ⟨S,hS⟩ := G.exists_isNIndepSet_indepNum
    have hne : Sᶜ.Nonempty := by
      obtain ⟨x⟩ := hc.nonempty
      obtain ⟨y,he⟩ := hc.preconnected.exists_adj_of_nontrivial x
      by_contra hn
      have hall (v : V) : v ∈ S := by
        by_contra hv
        exact hn ⟨v,Finset.mem_compl.mpr hv⟩
      exact hS.isIndepSet (hall x) (hall y) he.ne he
    have h := part_card_le_of_scattering Sᶜ S
      (Finset.disjoint_left.mpr (fun _ hx => Finset.mem_compl.mp hx)) hS.isIndepSet
      (fun x => (Classical.em (x ∈ S)).symm.imp_left Finset.mem_compl.mpr) (tough Sᶜ hne)
    have := Finset.card_compl_add_card S
    have := hS.card_eq
    omega
  by_cases h : G.vertexConnectivity + 3 ≤ G.indepNum
  · exact bad (hlarge G hc ht hdeg tough hco hk h bound)
  exact bad (hboundary G hc ht hdeg tough hco hk (by omega) bound)

end

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2_H1_R1
