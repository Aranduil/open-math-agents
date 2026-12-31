import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2

-- Reduction ReconstructionConjecture.reconstruction_conjecture.R1.H2.R1.H2.R2.H2.R1 of step ReconstructionConjecture.reconstruction_conjecture.R1.H2.R1.H2.R2.H2
-- Credit: @kumagi

/-! A switching obstruction for reconstruction from two-vertex deletion types. -/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2_H2_R1

open SimpleGraph ReconstructionConjecture Finset Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1
  (iso_sum card_deck_sum induce_degree deg_hyp)

/- A colour is an isomorphism type of a graph with two vertices deleted.
   For each colour the deck gives all its labelled row sizes. If a colour
   changes at some pair, its graph admits a two-switch. The switch may be
   elsewhere in the colour class. -/

def H1 : Prop := ∀ {V : Type} [Fintype V] (C D : V → V → Prop),
  (∀ x y, C x y → C y x) → (∀ x y, D x y → D y x) →
  (∀ x, ¬ C x x) → (∀ x, ¬ D x x) →
  (∀ x, #(univ.filter (C x)) = #(univ.filter (D x))) →
  ∀ i j, C i j → ¬ D i j →
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    C a b ∧ C c d ∧ ¬ C a c ∧ ¬ C b d

def H2 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W],
  3 ≤ Fintype.card V → ∀ (G : SimpleGraph V) (H : SimpleGraph W),
  ¬ (∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, Gᶜ.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : W → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, H.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  ¬ (∃ l r : W → ℝ, (∀ v, l v ≤ r v) ∧ ∀ x y, Hᶜ.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
  (∀ v, ∃ a b : V, a ≠ v ∧ b ≠ v ∧ G.degree a + 1 = G.degree b) →
  G.Connected → Gᶜ.Connected → Hypomorphic G H →
  (∀ v : V, ¬ (∀ q : ({v}ᶜ : Set V) → Prop,
      (∀ t : ℕ,
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ G.Adj u v).card =
        (univ.filter fun u : ({v}ᶜ : Set V) =>
          (G.induce {v}ᶜ).degree u = t ∧ q u).card) →
      ∃ ψ : (G.induce {v}ᶜ) ≃g (G.induce {v}ᶜ), ∀ u : ({v}ᶜ : Set V), G.Adj u v ↔ q (ψ u))) →
  let C (i j x y : V) := x ≠ y ∧ Nonempty (G.induce {x,y}ᶜ ≃g G.induce {i,j}ᶜ)
  let ambiguous (i j : V) := ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d ∧ C i j a b ∧ C i j c d ∧ ¬ C i j a c ∧ ¬ C i j b d
  (∃ S : Set V, S.Nonempty ∧ ∀ i ∈ S,
    (∃ j ∈ S, G.Adj i j ∧ ambiguous i j) ∧
    (∃ j ∈ S, i ≠ j ∧ ¬ G.Adj i j ∧ ambiguous i j)) → Nonempty (G ≃g H)

private theorem exchange {V : Type} (A B : Finset V) (h : #A ≤ #B)
    {a : V} (ha : a ∈ A) (hb : a ∉ B) : ∃ b, b ∈ B ∧ b ∉ A := by
  by_contra! hn
  exact (not_lt.mpr h) (card_lt_card ⟨fun b h' => hn b h', fun sub => hb (sub ha)⟩)

theorem switching : H1 := by
  intro V _ C D cs ds ci di eq i j ij nij
  let A x := univ.filter (C x)
  let B x := univ.filter (D x)
  let T := univ.filter fun x => ∃ y, C x y ∧ ¬ D x y
  have nt : T.Nonempty := ⟨i, by simp only [T, mem_filter, mem_univ, true_and]; exact ⟨j, ij, nij⟩⟩
  obtain ⟨b, hb, small⟩ := exists_min_image T (fun x => #(A x)) nt
  obtain ⟨a, ba, nba⟩ := (mem_filter.mp hb).2
  have ab := cs _ _ ba
  obtain ⟨c, hc, hc'⟩ := exchange (A a) (B a) (eq a).le
    (a := b) (by simp [A, ab]) (by simp [B, show ¬ D a b from fun h => nba (ds _ _ h)])
  have ac := (mem_filter.mp hc).2
  have nac : ¬ C a c := by simpa [A] using hc'
  have bc : b ≠ c := fun h => nac (h ▸ ab)
  have ca := ds _ _ ac
  obtain ⟨z, hz, hz'⟩ := exchange (B c) (A c) (eq c).ge
    (a := a) (by simp [B, ca]) (by simp [A, show ¬ C c a from fun h => nac (cs _ _ h)])
  have ct : c ∈ T := mem_filter.mpr ⟨mem_univ _, z, (mem_filter.mp hz).2, by simpa [B] using hz'⟩
  have le : #(A b) ≤ #(A c) := small c ct
  have le' : #((A b).erase c) ≤ #((A c).erase b) := by
    by_cases h : C b c
    · rw [card_erase_of_mem (by simp [A, h]), card_erase_of_mem (by simp [A, cs _ _ h])]
      omega
    · have h' : ¬ C c b := fun e => h (cs _ _ e)
      rwa [erase_eq_of_notMem (by simp [A, h]), erase_eq_of_notMem (by simp [A, h'])]
  have ane : a ≠ c := by rintro rfl; exact di _ ac
  obtain ⟨d, hd, hd'⟩ := exchange _ _ le' (a := a) (by simp [A, ane, ba])
    (by simp [A, show ¬ C c a from fun h => nac (cs _ _ h)])
  have db := (mem_erase.mp hd).1
  have cd := (mem_filter.mp (mem_erase.mp hd).2).2
  have cne : c ≠ d := by rintro rfl; exact ci _ cd
  have nbd : ¬ C b d := by simpa [A, cne.symm] using hd'
  refine ⟨a, b, c, d, ?_, ane, ?_, bc, db.symm, cne, ab, cd, nac, nbd⟩
  · rintro rfl; exact ci _ ab
  · rintro rfl; exact nbd ba

private theorem flatten {V : Type} (G : SimpleGraph V) (i : V) (u : ({i}ᶜ : Set V)) :
    Nonempty ((G.induce {i}ᶜ).induce {u}ᶜ ≃g G.induce {i,u.val}ᶜ) := by
  refine ⟨⟨⟨fun x => ⟨x.val.val, ?_⟩, fun x => ⟨⟨x.val, ?_⟩, ?_⟩,
    fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
  · have hi : x.val.val ≠ i := x.val.prop
    have hu : x.val.val ≠ u.val := fun e => x.prop (Subtype.ext e)
    simp [hi, hu]
  · exact fun he => x.prop (Or.inl he)
  · intro he
    exact x.prop (Or.inr (congrArg Subtype.val (show _ = u from he)))
  · intro x y; rfl

private theorem restrictIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : Nonempty (G.induce {v}ᶜ ≃g H.induce {f v}ᶜ) := by
  refine ⟨⟨Equiv.subtypeEquiv f.toEquiv ?_, ?_⟩⟩
  · intro x
    exact not_congr f.toEquiv.injective.eq_iff.symm
  · intro x y
    exact f.map_rel_iff

/-- Each card isomorphism bijects the second deletions by type. The extension
to a whole-vertex equivalence follows the parent reduction's orbit_case. -/
theorem rows {V W X : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (K : SimpleGraph X) (σ : V ≃ W) (i : V) (φ : G.induce {i}ᶜ ≃g H.induce {σ i}ᶜ) :
    #(univ.filter fun y => i ≠ y ∧ Nonempty (G.induce {i,y}ᶜ ≃g K)) =
    #(univ.filter fun y => i ≠ y ∧ Nonempty (H.induce {σ i,σ y}ᶜ ≃g K)) := by
  let e : {x // x ≠ i} ≃ {x // x ≠ σ i} := φ.toEquiv
  let f := (Equiv.optionSubtypeNe i).symm.trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe (σ i)))
  let g := f.trans σ.symm
  have gi : g i = i := by
    have hi : f i = σ i := by
      unfold f
      rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
      rfl
    simp [g, hi]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv g ?_)
  intro y
  by_cases h : y = i
  · simp [h, gi]
  have h' : i ≠ g y := fun he => h (g.injective (he.symm.trans gi.symm))
  have hy : σ (g y) = (φ ⟨y,h⟩).val := by
    rw [show σ (g y) = f y from σ.apply_symm_apply _]
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne h]
    rfl
  change (i ≠ y ∧ Nonempty (G.induce {i,y}ᶜ ≃g K)) ↔
    (i ≠ g y ∧ Nonempty (H.induce {σ i,σ (g y)}ᶜ ≃g K))
  rw [and_iff_right (Ne.symm h), and_iff_right h', hy]
  let u : ({i}ᶜ : Set V) := ⟨y,h⟩
  obtain ⟨a⟩ := flatten G i u
  obtain ⟨b⟩ := restrictIso φ u
  obtain ⟨c⟩ := flatten H (σ i) (φ u)
  let d := (a.symm.trans b).trans c
  exact ⟨fun ⟨z⟩ => ⟨d.symm.trans z⟩, fun ⟨z⟩ => ⟨d.trans z⟩⟩

private theorem secondDegree {X Y : Type} [Fintype X] [Fintype Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (u : X) (v : Y) (φ : G ≃g H)
    (ψ : G.induce {u}ᶜ ≃g H.induce {v}ᶜ) : G.degree u = H.degree v := by
  have s : (∑ x, (H.induce {v}ᶜ).degree x) = ∑ x, (G.induce {u}ᶜ).degree x := by
    convert! iso_sum ψ using 1
  have ss := iso_sum φ
  have r : (∑ x, (G.induce {u}ᶜ).degree x) + 2 * G.degree u = ∑ x, G.degree x := by
    convert! card_deck_sum G u using 1
  have t : (∑ x, (H.induce {v}ᶜ).degree x) + 2 * H.degree v = ∑ x, H.degree x := by
    convert! card_deck_sum H v using 1
  omega

/-- Kelly's identity applied once more inside a card recovers adjacency. -/
theorem recover {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V ≃ W) (i j : V) (ne : i ≠ j) (deg : H.degree (σ j) = G.degree j)
    (φ : G.induce {i}ᶜ ≃g H.induce {σ i}ᶜ)
    (ψ : G.induce {i,j}ᶜ ≃g H.induce {σ i,σ j}ᶜ) :
    G.Adj i j ↔ H.Adj (σ i) (σ j) := by
  let u : ({i}ᶜ : Set V) := ⟨j,ne.symm⟩
  let v : ({σ i}ᶜ : Set W) := ⟨σ j, σ.injective.ne ne.symm⟩
  obtain ⟨a⟩ := flatten G i u
  obtain ⟨b⟩ := flatten H (σ i) v
  have s : (G.induce {i}ᶜ).degree u = (H.induce {σ i}ᶜ).degree v := by
    exact secondDegree u v φ ((a.trans ψ).trans b.symm)
  have m := induce_degree G i u
  have n := induce_degree H (σ i) v
  change (G.induce {i}ᶜ).degree u + (if G.Adj j i then 1 else 0) = G.degree j at m
  change (H.induce {σ i}ᶜ).degree v + (if H.Adj (σ j) (σ i) then 1 else 0) = H.degree (σ j) at n
  rw [G.adj_comm, H.adj_comm]
  split_ifs at m n <;> first | omega | tauto

private theorem gains {V : Type} [Fintype V] (P Q : V → Prop)
    (e : #(univ.filter P) = #(univ.filter Q)) {a : V} (h : P a) (h' : ¬ Q a) :
    ∃ b, Q b ∧ ¬ P b := by
  obtain ⟨b, hb, hb'⟩ := exchange _ _ e.le (a := a) (by simp [h]) (by simp [h'])
  exact ⟨b, (mem_filter.mp hb).2, by simpa using hb'⟩

/-- In a counterexample, one cannot peel away all vertices by successively
discarding those with no remaining ambiguous neighbour or no remaining
ambiguous nonneighbour. The test uses only the single graph G. -/
theorem obstruction (sw : H1) {V W : Type} [Fintype V] [Fintype W]
    (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hyp : Hypomorphic G H) (hno : ¬ Nonempty (G ≃g H)) :
  let C (i j x y : V) := x ≠ y ∧ Nonempty (G.induce {x,y}ᶜ ≃g G.induce {i,j}ᶜ)
  let ambiguous (i j : V) := ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d ∧ C i j a b ∧ C i j c d ∧ ¬ C i j a c ∧ ¬ C i j b d
  (∃ S : Set V, S.Nonempty ∧ ∀ i ∈ S,
    (∃ j ∈ S, G.Adj i j ∧ ambiguous i j) ∧
    (∃ j ∈ S, i ≠ j ∧ ¬ G.Adj i j ∧ ambiguous i j)) := by
  intro C ambiguous
  obtain ⟨σ, hc⟩ := hyp
  let B (x y : V) := H.Adj (σ x) (σ y)
  have eq (x : V) : #(univ.filter (G.Adj x)) = #(univ.filter (B x)) := by
    have l : #(univ.filter (G.Adj x)) = G.degree x := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have r : #(univ.filter (B x)) = H.degree (σ x) := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
        ← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ => Iff.rfl)
    rw [l, r, deg_hyp hn G H σ hc x]
  have bad (i j : V) (diff : ¬ (G.Adj i j ↔ B i j)) : ambiguous i j := by
    have ne : i ≠ j := by
      rintro rfl
      exact diff (iff_of_false G.irrefl H.irrefl)
    let K := G.induce {i,j}ᶜ
    let D (x y : V) := x ≠ y ∧ Nonempty (H.induce {σ x,σ y}ᶜ ≃g K)
    refine sw (C i j) D ?_ ?_ (fun x h => h.1 rfl) (fun x h => h.1 rfl) ?_ i j
      ⟨ne, ⟨RelIso.refl _⟩⟩ ?_
    · rintro x y ⟨h, e⟩
      exact ⟨h.symm, by rw [Set.pair_comm y x]; exact e⟩
    · rintro x y ⟨h, e⟩
      exact ⟨h.symm, by rw [Set.pair_comm (σ y) (σ x)]; exact e⟩
    · intro x
      convert! rows G H K σ x (hc x).some using 1 <;> apply congrArg Finset.card <;>
        ext y <;> simp only [mem_filter] <;> rfl
    · rintro ⟨_, ⟨ψ⟩⟩
      exact diff (recover G H σ i j ne (deg_hyp hn G H σ hc j) (hc i).some ψ.symm)
  let S : Set V := {x | ∃ y, G.Adj x y ∧ ¬ B x y}
  have gain (x : V) (hx : x ∈ S) : ∃ y, B x y ∧ ¬ G.Adj x y := by
    obtain ⟨y, h, h'⟩ := hx
    exact gains _ _ (eq x) h h'
  have lose (x y : V) (h : B x y) (h' : ¬ G.Adj x y) : x ∈ S :=
    gains _ _ (eq x).symm h h'
  refine ⟨S, ?_, ?_⟩
  · by_contra hempty
    apply hno
    refine ⟨⟨σ, ?_⟩⟩
    intro x y
    change B x y ↔ G.Adj x y
    exact ⟨fun h => Classical.byContradiction fun h' => hempty ⟨x, lose x y h h'⟩,
      fun h => Classical.byContradiction fun h' => hempty ⟨x, y, h, h'⟩⟩
  · intro x hx
    obtain ⟨z, hz, hz'⟩ := gain x hx
    obtain ⟨y, hy, hy'⟩ := hx
    refine ⟨⟨y, ⟨x, hy.symm, fun e => hy' (SimpleGraph.Adj.symm e)⟩, hy,
      bad x y (fun e => hy' (e.mp hy))⟩,
      ⟨z, lose z x (SimpleGraph.Adj.symm hz) (fun e => hz' e.symm), ?_, hz',
        bad x z (fun e => hz' (e.mpr hz))⟩⟩
    rintro rfl
    exact H.irrefl hz

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro sw residual V W _ _ hn G H iG icG iH icH deck hc hcc hyp orbits
  by_contra hno
  exact hno (residual hn G H iG icG iH icH deck hc hcc hyp orbits
    (obstruction sw hn G H hyp hno))

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2_H2_R1
