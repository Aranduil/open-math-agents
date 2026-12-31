import OMAReductions.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

-- Reduction opg-circular-chromatic-number-of-triangle-free-planar-graphs.R1.H2.R2 of step opg-circular-chromatic-number-of-triangle-free-planar-graphs.R1.H2
-- Credit: @KoukiHama


/-!
# Suppress the low-degree paths in a subcubic graph

Only vertices of degree three need a simultaneous assignment. A path of
length two asks for a common available colour and a path of length three
asks for unequal endpoints. Longer paths impose no condition. We prove
sufficiency by considering a minimal set on which a fixed partial colouring
fails to extend. The two remaining tasks concern only the branch vertices.
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H2_R2
open SimpleGraph
open OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs

private lemma gap_symm {a b : Fin 20}
    (h : (7 : ℤ) ≤ |(a.val : ℤ) - b.val| ∧ |(a.val : ℤ) - b.val| ≤ 13) :
    (7 : ℤ) ≤ |(b.val : ℤ) - a.val| ∧ |(b.val : ℤ) - a.val| ≤ 13 := by
  rwa [abs_sub_comm]

private lemma spare_color (a b : Fin 20) :
    ∃ c : Fin 20, c ≠ b ∧ (7 : ℤ) ≤ |(c.val : ℤ) - a.val| ∧ |(c.val : ℤ) - a.val| ≤ 13 := by
  let c : Fin 20 := ⟨(a.val + 10) % 20, Nat.mod_lt _ (by decide)⟩
  by_cases h : c = b
  · refine ⟨⟨(a.val + 9) % 20, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
    · rw [← h]
      intro he
      have := congrArg Fin.val he
      simp only [c] at this
      omega
    · rw [le_abs, abs_le]
      dsimp only
      omega
  · refine ⟨c, h, ?_⟩
    rw [le_abs, abs_le]
    dsimp only [c]
    omega

private lemma two_steps (a b : Fin 20)
    (h : (b.val + 20 - a.val) % 20 ≤ 6 ∨ 14 ≤ (b.val + 20 - a.val) % 20) :
    ∃ x : Fin 20,
      ((7 : ℤ) ≤ |(x.val : ℤ) - a.val| ∧ |(x.val : ℤ) - a.val| ≤ 13) ∧
      ((7 : ℤ) ≤ |(x.val : ℤ) - b.val| ∧ |(x.val : ℤ) - b.val| ≤ 13) := by
  rcases h with h | h
  · refine ⟨⟨(a.val + 13) % 20, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩ <;>
      rw [le_abs, abs_le] <;> dsimp only <;> omega
  · refine ⟨⟨(a.val + 7) % 20, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩ <;>
      rw [le_abs, abs_le] <;> dsimp only <;> omega

private lemma three_steps (a b : Fin 20) (hne : a ≠ b) :
    ∃ x y : Fin 20,
      ((7 : ℤ) ≤ |(x.val : ℤ) - a.val| ∧ |(x.val : ℤ) - a.val| ≤ 13) ∧
      ((7 : ℤ) ≤ |(x.val : ℤ) - y.val| ∧ |(x.val : ℤ) - y.val| ≤ 13) ∧
      ((7 : ℤ) ≤ |(y.val : ℤ) - b.val| ∧ |(y.val : ℤ) - b.val| ≤ 13) := by
  have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
  by_cases h : (b.val + 20 - a.val) % 20 ≤ 10
  · let y : Fin 20 := ⟨(b.val + 13) % 20, Nat.mod_lt _ (by decide)⟩
    obtain ⟨x, hxa, hxy⟩ := two_steps a y (by dsimp only [y]; omega)
    refine ⟨x, y, hxa, hxy, ?_⟩
    rw [le_abs, abs_le]
    dsimp only [y]
    omega
  · let y : Fin 20 := ⟨(b.val + 7) % 20, Nat.mod_lt _ (by decide)⟩
    obtain ⟨x, hxa, hxy⟩ := two_steps a y (by dsimp only [y]; omega)
    refine ⟨x, y, hxa, hxy, ?_⟩
    rw [le_abs, abs_le]
    dsimp only [y]
    omega

private lemma two_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x a b : Fin n} (hx : ¬ 3 ≤ G.degree x) (ha : G.Adj x a) (hb : G.Adj x b)
    (hab : a ≠ b) : ∀ v, G.Adj x v → v = a ∨ v = b := by
  have sub : ({a, b} : Finset (Fin n)) ⊆ G.neighborFinset x := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp_all
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_pair hab, G.card_neighborFinset_eq_degree]
    omega)
  intro v hv
  have : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).2 hv
  rw [← eq] at this
  simpa using this

set_option maxHeartbeats 1500000 in
private lemma extend_from_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (f : Fin n → Fin 20)
    (he : ∀ a b, 3 ≤ G.degree a → 3 ≤ G.degree b → G.Adj a b →
      (7 : ℤ) ≤ |((f a).val : ℤ) - (f b).val| ∧ |((f a).val : ℤ) - (f b).val| ≤ 13)
    (hw : ∀ a x b, 3 ≤ G.degree a → G.degree x ≤ 2 → 3 ≤ G.degree b →
      G.Adj a x → G.Adj x b →
      ((f b).val + 20 - (f a).val) % 20 ≤ 6 ∨ 14 ≤ ((f b).val + 20 - (f a).val) % 20)
    (hp : ∀ a x y b, 3 ≤ G.degree a → G.degree x ≤ 2 → G.degree y ≤ 2 → 3 ≤ G.degree b →
      G.Adj a x → G.Adj x y → G.Adj y b → f a ≠ f b) :
    ∃ c, IsCircularColoring G 20 7 c := by
  classical
  let hi := fun x => 3 ≤ G.degree x
  let gap := fun a b : Fin 20 =>
    (7 : ℤ) ≤ |(a.val : ℤ) - b.val| ∧ |(a.val : ℤ) - b.val| ≤ 13
  let ok := fun (s : Finset (Fin n)) (c : Fin n → Fin 20) =>
    (∀ v, hi v → c v = f v) ∧ ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → gap (c u) (c v)
  have put {s : Finset (Fin n)} {x : Fin n} {c : Fin n → Fin 20}
      (hx : ¬ hi x) (hc : ok (s.erase x) c) (z : Fin 20)
      (hz : ∀ v ∈ s, G.Adj x v → gap z (c v)) :
      ok s (Function.update c x z) := by
    refine ⟨?_, ?_⟩
    · intro v hv
      have h : v ≠ x := by rintro rfl; exact hx hv
      rw [Function.update_of_ne h, hc.1 v hv]
    · intro u hu v hv huv
      by_cases hux : u = x
      · subst u
        rw [Function.update_self, Function.update_of_ne huv.ne.symm]
        exact hz v hv huv
      rw [Function.update_of_ne hux]
      by_cases hvx : v = x
      · subst v
        rw [Function.update_self]
        exact gap_symm (hz u hu huv.symm)
      rw [Function.update_of_ne hvx]
      exact hc.2 u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv
  suffices hg : ∃ c, ok Finset.univ c by
    obtain ⟨c, hc⟩ := hg
    exact ⟨fun v => (c v).val, fun v => (c v).isLt, fun u v huv =>
      hc.2 u (Finset.mem_univ _) v (Finset.mem_univ _) huv⟩
  by_contra hbad
  let bad := Finset.univ.filter fun s : Finset (Fin n) =>
    (∀ v, hi v → v ∈ s) ∧ ¬ ∃ c, ok s c
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image bad Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Finset.mem_univ _, hbad⟩⟩
  obtain ⟨hhi, hfail⟩ := (Finset.mem_filter.mp hs).2
  have remove {x : Fin n} (hxs : x ∈ s) (hx : ¬ hi x) : ∃ c, ok (s.erase x) c := by
    by_contra h
    have hmem : s.erase x ∈ bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h⟩
      intro v hv
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hx hv, hhi v hv⟩
    exact (Finset.card_erase_lt_of_mem hxs).not_ge (hmin _ hmem)
  have blocked {x : Fin n} {c : Fin n → Fin 20} (hx : ¬ hi x)
      (hc : ok (s.erase x) c) (z : Fin 20) :
      ∃ v ∈ s, G.Adj x v ∧ ¬ gap z (c v) := by
    by_contra! h
    exact hfail ⟨_, put hx hc z h⟩
  have other {x : Fin n} (hxs : x ∈ s) (hx : ¬ hi x) (y : Fin n) :
      ∃ v ∈ s, G.Adj x v ∧ v ≠ y := by
    obtain ⟨c, hc⟩ := remove hxs hx
    obtain ⟨z, _, hz⟩ := spare_color (c y) 0
    obtain ⟨v, hv, he', hno⟩ := blocked hx hc z
    exact ⟨v, hv, he', by rintro rfl; exact hno hz⟩
  have edge : ∃ x ∈ s, ∃ y ∈ s, ¬ hi x ∧ ¬ hi y ∧ G.Adj x y := by
    have low : ∃ x ∈ s, ¬ hi x := by
      by_contra! all
      exact hfail ⟨f, fun _ _ => rfl, fun a ha b hb e => he a b (all a ha) (all b hb) e⟩
    obtain ⟨x, hxs, hx⟩ := low
    obtain ⟨c, hc⟩ := remove hxs hx
    obtain ⟨a, ha, hxa, _⟩ := blocked hx hc 0
    obtain ⟨b, hb, hxb, hba⟩ := other hxs hx a
    by_cases la : hi a
    · by_cases lb : hi b
      · obtain ⟨z, hza, hzb⟩ := two_steps (f a) (f b)
          (hw a x b la (by unfold hi at hx; omega) lb hxa.symm hxb)
        obtain ⟨v, _, hxv, hno⟩ := blocked hx hc z
        rcases two_neighbors hx hxa hxb hba.symm v hxv with h | h
        · rw [h, hc.1 a la] at hno
          exact (hno hza).elim
        · rw [h, hc.1 b lb] at hno
          exact (hno hzb).elim
      · exact ⟨x, hxs, b, hb, hx, lb, hxb⟩
    · exact ⟨x, hxs, a, ha, hx, la, hxa⟩
  have restrict {t : Finset (Fin n)} {c : Fin n → Fin 20} (hc : ok t c) (y : Fin n) :
      ok (t.erase y) c :=
    ⟨hc.1, fun u hu v hv h =>
      hc.2 u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2 h⟩
  -- In a minimal obstruction, both outer vertices of a three-edge chain
  -- must have the same colour in every colouring with x deleted.
  have forced {x y a b : Fin n} (hx : ¬ hi x) (hy : ¬ hi y)
      (hxy : G.Adj x y) (hxa : G.Adj x a) (hyb : G.Adj y b)
      (hay : a ≠ y) (hbx : b ≠ x) {c} (hc : ok (s.erase x) c) : c a = c b := by
    by_contra hne
    obtain ⟨i, j, hia, hij, hjb⟩ := three_steps (c a) (c b) hne
    have hj : ok (s.erase x) (Function.update c y j) := by
      apply put hy (restrict hc y)
      intro v hv hyv
      rcases two_neighbors hy hyb hxy.symm hbx v hyv with h | h
      · rw [h]
        exact hjb
      · exact ((Finset.mem_erase.mp hv).1 h).elim
    apply hfail
    refine ⟨_, put hx hj i ?_⟩
    intro v _ hxv
    rcases two_neighbors hx hxa hxy hay v hxv with h | h
    · rw [h, Function.update_of_ne hay]
      exact hia
    · rw [h, Function.update_self]
      exact hij
  -- If the outer vertex a also has low degree, deleting x frees a
  -- to use a second colour, contradicting the forced equality.
  have must_high {x y a b : Fin n} (hxs : x ∈ s) (hx : ¬ hi x) (hy : ¬ hi y)
      (hxy : G.Adj x y) (hxa : G.Adj x a) (hyb : G.Adj y b)
      (hay : a ≠ y) (hbx : b ≠ x) (hab : a ≠ b) : hi a := by
    by_contra ha
    obtain ⟨c, hc⟩ := remove hxs hx
    have pick : ∃ z : Fin 20, z ≠ c b ∧ ∀ v ∈ s.erase x, G.Adj a v → gap z (c v) := by
      by_cases ex : ∃ u ∈ s.erase x, G.Adj a u
      · obtain ⟨u, hu, hau⟩ := ex
        obtain ⟨z, hz, hzu⟩ := spare_color (c u) (c b)
        refine ⟨z, hz, ?_⟩
        intro v hv hav
        rcases two_neighbors ha hau hxa.symm (Finset.mem_erase.mp hu).1 v hav with heq | heq
        · rw [heq]
          exact hzu
        · exact ((Finset.mem_erase.mp hv).1 heq).elim
      · obtain ⟨z, hz, _⟩ := spare_color 0 (c b)
        exact ⟨z, hz, fun v hv hav => (ex ⟨v, hv, hav⟩).elim⟩
    obtain ⟨z, hz, hcompat⟩ := pick
    have heq := forced hx hy hxy hxa hyb hay hbx (put ha (restrict hc a) z hcompat)
    rw [Function.update_self, Function.update_of_ne hab.symm] at heq
    exact hz heq
  obtain ⟨x, hxs, y, hys, hx, hy, hxy⟩ := edge
  obtain ⟨a, _, hxa, hay⟩ := other hxs hx y
  obtain ⟨b, _, hyb, hbx⟩ := other hys hy x
  have hab : a ≠ b := by
    intro h
    subst b
    exact ht {x, y, a} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxa, hyb⟩)
  have ha := must_high hxs hx hy hxy hxa hyb hay hbx hab
  have hb := must_high hys hy hx hxy.symm hyb hxa hbx hay hab.symm
  obtain ⟨c, hc⟩ := remove hxs hx
  have eq := forced hx hy hxy hxa hyb hay hbx hc
  rw [hc.1 a ha, hc.1 b hb] at eq
  exact hp a x y b ha (by unfold hi at hx; omega) (by unfold hi at hy; omega)
    hb hxa.symm hxy hyb eq

/-- Colour the branch vertices, imposing constraints only across edges
and pairs with a common low-degree neighbour. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    let admissible := fun f : Fin n → Fin 20 =>
      (∀ a b, 3 ≤ G.degree a → 3 ≤ G.degree b → G.Adj a b →
        (7 : ℤ) ≤ |((f a).val : ℤ) - (f b).val| ∧ |((f a).val : ℤ) - (f b).val| ≤ 13) ∧
      (∀ a x b, 3 ≤ G.degree a → G.degree x ≤ 2 → 3 ≤ G.degree b →
        G.Adj a x → G.Adj x b →
        ((f b).val + 20 - (f a).val) % 20 ≤ 6 ∨ 14 ≤ ((f b).val + 20 - (f a).val) % 20)
    ∃ f, admissible f

/-- Within that class of assignments, strictly decrease the number of
monochromatic pairs joined by a three-edge chain whenever it is positive. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    let admissible := fun f : Fin n → Fin 20 =>
      (∀ a b, 3 ≤ G.degree a → 3 ≤ G.degree b → G.Adj a b →
        (7 : ℤ) ≤ |((f a).val : ℤ) - (f b).val| ∧ |((f a).val : ℤ) - (f b).val| ≤ 13) ∧
      (∀ a x b, 3 ≤ G.degree a → G.degree x ≤ 2 → 3 ≤ G.degree b →
        G.Adj a x → G.Adj x b →
        ((f b).val + 20 - (f a).val) % 20 ≤ 6 ∨ 14 ≤ ((f b).val + 20 - (f a).val) % 20)
    let links : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
      3 ≤ G.degree p.1 ∧ 3 ≤ G.degree p.2 ∧
      ∃ x y, G.degree x ≤ 2 ∧ G.degree y ≤ 2 ∧ G.Adj p.1 x ∧ G.Adj x y ∧ G.Adj y p.2
    let cost := fun f : Fin n → Fin 20 => (links.filter fun p => f p.1 = f p.2).card
    ∀ f, admissible f → 0 < cost f → ∃ g, admissible g ∧ cost g < cost f

theorem main : H1 → H2 → OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1.H2 := by
  classical
  intro initial descend n G inst hconn hodd hpl ht hdeg hlow
  have base := initial n G hconn hodd hpl ht hdeg hlow
  have improve := descend n G hconn hodd hpl ht hdeg hlow
  let admissible := fun f : Fin n → Fin 20 =>
    (∀ a b, 3 ≤ G.degree a → 3 ≤ G.degree b → G.Adj a b →
      (7 : ℤ) ≤ |((f a).val : ℤ) - (f b).val| ∧ |((f a).val : ℤ) - (f b).val| ≤ 13) ∧
    (∀ a x b, 3 ≤ G.degree a → G.degree x ≤ 2 → 3 ≤ G.degree b →
      G.Adj a x → G.Adj x b →
      ((f b).val + 20 - (f a).val) % 20 ≤ 6 ∨ 14 ≤ ((f b).val + 20 - (f a).val) % 20)
  let links : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    3 ≤ G.degree p.1 ∧ 3 ≤ G.degree p.2 ∧
    ∃ x y, G.degree x ≤ 2 ∧ G.degree y ≤ 2 ∧ G.Adj p.1 x ∧ G.Adj x y ∧ G.Adj y p.2
  let cost := fun f : Fin n → Fin 20 => (links.filter fun p => f p.1 = f p.2).card
  change ∃ f, admissible f at base
  change ∀ f, admissible f → 0 < cost f → ∃ g, admissible g ∧ cost g < cost f at improve
  obtain ⟨start, hstart⟩ := base
  let choices := Finset.univ.filter admissible
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image choices cost
    ⟨start, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart⟩⟩
  have hadm := (Finset.mem_filter.mp hf).2
  refine extend_from_core G ht f hadm.1 hadm.2 ?_
  intro a x y b ha hx hy hb hax hxy hyb heq
  have hlink : (a, b) ∈ links :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, x, y, hx, hy, hax, hxy, hyb⟩
  have hpos : 0 < cost f :=
    Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hlink, heq⟩⟩
  obtain ⟨g, hg, hlt⟩ := improve f hadm hpos
  exact hlt.not_ge (hmin g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H2_R2
