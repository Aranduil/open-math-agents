import FormalConjectures.ErdosProblems.«628»
import Mathlib

/-!
Disproof of Erdős Problem 628 (the Erdős–Lovász–Tihany conjecture).

Following the double-critical graph construction of Obinna Okechukwu,
*Universality of double-critical graphs: a disproof of the Erdős–Lovász conjecture*,
hexagon:2612.10134v1 (unmarked case, explicit parameters `d = 96`, `D = 2^21`, `M = 4096 * d`).
-/

namespace E628

universe u

section Mod_Comb

open SimpleGraph Finset


section Basics

variable {V W : Type*}

/-- Graph coloring of an induced set using `Fin k` directly on `V`. -/
def ColOn (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.Adj x y → f x ≠ f y

lemma colOn_iff_colorable_induce (G : SimpleGraph V) (S : Set V) (k : ℕ) (hk : 0 < k) :
    ColOn G S k ↔ (G.induce S).Colorable k := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨⟨fun x => f x.1, fun {x y} hxy => hf x.2 y.2 hxy⟩⟩
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v ∈ S then c ⟨v, h⟩ else ⟨0, hk⟩, fun {x y} hx hy hxy => ?_⟩
    simp only [dif_pos hx, dif_pos hy]
    exact c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy

lemma colorable_induce_of_subset {G : SimpleGraph V} {S₁ S₂ : Set V} {k : ℕ}
    (hsub : S₁ ⊆ S₂) (hc : (G.induce S₂).Colorable k) : (G.induce S₁).Colorable k := by
  rcases hc with ⟨c⟩
  exact ⟨⟨fun x => c ⟨x.1, hsub x.2⟩, fun {x y} hxy =>
    c.valid (v := ⟨x.1, hsub x.2⟩) (w := ⟨y.1, hsub y.2⟩) hxy⟩⟩

lemma colorable_induce_of_colorable {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (hc : G.Colorable k) : (G.induce S).Colorable k := by
  rcases hc with ⟨c⟩
  exact ⟨⟨fun x => c x.1, fun {x y} hxy => c.valid hxy⟩⟩

lemma colorable_of_equiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (hc : G.Colorable k) : H.Colorable k := by
  rcases hc with ⟨c⟩
  exact ⟨⟨fun w => c (e.symm w), fun {x y} hxy => c.valid (e.symm.map_rel_iff.mpr hxy)⟩⟩

lemma chromaticNumber_eq_of_colorable {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hc : G.Colorable k) (hnc : ¬ G.Colorable (k - 1)) :
    G.chromaticNumber = (k : ℕ∞) := by
  apply le_antisymm hc.chromaticNumber_le
  rw [le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt; push Not at hlt
  exact hnc (hm.mono (by omega))

/-- Helper: `Fin.cast` preserves equality of values. -/
lemma fin_eq_of_cast_eq {n m : ℕ} {h : n = m} {a b : Fin n}
    (heq : Fin.cast h a = Fin.cast h b) : a = b :=
  Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val heq)

/-- Vertex-critical graph of chromatic number `T ≥ 2`. -/
structure IsVtxCrit (G : SimpleGraph V) (T : ℕ) : Prop where
  two_le : 2 ≤ T
  col : G.Colorable T
  not_col : ¬ G.Colorable (T - 1)
  del_vtx : ∀ z : V, (G.induce ({z}ᶜ : Set V)).Colorable (T - 1)

/-- Double-critical graph of chromatic number `T ≥ 2`. -/
structure IsDoubleCrit (G : SimpleGraph V) (T : ℕ) : Prop extends IsVtxCrit G T where
  del_edge : ∀ u v : V, G.Adj u v → (G.induce ({u, v}ᶜ : Set V)).Colorable (T - 2)

lemma IsVtxCrit.nonempty {G : SimpleGraph V} {T : ℕ} (h : IsVtxCrit G T) : Nonempty V := by
  by_contra hne; rw [not_nonempty_iff] at hne
  exact h.not_col ⟨⟨fun v => (hne.false v).elim, fun {x _} _ => (hne.false x).elim⟩⟩

/-- Every vertex-critical graph (`T ≥ 2`) is connected. -/
lemma IsVtxCrit.connected {G : SimpleGraph V} {T : ℕ} (h : IsVtxCrit G T) : G.Connected := by
  refine { nonempty := h.nonempty, preconnected := fun u v => ?_ }
  by_contra hnr
  classical
  rcases h.del_vtx v with ⟨c1⟩
  rcases h.del_vtx u with ⟨c2⟩
  let f : V → Fin (T - 1) := fun x =>
    if hx : G.Reachable u x then c1 ⟨x, fun hxv => hnr (hxv ▸ hx)⟩
    else c2 ⟨x, fun hxu => hx (by rw [hxu])⟩
  apply h.not_col
  refine ⟨⟨f, fun {x y} hxy => ?_⟩⟩
  simp only [f]
  have hreach : G.Reachable u x ↔ G.Reachable u y :=
    ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩
  by_cases hx : G.Reachable u x
  · have hy := hreach.mp hx
    rw [dif_pos hx, dif_pos hy]
    exact c1.valid (v := ⟨x, fun hxv => hnr (hxv ▸ hx)⟩) (w := ⟨y, fun hyv => hnr (hyv ▸ hy)⟩) hxy
  · have hy : ¬ G.Reachable u y := fun hy => hx (hreach.mpr hy)
    rw [dif_neg hx, dif_neg hy]
    exact c2.valid (v := ⟨x, fun hxu => hx (by rw [hxu])⟩) (w := ⟨y, fun hyu => hy (by rw [hyu])⟩) hxy

lemma not_colorable_of_isNClique_subset {G : SimpleGraph V} {s : Finset V} {S : Set V} {n : ℕ}
    (hc : G.IsNClique n s) (hs : (s : Set V) ⊆ S) (hcol : (G.induce S).Colorable (n - 1))
    (hn : 1 ≤ n) : False := by
  classical
  rcases hcol with ⟨c⟩
  have hpos : 0 < n - 1 := by
    rcases Finset.card_pos.mp (by rw [hc.2]; omega) with ⟨a, ha⟩
    have := (c ⟨a, hs ha⟩).2; omega
  have hinj : Set.InjOn (fun x : V => if h : x ∈ S then c ⟨x, h⟩ else ⟨0, hpos⟩) (s : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    simp only [dif_pos (hs hx), dif_pos (hs hy)] at hxy
    exact c.valid (v := ⟨x, hs hx⟩) (w := ⟨y, hs hy⟩) (hc.1 hx hy hne) hxy
  have hcard : s.card ≤ n - 1 := by
    calc s.card = (s.image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
      _ = n - 1 := Fintype.card_fin _
  rw [hc.2] at hcard; omega

lemma IsDoubleCrit.cliqueFree {G : SimpleGraph V} {T : ℕ} (h : IsDoubleCrit G T)
    (hT : 3 ≤ T) (hnc : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y) : G.CliqueFree T := by
  intro s hs
  classical
  rcases hnc with ⟨x, y, hxy, hnadj⟩
  have hex_out : ∃ v : V, v ∉ s := by
    by_contra hall; push Not at hall; exact hnadj (hs.1 (hall x) (hall y) hxy)
  rcases hex_out with ⟨v, hv⟩
  rcases Finset.card_pos.mp (by rw [hs.2]; omega) with ⟨u, hu⟩
  have hedge : ∃ v' u' : V, v' ∉ s ∧ u' ∈ s ∧ G.Adj v' u' := by
    rcases h.connected.preconnected v u with ⟨w⟩
    induction w with
    | nil => exact (hv hu).elim
    | @cons a b c hab w' ih =>
      by_cases hb : b ∈ s
      · exact ⟨a, b, hv, hb, hab⟩
      · exact ih hb hu
  rcases hedge with ⟨v', u', hv', hu', hadj⟩
  have hclq : G.IsNClique (T - 1) (s.erase u') :=
    ⟨hs.1.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)),
     by rw [Finset.card_erase_of_mem hu', hs.2]⟩
  have hsub : ((s.erase u' : Finset V) : Set V) ⊆ ({v', u'}ᶜ : Set V) := by
    intro w hw; rw [Finset.mem_coe, Finset.mem_erase] at hw
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun heq => hv' (heq ▸ hw.2), hw.1⟩
  exact not_colorable_of_isNClique_subset hclq hsub (by simpa [Nat.sub_sub] using h.del_edge v' u' hadj) (by omega)

/-- Lifting a finite counterexample graph to any universe `u` refutes the statement of Erdős 628. -/
theorem not_erdos628_prop_of_doubleCrit {V₀ : Type} [Fintype V₀] {T : ℕ} (G : SimpleGraph V₀)
    (hT : 3 ≤ T) (hG : IsDoubleCrit G T) (hnc : ∃ x y : V₀, x ≠ y ∧ ¬ G.Adj x y) :
    ¬ (∀ (V : Type u) [Fintype V] (H : SimpleGraph V) (k : ℕ),
        H.chromaticNumber = (k : ℕ∞) →
        H.CliqueFree k →
        ∀ a b : ℕ, a ≥ 2 → b ≥ 2 → a + b = k + 1 →
        ∃ (s : Set V),
          (H.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
          (H.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)) := by
  intro hall
  let H : SimpleGraph (ULift.{u} V₀) := {
    Adj := fun x y => G.Adj x.down y.down
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => G.loopless.irrefl x.down h⟩
  }
  let e : G ≃g H := {
    toFun := ULift.up, invFun := ULift.down,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl
  }
  have hH_dc : IsDoubleCrit H T := {
    two_le := hG.two_le
    col := colorable_of_equiv e hG.col
    not_col := fun hc => hG.not_col (colorable_of_equiv e.symm hc)
    del_vtx := fun z => by
      rcases hG.del_vtx z.down with ⟨c⟩
      exact ⟨⟨fun x => c ⟨x.1.down, fun hx => x.2 (ULift.ext _ _ hx)⟩,
              fun {x y} hxy => c.valid (v := ⟨x.1.down, fun hx => x.2 (ULift.ext _ _ hx)⟩)
                (w := ⟨y.1.down, fun hy => y.2 (ULift.ext _ _ hy)⟩) hxy⟩⟩
    del_edge := fun x y hxy => by
      rcases hG.del_edge x.down y.down hxy with ⟨c⟩
      have hmem : ∀ w : ({x, y}ᶜ : Set (ULift.{u} V₀)), w.1.down ∈ ({x.down, y.down}ᶜ : Set V₀) :=
        fun w hw => w.2 (hw.elim (fun h => Or.inl (ULift.ext _ _ h)) (fun h => Or.inr (ULift.ext _ _ h)))
      exact ⟨⟨fun w => c ⟨w.1.down, hmem w⟩,
              fun {a b} hab => c.valid (v := ⟨a.1.down, hmem a⟩) (w := ⟨b.1.down, hmem b⟩) hab⟩⟩
  }
  rcases hnc with ⟨x, y, hxy, hnadj⟩
  have hchrom := chromaticNumber_eq_of_colorable (by omega) hH_dc.col hH_dc.not_col
  have hcf := hH_dc.cliqueFree hT ⟨ULift.up x, ULift.up y, fun h => hxy (congrArg ULift.down h), hnadj⟩
  rcases hall (ULift.{u} V₀) H T hchrom hcf 2 (T - 1) (by omega) (by omega) (by omega)
    with ⟨s, hs, hsc⟩
  have hedge : ∃ x ∈ s, ∃ y ∈ s, H.Adj x y := by
    by_contra hno; push Not at hno
    have h1 : (H.induce s).Colorable 1 := ⟨⟨fun _ => 0, fun {a b} hab => (hno a.1 a.2 b.1 b.2 hab).elim⟩⟩
    exact absurd (hs.trans (by simpa using h1.chromaticNumber_le)) (by decide)
  rcases hedge with ⟨u, hu, v, hv, huv⟩
  have hsub : sᶜ ⊆ ({u, v}ᶜ : Set (ULift.{u} V₀)) := fun w hw hwuv =>
    hwuv.elim (fun h => hw (h ▸ hu)) (fun h => hw (h ▸ hv))
  have hge : ((T - 1 : ℕ) : ℕ∞) ≤ ((T - 2 : ℕ) : ℕ∞) :=
    hsc.trans (colorable_induce_of_subset hsub (hH_dc.del_edge u v huv)).chromaticNumber_le
  have : T - 1 ≤ T - 2 := by exact_mod_cast hge
  omega

/-- Extend a `(T - 1)`-coloring of `G - {z}` to a `T`-coloring of `G` with `{z}` singleton in color `T - 1`. -/
def liftDelVtx {G : SimpleGraph V} {T : ℕ} (hT : 2 ≤ T) {z : V} [DecidableEq V]
    (d : (G.induce ({z}ᶜ : Set V)).Coloring (Fin (T - 1))) : G.Coloring (Fin T) where
  toFun v := if hv : v = z then ⟨T - 1, by omega⟩
    else ⟨(d ⟨v, hv⟩).1, by have := (d ⟨v, hv⟩).2; omega⟩
  map_rel' := by
    intro u v huv
    by_cases hu : u = z <;> by_cases hv : v = z
    · subst hu; subst hv; exact (G.loopless.irrefl _ huv).elim
    · simp only [dif_pos hu, dif_neg hv]; intro h
      have h1 := (d ⟨v, hv⟩).2; have h2 : T - 1 = (d ⟨v, hv⟩).1 := congrArg Fin.val h; omega
    · simp only [dif_neg hu, dif_pos hv]; intro h
      have h1 := (d ⟨u, hu⟩).2; have h2 : (d ⟨u, hu⟩).1 = T - 1 := congrArg Fin.val h; omega
    · simp only [dif_neg hu, dif_neg hv]; intro h
      have hval : (d ⟨u, hu⟩).1 = (d ⟨v, hv⟩).1 := Fin.mk.inj h
      exact d.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Fin.ext hval)

lemma liftDelVtx_self {G : SimpleGraph V} {T : ℕ} (hT : 2 ≤ T) {z : V} [DecidableEq V]
    (d : (G.induce ({z}ᶜ : Set V)).Coloring (Fin (T - 1))) :
    (liftDelVtx hT d z).1 = T - 1 := by
  change (if hv : z = z then (⟨T - 1, _⟩ : Fin T) else _).1 = T - 1; simp

lemma liftDelVtx_ne {G : SimpleGraph V} {T : ℕ} (hT : 2 ≤ T) {z v : V} [DecidableEq V]
    (d : (G.induce ({z}ᶜ : Set V)).Coloring (Fin (T - 1))) (hv : v ≠ z) :
    (liftDelVtx hT d v).1 = (d ⟨v, hv⟩).1 := by
  change (if h : v = z then (⟨T - 1, _⟩ : Fin T) else ⟨(d ⟨v, h⟩).1, _⟩).1 = (d ⟨v, hv⟩).1
  simp [hv]

end Basics

section Join

/-- Homogeneous `w`-fold join of a graph `G`. -/
def joinPow (w : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin w × V) where
  Adj p q := p.1 ≠ q.1 ∨ G.Adj p.2 q.2
  symm := ⟨by rintro ⟨i, u⟩ ⟨j, v⟩ (h | h); exact Or.inl h.symm; exact Or.inr h.symm⟩
  loopless := ⟨by rintro ⟨i, u⟩ (h | h); exact h rfl; exact G.loopless.irrefl u h⟩

lemma joinPow_colorable {w T : ℕ} {V : Type*} {G : SimpleGraph V} (hc : G.Colorable T) :
    (joinPow w G).Colorable (w * T) := by
  rcases hc with ⟨c⟩
  refine ⟨⟨fun p => ⟨p.1.1 * T + (c p.2).1, by
    have hp : p.1.1 + 1 ≤ w := p.1.2; have hc' := (c p.2).2; nlinarith⟩, fun {p q} hpq heq => ?_⟩⟩
  have hv : p.1.1 * T + (c p.2).1 = q.1.1 * T + (c q.2).1 := congrArg Fin.val heq
  have hsame : p.1.1 = q.1.1 := by
    by_contra hne; have hp' := (c p.2).2; have hq' := (c q.2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right T (show p.1.1 + 1 ≤ q.1.1 by omega); nlinarith
    · have := Nat.mul_le_mul_right T (show q.1.1 + 1 ≤ p.1.1 by omega); nlinarith
  rcases hpq with hne | hadj
  · exact hne (Fin.ext hsame)
  · rw [hsame] at hv; exact c.valid hadj (Fin.ext (Nat.add_left_cancel hv))

lemma joinPow_palette_decomp {w T : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsVtxCrit G T) (f : (joinPow w G).Coloring (Fin (w * T))) :
    let P : Fin w → Finset (Fin (w * T)) := fun j => Finset.univ.image (fun v : V => f (j, v))
    (∀ j, (P j).card = T) ∧
    (Pairwise fun j₁ j₂ => Disjoint (P j₁) (P j₂)) ∧
    (∀ col : Fin (w * T), ∃ j : Fin w, col ∈ P j) := by
  classical
  intro P
  have hdisj : Pairwise fun j₁ j₂ => Disjoint (P j₁) (P j₂) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro col h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
    exact f.valid (v := (j₁, u)) (w := (j₂, v)) (Or.inl hne) hv.symm
  have hge : ∀ j : Fin w, T ≤ (P j).card := by
    intro j; by_contra hlt; push Not at hlt
    let e := (P j).equivFin
    have hcol : G.Colorable (P j).card :=
      ⟨⟨fun v => e ⟨f (j, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩,
        fun {u v} huv heq => f.valid (v := (j, u)) (w := (j, v)) (Or.inr huv)
          (congrArg Subtype.val (e.injective heq))⟩⟩
    exact hG.not_col (hcol.mono (by omega))
  have hcard_union : (Finset.univ.biUnion P).card = ∑ j : Fin w, (P j).card :=
    Finset.card_biUnion (fun a _ b _ hab => hdisj hab)
  have hsum_le : ∑ j : Fin w, (P j).card ≤ w * T := by
    rw [← hcard_union]
    calc (Finset.univ.biUnion P).card ≤ (Finset.univ : Finset (Fin (w * T))).card := Finset.card_le_univ _
      _ = w * T := Fintype.card_fin _
  have hcard_eq : ∀ j : Fin w, (P j).card = T := by
    intro i; by_contra hne
    have hgt : T < (P i).card := lt_of_le_of_ne (hge i) (Ne.symm hne)
    have hlt_sum : w * T < ∑ j : Fin w, (P j).card := by
      calc w * T = ∑ _j : Fin w, T := by simp
        _ < ∑ j : Fin w, (P j).card := Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ _, hgt⟩
    omega
  have hunion_eq : Finset.univ.biUnion P = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [hcard_union, Fintype.card_fin]; simp [hcard_eq]
  refine ⟨hcard_eq, hdisj, fun col =>
    (Finset.mem_biUnion.mp (by rw [hunion_eq]; exact Finset.mem_univ col)).imp fun _ h => h.2⟩

/-- Disjoint interval offsets for `k : Fin w → ℕ`. -/
def finOff {w : ℕ} (k : Fin w → ℕ) (i : Fin w) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), k j

lemma finOff_add_le {w : ℕ} (k : Fin w → ℕ) (i : Fin w) :
    finOff k i + k i ≤ ∑ j : Fin w, k j := by
  have hdisj : i ∉ Finset.univ.filter (· < i) := by simp
  calc finOff k i + k i = ∑ j ∈ insert i (Finset.univ.filter (· < i)), k j := by
        rw [Finset.sum_insert hdisj, add_comm]; rfl
    _ ≤ ∑ j : Fin w, k j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma finOff_sep {w : ℕ} (k : Fin w → ℕ) {i j : Fin w} (hij : i < j) :
    finOff k i + k i ≤ finOff k j := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx').2 hij⟩
  have hdisj : i ∉ Finset.univ.filter (· < i) := by simp
  calc finOff k i + k i = ∑ x ∈ insert i (Finset.univ.filter (· < i)), k x := by
        rw [Finset.sum_insert hdisj, add_comm]; rfl
    _ ≤ finOff k j := Finset.sum_le_sum_of_subset hsub

lemma finOff_val_ne {w : ℕ} (k : Fin w → ℕ) {i j : Fin w} (hij : i ≠ j)
    {a b : ℕ} (ha : a < k i) (hb : b < k j) : finOff k i + a ≠ finOff k j + b := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := finOff_sep k hlt; omega
  · have := finOff_sep k hgt; omega

lemma sum_one_sub {w T : ℕ} (hT : 2 ≤ T) (i₀ : Fin w) :
    ∑ i : Fin w, (if i = i₀ then T - 1 else T) = w * T - 1 := by
  have heq : ∑ i : Fin w, (if i = i₀ then T - 1 else T) + 1 = w * T := by
    calc ∑ i : Fin w, (if i = i₀ then T - 1 else T) + 1
        = ∑ i : Fin w, ((if i = i₀ then T - 1 else T) + if i = i₀ then 1 else 0) := by
            rw [Finset.sum_add_distrib]; simp
      _ = ∑ _i : Fin w, T := Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀ <;> simp [hi]; omega
      _ = w * T := by simp
  omega

lemma finOff_lt_one_sub {w T : ℕ} (hT : 2 ≤ T) (i₀ i : Fin w) {a : ℕ}
    (ha : a < if i = i₀ then T - 1 else T) :
    finOff (fun j => if j = i₀ then T - 1 else T) i + a < w * T - 1 := by
  have h := finOff_add_le (fun j => if j = i₀ then T - 1 else T) i
  rw [sum_one_sub hT i₀] at h
  omega

/-- Reindexing colorings across `joinPow w G`. -/
lemma joinPow_combine_colorings {w N : ℕ} {V : Type*} {G : SimpleGraph V}
    {S : Fin w → Set V} {k : Fin w → ℕ}
    (hsum : ∑ i : Fin w, k i ≤ N)
    (hc : ∀ i : Fin w, (G.induce (S i)).Colorable (k i))
    (hk : ∀ i : Fin w, 0 < k i) :
    ∃ f : Fin w × V → Fin N,
      (∀ i u v, u ∈ S i → v ∈ S i → G.Adj u v → f (i, u) ≠ f (i, v)) ∧
      (∀ i j u v, i ≠ j → f (i, u) ≠ f (j, v)) := by
  classical
  have hcol : ∀ i : Fin w, ∃ g : V → Fin (k i), ∀ u v, u ∈ S i → v ∈ S i → G.Adj u v → g u ≠ g v :=
    fun i => (colOn_iff_colorable_induce G (S i) (k i) (hk i)).mpr (hc i)
  choose g hg using hcol
  let f : Fin w × V → Fin N := fun p =>
    ⟨finOff k p.1 + (g p.1 p.2).1, by have h1 := (g p.1 p.2).2; have h2 := finOff_add_le k p.1; omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i u v hu hv huv heq
    exact hg i u v hu hv huv (Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
  · intro i j u v hij heq
    exact finOff_val_ne k hij (g i u).2 (g j v).2 (congrArg Fin.val heq)

lemma joinPow_vtxCrit {w T : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hw : 1 ≤ w) (hG : IsVtxCrit G T) : IsVtxCrit (joinPow w G) (w * T) where
  two_le := by have := hG.two_le; nlinarith
  col := joinPow_colorable hG.col
  not_col := by
    intro ⟨f⟩
    let P : Fin w → Finset (Fin (w * T - 1)) := fun j => Finset.univ.image (fun v : V => f (j, v))
    have hdisj : Pairwise fun j₁ j₂ => Disjoint (P j₁) (P j₂) := fun j₁ j₂ hne =>
      Finset.disjoint_left.mpr fun col h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
        exact f.valid (v := (j₁, u)) (w := (j₂, v)) (Or.inl hne) hv.symm
    have hge : ∀ j : Fin w, T ≤ (P j).card := fun j => by
      by_contra hlt; push Not at hlt
      let e := (P j).equivFin
      have hc : G.Colorable (P j).card :=
        ⟨⟨fun v => e ⟨f (j, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩,
          fun {u v} huv heq => f.valid (v := (j, u)) (w := (j, v)) (Or.inr huv)
            (congrArg Subtype.val (e.injective heq))⟩⟩
      exact hG.not_col (hc.mono (by omega))
    have hsum : w * T ≤ w * T - 1 := by
      calc w * T = ∑ _j : Fin w, T := by simp
        _ ≤ ∑ j : Fin w, (P j).card := Finset.sum_le_sum fun j _ => hge j
        _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion fun a _ b _ hab => hdisj hab).symm
        _ ≤ (Finset.univ : Finset (Fin (w * T - 1))).card := Finset.card_le_univ _
        _ = w * T - 1 := Fintype.card_fin _
    have := hG.two_le
    have : 1 ≤ w * T := by nlinarith
    omega
  del_vtx := by
    rintro ⟨i₀, z₀⟩; classical
    let S : Fin w → Set V := fun i => if i = i₀ then {z₀}ᶜ else Set.univ
    let k : Fin w → ℕ := fun i => if i = i₀ then T - 1 else T
    have hc : ∀ i : Fin w, (G.induce (S i)).Colorable (k i) := fun i => by
      by_cases hi : i = i₀
      · subst hi; dsimp only [S, k]; rw [if_pos rfl, if_pos rfl]; exact hG.del_vtx z₀
      · simpa [S, k, hi] using colorable_induce_of_colorable hG.col
    have hk : ∀ i : Fin w, 0 < k i := fun i => by
      have := hG.two_le; by_cases hi : i = i₀ <;> simp [k, hi] <;> omega
    rcases joinPow_combine_colorings (le_of_eq (sum_one_sub hG.two_le i₀)) hc hk with ⟨f, hsame, hdiff⟩
    refine ⟨⟨fun p => f p.1, fun {p q} hpq => ?_⟩⟩
    rcases p with ⟨⟨i, u⟩, hp⟩; rcases q with ⟨⟨j, v⟩, hq⟩
    rcases hpq with hij | hadj
    · exact hdiff i j u v hij
    · by_cases hij : i = j
      · subst hij
        refine hsame i u v ?_ ?_ hadj
        · by_cases hi : i = i₀
          · subst hi; simp only [S, if_pos rfl, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact fun hu => hp (by simp [hu])
          · simp [S, hi]
        · by_cases hi : i = i₀
          · subst hi; simp only [S, if_pos rfl, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact fun hv => hq (by simp [hv])
          · simp [S, hi]
      · exact hdiff i j u v hij

lemma joinPow_del_cross_edge {w T : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsVtxCrit G T) {i₁ i₂ : Fin w} (hne : i₁ ≠ i₂) (u₁ u₂ : V) :
    ((joinPow w G).induce ({(i₁, u₁), (i₂, u₂)}ᶜ : Set (Fin w × V))).Colorable (w * T - 2) := by
  classical
  let S : Fin w → Set V := fun i =>
    if i = i₁ then {u₁}ᶜ else if i = i₂ then {u₂}ᶜ else Set.univ
  let k : Fin w → ℕ := fun i => if i = i₁ ∨ i = i₂ then T - 1 else T
  have hsum : ∑ i : Fin w, k i ≤ w * T - 2 := by
    have h2 : ∑ i : Fin w, (if i = i₁ ∨ i = i₂ then 1 else 0) = 2 := by
      have : Finset.univ.filter (fun i : Fin w => i = i₁ ∨ i = i₂) = {i₁, i₂} := by ext i; simp
      rw [← Finset.card_filter, this, Finset.card_pair hne]
    have heq : ∑ i : Fin w, k i + 2 = w * T := by
      calc ∑ i : Fin w, k i + 2
          = ∑ i : Fin w, (k i + if i = i₁ ∨ i = i₂ then 1 else 0) := by
              rw [Finset.sum_add_distrib, h2]
        _ = ∑ _i : Fin w, T := Finset.sum_congr rfl fun i _ => by
              by_cases hi : i = i₁ ∨ i = i₂ <;> simp [k, hi]; have := hG.two_le; omega
        _ = w * T := by simp
    omega
  have hc : ∀ i : Fin w, (G.induce (S i)).Colorable (k i) := fun i => by
    by_cases h1 : i = i₁
    · subst h1; dsimp only [S, k]; rw [if_pos rfl, if_pos (Or.inl rfl)]; exact hG.del_vtx u₁
    · by_cases h2 : i = i₂
      · subst h2; dsimp only [S, k]; rw [if_neg h1, if_pos rfl, if_pos (Or.inr rfl)]; exact hG.del_vtx u₂
      · simpa [S, k, h1, h2] using colorable_induce_of_colorable hG.col
  have hk : ∀ i : Fin w, 0 < k i := fun i => by
    have := hG.two_le; by_cases hi : i = i₁ ∨ i = i₂ <;> simp [k, hi] <;> omega
  rcases joinPow_combine_colorings hsum hc hk with ⟨f, hsame, hdiff⟩
  refine ⟨⟨fun p => f p.1, fun {p q} hpq => ?_⟩⟩
  rcases p with ⟨⟨i, u⟩, hp⟩; rcases q with ⟨⟨j, v⟩, hq⟩
  rcases hpq with hij | hadj
  · exact hdiff i j u v hij
  · by_cases hij : i = j
    · subst hij
      refine hsame i u v ?_ ?_ hadj
      · by_cases h1 : i = i₁
        · subst h1; simp only [S, if_pos rfl, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun hu => hp (Or.inl (by simp [hu]))
        · by_cases h2 : i = i₂
          · subst h2; simp only [S, if_neg h1]
            exact fun hu => hp (Or.inr (by simp [Set.mem_singleton_iff.mp hu]))
          · simp [S, h1, h2]
      · by_cases h1 : i = i₁
        · subst h1; simp only [S, if_pos rfl, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun hv => hq (Or.inl (by simp [hv]))
        · by_cases h2 : i = i₂
          · subst h2; simp only [S, if_neg h1]
            exact fun hv => hq (Or.inr (by simp [Set.mem_singleton_iff.mp hv]))
          · simp [S, h1, h2]
    · exact hdiff i j u v hij

lemma joinPow_del_same_two {w T : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsVtxCrit G T) (i₀ : Fin w) (u v : V)
    (hdel : (G.induce ({u, v}ᶜ : Set V)).Colorable (T - 2)) (hT3 : 3 ≤ T) :
    ((joinPow w G).induce ({(i₀, u), (i₀, v)}ᶜ : Set (Fin w × V))).Colorable (w * T - 2) := by
  classical
  let S : Fin w → Set V := fun i => if i = i₀ then {u, v}ᶜ else Set.univ
  let k : Fin w → ℕ := fun i => if i = i₀ then T - 2 else T
  have hsum : ∑ i : Fin w, k i ≤ w * T - 2 := by
    have heq : ∑ i : Fin w, k i + 2 = w * T := by
      calc ∑ i : Fin w, k i + 2
          = ∑ i : Fin w, (k i + if i = i₀ then 2 else 0) := by
              rw [Finset.sum_add_distrib]; simp
        _ = ∑ _i : Fin w, T := Finset.sum_congr rfl fun i _ => by
              by_cases hi : i = i₀ <;> simp [k, hi]; omega
        _ = w * T := by simp
    omega
  have hc : ∀ i : Fin w, (G.induce (S i)).Colorable (k i) := fun i => by
    by_cases hi : i = i₀
    · subst hi; dsimp only [S, k]; rw [if_pos rfl, if_pos rfl]; exact hdel
    · simpa [S, k, hi] using colorable_induce_of_colorable hG.col
  have hk : ∀ i : Fin w, 0 < k i := fun i => by
    by_cases hi : i = i₀ <;> simp [k, hi] <;> omega
  rcases joinPow_combine_colorings hsum hc hk with ⟨f, hsame, hdiff⟩
  refine ⟨⟨fun p => f p.1, fun {p q} hpq => ?_⟩⟩
  rcases p with ⟨⟨i, a⟩, hp⟩; rcases q with ⟨⟨j, b⟩, hq⟩
  rcases hpq with hij | hadj
  · exact hdiff i j a b hij
  · by_cases hij : i = j
    · subst hij
      refine hsame i a b ?_ ?_ hadj
      · by_cases hi : i = i₀
        · subst hi; simp only [S, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun ha => hp (Or.inl (by simp [ha])), fun ha => hp (Or.inr (by simp [ha]))⟩
        · simp [S, hi]
      · by_cases hi : i = i₀
        · subst hi; simp only [S, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun hb => hq (Or.inl (by simp [hb])), fun hb => hq (Or.inr (by simp [hb]))⟩
        · simp [S, hi]
    · exact hdiff i j a b hij

end Join

section Extensions

def addStable {V A : Type*} (G : SimpleGraph V) (nbr : A → Set V) : SimpleGraph (V ⊕ A) where
  Adj p q :=
    match p, q with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr a => u ∈ nbr a
    | Sum.inr a, Sum.inl u => u ∈ nbr a
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | a) (v | b) h; exact h.symm; exact h; exact h; exact h⟩
  loopless := ⟨by rintro (u | a) h; exact G.loopless.irrefl u h; exact h⟩

structure ExtOf {V : Type*} (G : SimpleGraph V) (T : ℕ) where
  m : ℕ
  hm : 0 < m
  nbr : Fin m → Set V
  nbr_ne : ∀ a, (nbr a).Nonempty
  no_T_col : ¬ (addStable G nbr).Colorable T
  del_edge : ∀ a z, z ∈ nbr a →
    ((addStable G nbr).induce ({Sum.inl z, Sum.inr a}ᶜ : Set (V ⊕ Fin m))).Colorable (T - 1)

lemma ExtOf.blocks_some {V : Type*} {G : SimpleGraph V} {T : ℕ}
    (e : ExtOf G T) (c : G.Coloring (Fin T)) :
    ∃ a : Fin e.m, ∀ col : Fin T, ∃ v ∈ e.nbr a, c v = col := by
  by_contra hno; push Not at hno
  choose free hfree using hno
  apply e.no_T_col
  refine ⟨⟨fun p => match p with | Sum.inl v => c v | Sum.inr a => free a, ?_⟩⟩
  rintro (u | a) (v | b) h
  · exact c.valid h
  · exact hfree b u h
  · exact fun heq => hfree a v h heq.symm
  · exact h.elim

lemma ExtOf.blocks_only {V : Type*} {G : SimpleGraph V} {T : ℕ} (hG : IsVtxCrit G T)
    (e : ExtOf G T) (a : Fin e.m) :
    ∃ c : G.Coloring (Fin T), ∀ b : Fin e.m, b ≠ a → ∃ col : Fin T, ∀ v ∈ e.nbr b, c v ≠ col := by
  classical
  rcases e.nbr_ne a with ⟨z, hz⟩
  rcases e.del_edge a z hz with ⟨d⟩
  have hT2 := hG.two_le
  let c : G.Coloring (Fin T) := {
    toFun := fun v =>
      if hv : v = z then ⟨T - 1, by omega⟩
      else ⟨(d ⟨Sum.inl v, by simp [hv]⟩).1, by have := (d ⟨Sum.inl v, by simp [hv]⟩).2; omega⟩
    map_rel' := fun {u v} huv => by
      by_cases hu : u = z <;> by_cases hv : v = z
      · subst hu; subst hv; exact (G.loopless.irrefl _ huv).elim
      · simp only [dif_pos hu, dif_neg hv]; intro heq
        have h1 := (d ⟨Sum.inl v, by simp [hv]⟩).2; have h2 : T - 1 = (d ⟨Sum.inl v, by simp [hv]⟩).1 := congrArg Fin.val heq; omega
      · simp only [dif_neg hu, dif_pos hv]; intro heq
        have h1 := (d ⟨Sum.inl u, by simp [hu]⟩).2; have h2 : (d ⟨Sum.inl u, by simp [hu]⟩).1 = T - 1 := congrArg Fin.val heq; omega
      · simp only [dif_neg hu, dif_neg hv]; intro heq
        exact d.valid (v := ⟨Sum.inl u, by simp [hu]⟩) (w := ⟨Sum.inl v, by simp [hv]⟩)
          huv (Fin.ext (show (d ⟨Sum.inl u, by simp [hu]⟩).1 = (d ⟨Sum.inl v, by simp [hv]⟩).1 from Fin.mk.inj heq))
  }
  refine ⟨c, fun b hb => ?_⟩
  let colb : Fin (T - 1) := d ⟨Sum.inr b, by simp [hb]⟩
  refine ⟨⟨colb.1, by omega⟩, fun v hv heq => ?_⟩
  have hval : (c v).1 = colb.1 := congrArg Fin.val heq
  by_cases hvn : v = z
  · have hc_v : (c v).1 = T - 1 := by simp [c, hvn]
    have := colb.2; omega
  · have hc_v : (c v).1 = (d ⟨Sum.inl v, by simp [hvn]⟩).1 := by simp [c, hvn]
    exact d.valid (v := ⟨Sum.inl v, by simp [hvn]⟩) (w := ⟨Sum.inr b, by simp [hb]⟩)
      hv (Fin.ext (hc_v.symm.trans hval))

structure HasBitProp {V : Type*} (P : SimpleGraph V) (T : ℕ) where
  crit : IsVtxCrit P T
  part : Bool → Set V
  V_ne : ∀ b, (part b).Nonempty
  disj : Disjoint (part false) (part true)
  cover : part false ∪ part true = Set.univ
  blocks_some : ∀ c : P.Coloring (Fin T), ∃ b : Bool, ∀ col : Fin T, ∃ v ∈ part b, c v = col
  del_class : ∀ b : Bool, ∀ z ∈ part b,
    ∃ d : (P.induce ({z}ᶜ : Set V)).Coloring (Fin (T - 1)),
    ∃ col : Fin (T - 1), ∀ v : ({z}ᶜ : Set V), d v = col → v.1 ∈ part b

lemma HasBitProp.not_mem_other {V : Type*} {P : SimpleGraph V} {T : ℕ} (hP : HasBitProp P T)
    {b : Bool} {v : V} (hv : v ∈ hP.part b) : v ∉ hP.part (!b) := by
  intro hv'; cases b
  · exact Set.disjoint_left.mp hP.disj hv hv'
  · exact Set.disjoint_left.mp hP.disj hv' hv

lemma HasBitProp.exists_class_in {V : Type*} {P : SimpleGraph V} {T : ℕ} (hP : HasBitProp P T) (b : Bool) :
    ∃ c : P.Coloring (Fin T), ∃ col : Fin T, ∀ v : V, c v = col → v ∈ hP.part b := by
  classical
  rcases hP.V_ne b with ⟨z, hz⟩
  rcases hP.del_class b z hz with ⟨d, col, hcol⟩
  refine ⟨liftDelVtx hP.crit.two_le d, ⟨col.1, by have := hP.crit.two_le; omega⟩, fun v hv => ?_⟩
  have hval : (liftDelVtx hP.crit.two_le d v).1 = col.1 := congrArg Fin.val hv
  by_cases hvn : v = z
  · subst hvn; rw [liftDelVtx_self] at hval; have := col.2; omega
  · rw [liftDelVtx_ne _ _ hvn] at hval; exact hcol ⟨v, hvn⟩ (Fin.ext hval)

/-- Master assembler for `(R * T - 1)`-colorings of `addStable (joinPow R F) nbr`. -/
lemma joinStable_assemble {R T m : ℕ} {FV : Type*} {F : SimpleGraph FV}
    (hT2 : 2 ≤ T) (nbr : Fin m → Set (Fin R × FV))
    (r_drop : Fin R) (S : Fin R → Set FV)
    (g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = r_drop then T - 1 else T)))
    (SA : Set (Fin m))
    (hserve : ∀ a ∈ SA, ∃ (r : Fin R) (col : Fin (if r = r_drop then T - 1 else T)),
      ∀ v : FV, ∀ hv : v ∈ S r, (r, v) ∈ nbr a → g r ⟨v, hv⟩ ≠ col) :
    ((addStable (joinPow R F) nbr).induce
      {p : (Fin R × FV) ⊕ Fin m | match p with | Sum.inl q => q.2 ∈ S q.1 | Sum.inr a => a ∈ SA}).Colorable (R * T - 1) := by
  classical
  let k : Fin R → ℕ := fun r => if r = r_drop then T - 1 else T
  choose srvR srvCol hsrv using hserve
  let f : {p : (Fin R × FV) ⊕ Fin m | match p with | Sum.inl q => q.2 ∈ S q.1 | Sum.inr a => a ∈ SA} → Fin (R * T - 1) :=
    fun p => match hp : p.1 with
      | Sum.inl q => ⟨finOff k q.1 + (g q.1 ⟨q.2, by simpa [hp] using p.2⟩).1,
          finOff_lt_one_sub hT2 r_drop q.1 (g q.1 ⟨q.2, by simpa [hp] using p.2⟩).2⟩
      | Sum.inr a => ⟨finOff k (srvR a (by simpa [hp] using p.2)) + (srvCol a (by simpa [hp] using p.2)).1,
          finOff_lt_one_sub hT2 r_drop _ (srvCol a (by simpa [hp] using p.2)).2⟩
  refine ⟨⟨f, ?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  cases x with
  | inl q1 =>
    cases y with
    | inl q2 =>
      rcases hxy with hne | hadj
      · exact fun heq => finOff_val_ne k hne (g q1.1 ⟨q1.2, hx⟩).2 (g q2.1 ⟨q2.2, hy⟩).2 (congrArg Fin.val heq)
      · by_cases hq : q1.1 = q2.1
        · rcases q1 with ⟨i1, u1⟩; rcases q2 with ⟨i2, u2⟩; dsimp at hq hx hy hadj; subst hq
          intro heq
          exact (g i1).valid (v := ⟨u1, hx⟩) (w := ⟨u2, hy⟩) hadj (Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
        · exact fun heq => finOff_val_ne k hq (g q1.1 ⟨q1.2, hx⟩).2 (g q2.1 ⟨q2.2, hy⟩).2 (congrArg Fin.val heq)
    | inr a2 =>
      intro heq
      have hval : finOff k q1.1 + (g q1.1 ⟨q1.2, hx⟩).1 = finOff k (srvR a2 hy) + (srvCol a2 hy).1 := congrArg Fin.val heq
      by_cases hr : q1.1 = srvR a2 hy
      · rcases q1 with ⟨i1, u1⟩; dsimp at hr hval hx hxy; subst hr
        exact hsrv a2 hy u1 hx hxy (Fin.ext (Nat.add_left_cancel hval))
      · exact finOff_val_ne k hr (g q1.1 ⟨q1.2, hx⟩).2 (srvCol a2 hy).2 hval
  | inr a1 =>
    cases y with
    | inl q2 =>
      intro heq
      have hval : finOff k (srvR a1 hx) + (srvCol a1 hx).1 = finOff k q2.1 + (g q2.1 ⟨q2.2, hy⟩).1 := congrArg Fin.val heq
      by_cases hr : q2.1 = srvR a1 hx
      · rcases q2 with ⟨i2, u2⟩; dsimp at hr hval hy hxy; subst hr
        exact hsrv a1 hx u2 hy hxy (Fin.ext (Nat.add_left_cancel hval.symm))
      · exact finOff_val_ne k (Ne.symm hr) (srvCol a1 hx).2 (g q2.1 ⟨q2.2, hy⟩).2 hval
    | inr a2 => exact hxy.elim

/-- Two-vertex extension of `joinPow R P` using the bit property on factor `r₀` (built in 30 lines via `joinStable_assemble`!). -/
def twoExtOfBitProp {R T : ℕ} {V : Type*} [Fintype V] {P : SimpleGraph V}
    (hP : HasBitProp P T) (r₀ : Fin R) : ExtOf (joinPow R P) (R * T) where
  m := 2
  hm := by omega
  nbr := fun a => {p : Fin R × V | p.1 = r₀ → p.2 ∈ hP.part (decide (a.1 = 1))}
  nbr_ne := fun a => let ⟨v, hv⟩ := hP.V_ne (decide (a.1 = 1)); ⟨(r₀, v), fun _ => hv⟩
  no_T_col := by
    classical
    intro ⟨f⟩
    let g : (joinPow R P).Coloring (Fin (R * T)) := ⟨fun p => f (Sum.inl p), fun {p q} h => f.valid h⟩
    have ⟨hcard, _, hcov⟩ := joinPow_palette_decomp hP.crit g
    let P0 : Finset (Fin (R * T)) := Finset.univ.image (fun v : V => g (r₀, v))
    let e := P0.equivFin
    have hT_eq : P0.card = T := hcard r₀
    let c0 : P.Coloring (Fin T) := {
      toFun := fun v => Fin.cast hT_eq (e ⟨g (r₀, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
      map_rel' := fun {u v} huv heq =>
        g.valid (v := (r₀, u)) (w := (r₀, v)) (Or.inr huv) (congrArg Subtype.val (e.injective (fin_eq_of_cast_eq heq)))
    }
    rcases hP.blocks_some c0 with ⟨b, hb⟩
    let a : Fin 2 := if b then 1 else 0
    have ha_b : decide (a.1 = 1) = b := by cases b <;> decide
    rcases hcov (f (Sum.inr a)) with ⟨r, hr⟩
    rcases Finset.mem_image.mp hr with ⟨v, _, hv⟩
    by_cases hrr : r = r₀
    · subst hrr
      rcases hb (Fin.cast hT_eq (e ⟨f (Sum.inr a), hr⟩)) with ⟨w, hw, hcw⟩
      have hgw : g (r, w) = f (Sum.inr a) := congrArg Subtype.val (e.injective (fin_eq_of_cast_eq hcw))
      exact f.valid (v := Sum.inl (r, w)) (w := Sum.inr a) (fun _ => by simpa [ha_b] using hw) hgw
    · exact f.valid (v := Sum.inl (r, v)) (w := Sum.inr a) (fun h => (hrr h).elim) hv
  del_edge := by
    intro a z hz; classical
    let b : Bool := decide (a.1 = 1)
    let a' : Fin 2 := if b then 0 else 1
    have ha'_b : decide (a'.1 = 1) = !b := by fin_cases a <;> decide
    let S : Fin R → Set V := fun r => if r = z.1 then {z.2}ᶜ else Set.univ
    let SA : Set (Fin 2) := {a}ᶜ
    by_cases hzr : z.1 = r₀
    · rcases hP.del_class b z.2 (hz hzr) with ⟨d0, col0, hcol0⟩
      let g : ∀ r : Fin R, (P.induce (S r)).Coloring (Fin (if r = z.1 then T - 1 else T)) := fun r =>
        if hr : r = z.1 then
          { toFun := fun v => Fin.cast (by simp [hr]) (d0 ⟨v.1, by simpa [S, hr] using v.2⟩)
            map_rel' := fun {u v} huv heq =>
              d0.valid (v := ⟨u.1, by simpa [S, hr] using u.2⟩) (w := ⟨v.1, by simpa [S, hr] using v.2⟩)
                huv (fin_eq_of_cast_eq heq) }
        else
          { toFun := fun v => Fin.cast (by simp [hr]) (Classical.choice hP.crit.col v.1)
            map_rel' := fun {u v} huv heq =>
              (Classical.choice hP.crit.col).valid huv (fin_eq_of_cast_eq heq) }
      have hcol := joinStable_assemble hP.crit.two_le (fun a : Fin 2 => {p : Fin R × V | p.1 = r₀ → p.2 ∈ hP.part (decide (a.1 = 1))}) z.1 S g SA fun c hc => by
        have hca : c = a' := by fin_cases c <;> fin_cases a <;> simp [a', b, SA] at hc ⊢
        subst hca
        refine ⟨z.1, Fin.cast (by simp) col0, fun v hv hnbr heq => ?_⟩
        have hval : (d0 ⟨v, by simpa [S] using hv⟩).1 = col0.1 := by
          have := congrArg Fin.val heq; simp only [g, dif_pos rfl, Fin.val_cast] at this; exact this
        have hvb : v ∈ hP.part b := hcol0 ⟨v, by simpa [S] using hv⟩ (Fin.ext hval)
        have hvnb : v ∈ hP.part (!b) := by change (z.1 = r₀ → v ∈ hP.part (decide (a'.1 = 1))) at hnbr; simpa [ha'_b] using hnbr hzr
        exact hP.not_mem_other hvb hvnb
      refine colorable_induce_of_subset ?_ hcol
      rintro (q | c) h
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp only [Set.mem_ofPred_eq, S]
        by_cases hq : q.1 = z.1
        · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun hv => h.1 (congrArg Sum.inl (Prod.ext hq hv))
        · simp [hq]
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact fun heq => h.2 (congrArg Sum.inr heq)
    · rcases hP.exists_class_in b with ⟨c0, col0, hcol0⟩
      rcases hP.crit.del_vtx z.2 with ⟨dz⟩
      let g : ∀ r : Fin R, (P.induce (S r)).Coloring (Fin (if r = z.1 then T - 1 else T)) := fun r =>
        if hr : r = z.1 then
          { toFun := fun v => Fin.cast (by simp [hr]) (dz ⟨v.1, by simpa [S, hr] using v.2⟩)
            map_rel' := fun {u v} huv heq =>
              dz.valid (v := ⟨u.1, by simpa [S, hr] using u.2⟩) (w := ⟨v.1, by simpa [S, hr] using v.2⟩)
                huv (fin_eq_of_cast_eq heq) }
        else if hr0 : r = r₀ then
          { toFun := fun v => Fin.cast (by simp [hr]) (c0 v.1)
            map_rel' := fun {u v} huv heq => c0.valid huv (fin_eq_of_cast_eq heq) }
        else
          { toFun := fun v => Fin.cast (by simp [hr]) (Classical.choice hP.crit.col v.1)
            map_rel' := fun {u v} huv heq => (Classical.choice hP.crit.col).valid huv (fin_eq_of_cast_eq heq) }
      have hcol := joinStable_assemble hP.crit.two_le (fun a : Fin 2 => {p : Fin R × V | p.1 = r₀ → p.2 ∈ hP.part (decide (a.1 = 1))}) z.1 S g SA fun c hc => by
        have hca : c = a' := by fin_cases c <;> fin_cases a <;> simp [a', b, SA] at hc ⊢
        subst hca
        refine ⟨r₀, Fin.cast (by simp [Ne.symm hzr]) col0, fun v hv hnbr heq => ?_⟩
        have hval : (c0 v).1 = col0.1 := by
          have := congrArg Fin.val heq; simp only [g, dif_neg (Ne.symm hzr), Fin.val_cast] at this; exact this
        have hvb : v ∈ hP.part b := hcol0 v (Fin.ext hval)
        have hvnb : v ∈ hP.part (!b) := by change (r₀ = r₀ → v ∈ hP.part (decide (a'.1 = 1))) at hnbr; simpa [ha'_b] using hnbr rfl
        exact hP.not_mem_other hvb hvnb
      refine colorable_induce_of_subset ?_ hcol
      rintro (q | c) h
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp only [Set.mem_ofPred_eq, S]
        by_cases hq : q.1 = z.1
        · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun hv => h.1 (congrArg Sum.inl (Prod.ext hq hv))
        · simp [hq]
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact fun heq => h.2 (congrArg Sum.inr heq)

/-- Reserve pairwise disjoint coordinate-parallel lines in `Bool^w`. -/
lemma reserve_lines {w : ℕ} (dirs : List (Fin w)) (hbound : 2 * dirs.length < 2 ^ (w - 1)) :
    ∃ base : Fin dirs.length → (Fin w → Bool),
      (∀ t : Fin dirs.length, base t (dirs.get t) = false) ∧
      (∀ t₁ t₂ : Fin dirs.length, t₁ ≠ t₂ →
        ∀ x : Fin w → Bool,
          (∀ j, j ≠ dirs.get t₁ → x j = base t₁ j) →
          (∀ j, j ≠ dirs.get t₂ → x j = base t₂ j) → False) := by
  classical
  induction dirs with
  | nil => exact ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | cons d rest ih =>
    have hrest : 2 * rest.length < 2 ^ (w - 1) := by simp at hbound; omega
    rcases ih hrest with ⟨base, hzero, hdisj⟩
    let S : Finset (Fin w → Bool) := Finset.univ.filter (fun c => c d = false)
    let used : Finset (Fin w → Bool) :=
      (Finset.univ : Finset (Fin rest.length)).biUnion fun t =>
        {Function.update (base t) d false,
         Function.update (Function.update (base t) (rest.get t) true) d false}
    have hcard_S : S.card = 2 ^ (w - 1) := by
      let e : {c : Fin w → Bool // c d = false} ≃ ({j : Fin w // j ≠ d} → Bool) := {
        toFun := fun c j => c.1 j.1
        invFun := fun f => ⟨fun j => if h : j = d then false else f ⟨j, h⟩, by simp⟩
        left_inv := fun ⟨c, hc⟩ => by ext j; by_cases h : j = d <;> simp [h, hc]
        right_inv := fun f => by ext ⟨j, hj⟩; simp [hj]
      }
      calc S.card = Fintype.card {c : Fin w → Bool // c d = false} := by rw [Fintype.card_subtype]
        _ = Fintype.card ({j : Fin w // j ≠ d} → Bool) := Fintype.card_congr e
        _ = 2 ^ Fintype.card {j : Fin w // j ≠ d} := by simp
        _ = 2 ^ (w - 1) := by
            congr 1; rw [Fintype.card_subtype_compl, Fintype.card_fin]
            have : Fintype.card {x : Fin w // x = d} = 1 := by simp
            omega
    have hcard_used : used.card ≤ 2 * rest.length := by
      calc used.card ≤ ∑ _t : Fin rest.length, 2 :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_two)
        _ = 2 * rest.length := by simp [mul_comm]
    have hex_free : ∃ c ∈ S, c ∉ used := by
      by_contra hall; push Not at hall; exact absurd (Finset.card_le_card hall) (by omega)
    rcases hex_free with ⟨c0, hc0S, hc0U⟩
    have hc0d : c0 d = false := (Finset.mem_filter.mp hc0S).2
    have hhit : ∀ (t : Fin rest.length) (x : Fin w → Bool),
        (∀ j, j ≠ d → x j = c0 j) → (∀ j, j ≠ rest.get t → x j = base t j) → False := by
      intro t x hx1 hx2
      have hupd : Function.update x d false = c0 := by
        ext j; by_cases hj : j = d
        · subst hj; exact (Function.update_self _ _ _).trans hc0d.symm
        · simp [hj, hx1 j hj]
      apply hc0U; refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
      by_cases hxt : x (rest.get t) = false
      · refine Finset.mem_insert.mpr (Or.inl ?_); rw [← hupd]; ext j
        by_cases hj : j = d
        · subst hj; simp
        · simp only [Function.update_of_ne hj]
          by_cases hjt : j = rest.get t
          · subst hjt; rw [hxt, hzero t]
          · exact hx2 j hjt
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        have hxtt : x (rest.get t) = true := by cases h : x (rest.get t) <;> simp_all
        rw [← hupd]; ext j; by_cases hj : j = d
        · subst hj; simp
        · simp only [Function.update_of_ne hj]
          by_cases hjt : j = rest.get t
          · subst hjt; simp only [Function.update_self]; exact hxtt
          · rw [Function.update_of_ne hjt, hx2 j hjt]
    refine ⟨Fin.cases c0 base, fun t => Fin.cases hc0d (fun t' => hzero t') t, ?_⟩
    intro t₁ t₂ hne x h1 h2
    induction t₁ using Fin.cases with
    | zero =>
      induction t₂ using Fin.cases with
      | zero => exact hne rfl
      | succ t₂' => exact hhit t₂' x h1 h2
    | succ t₁' =>
      induction t₂ using Fin.cases with
      | zero => exact hhit t₁' x h2 h1
      | succ t₂' => exact hdisj t₁' t₂' (fun h => hne (congrArg Fin.succ h)) x h1 h2

section SimExtModular

variable {JV : Type} [Fintype JV] {J : SimpleGraph JV} {T w K : ℕ}
variable (dirs : Fin K → Fin w) (base : Fin K → Fin w → Bool)
variable (nbr2 : Bool → Set JV) (tgts : Fin K → Finset JV × ExtOf J T)

def inLineD (t : Fin K) (x : Fin w → Bool) : Prop := ∀ j : Fin w, j ≠ dirs t → x j = base t j
abbrev FreePtD := {c : Fin w → Bool // ∀ t : Fin K, ¬ inLineD dirs base t c}
abbrev CellIdD := FreePtD dirs base ⊕ Fin K
abbrev AddedVD := FreePtD dirs base ⊕ (Σ t : Fin K, Fin (tgts t).2.m)

def cellOfD : AddedVD dirs base tgts → CellIdD dirs base
  | Sum.inl c => Sum.inl c
  | Sum.inr ⟨t, _⟩ => Sum.inr t

def fixedValD : CellIdD dirs base → Fin w → Option Bool
  | Sum.inl c, j => some (c.1 j)
  | Sum.inr t, j => if j = dirs t then none else some (base t j)

lemma fixedValD_inr_eq_some {t : Fin K} {j : Fin w} {b : Bool}
    (h : fixedValD dirs base (Sum.inr t) j = some b) : j ≠ dirs t ∧ base t j = b := by
  unfold fixedValD at h
  by_cases hj : j = dirs t
  · simp [hj] at h
  · simp [hj] at h; exact ⟨hj, h⟩

def cellNbrD : AddedVD dirs base tgts → Set (Fin w × JV)
  | Sum.inl c => {p | p.2 ∈ nbr2 (c.1 p.1)}
  | Sum.inr ⟨t, u⟩ => {p | if p.1 = dirs t then p.2 ∈ (tgts t).2.nbr u else p.2 ∈ nbr2 (base t p.1)}

lemma mem_cellNbrD_of_fixedVal {a : AddedVD dirs base tgts} {j : Fin w} {b : Bool} {v : JV}
    (hf : fixedValD dirs base (cellOfD dirs base tgts a) j = some b)
    (hn : (j, v) ∈ cellNbrD dirs base nbr2 tgts a) : v ∈ nbr2 b := by
  cases a with
  | inl c => simpa [cellNbrD, Option.some.inj hf] using hn
  | inr tu =>
    rcases tu with ⟨t, u⟩; simp only [cellOfD, fixedValD] at hf
    by_cases hj : j = dirs t
    · simp [hj] at hf
    · simp only [hj, ite_false] at hf; simpa [cellNbrD, hj, Option.some.inj hf] using hn

lemma cellId_disagree
    (hdisj : ∀ t₁ t₂ : Fin K, t₁ ≠ t₂ → ∀ x : Fin w → Bool,
      inLineD dirs base t₁ x → inLineD dirs base t₂ x → False)
    (c₁ c₂ : CellIdD dirs base) (hne : c₁ ≠ c₂) :
    ∃ j : Fin w, ∃ b : Bool,
      fixedValD dirs base c₁ j = some b ∧ fixedValD dirs base c₂ j = some (!b) := by
  by_contra hall; push Not at hall
  let x : Fin w → Bool := fun j =>
    match fixedValD dirs base c₁ j, fixedValD dirs base c₂ j with
    | some b, _ => b | none, some b => b | none, none => false
  have hx1 : ∀ j b, fixedValD dirs base c₁ j = some b → x j = b := fun j b hb => by simp only [x, hb]
  have hx2 : ∀ j b, fixedValD dirs base c₂ j = some b → x j = b := fun j b hb => by
    simp only [x]; cases h1 : fixedValD dirs base c₁ j with
    | none => rw [hb]
    | some b₁ =>
      by_contra hne'; have : b = !b₁ := by cases b <;> cases b₁ <;> simp_all
      exact hall j b₁ h1 (this ▸ hb)
  cases c₁ with
  | inl p₁ =>
    cases c₂ with
    | inl p₂ => exact hne (congrArg Sum.inl (Subtype.ext (funext fun j => (hx1 j (p₁.1 j) rfl).symm.trans (hx2 j (p₂.1 j) rfl))))
    | inr t₂ => exact p₁.2 t₂ fun j hj => (hx1 j (p₁.1 j) rfl).symm.trans (hx2 j (base t₂ j) (by simp [fixedValD, hj]))
  | inr t₁ =>
    cases c₂ with
    | inl p₂ => exact p₂.2 t₁ fun j hj => (hx2 j (p₂.1 j) rfl).symm.trans (hx1 j (base t₁ j) (by simp [fixedValD, hj]))
    | inr t₂ =>
      exact hdisj t₁ t₂ (fun h => hne (congrArg Sum.inr h)) x
        (fun j hj => hx1 j (base t₁ j) (by simp [fixedValD, hj]))
        (fun j hj => hx2 j (base t₂ j) (by simp [fixedValD, hj]))

lemma simExt_assemble (hT2 : 2 ≤ T) (j₀ : Fin w) (S : Fin w → Set JV) (SA : Set (AddedVD dirs base tgts))
    (g : ∀ j : Fin w, (J.induce (S j)).Coloring (Fin (if j = j₀ then T - 1 else T)))
    (gA : SA → Fin (w * T - 1))
    (hcompat : ∀ (a : SA) (j : Fin w) (v : JV) (hv : v ∈ S j),
      (j, v) ∈ cellNbrD dirs base nbr2 tgts a.1 →
      (gA a).1 ≠ finOff (fun i => if i = j₀ then T - 1 else T) j + (g j ⟨v, hv⟩).1) :
    ((addStable (joinPow w J) (cellNbrD dirs base nbr2 tgts)).induce
      {p : (Fin w × JV) ⊕ AddedVD dirs base tgts | match p with | Sum.inl q => q.2 ∈ S q.1 | Sum.inr a => a ∈ SA}).Colorable (w * T - 1) := by
  let k : Fin w → ℕ := fun i => if i = j₀ then T - 1 else T
  let f : {p : (Fin w × JV) ⊕ AddedVD dirs base tgts | match p with | Sum.inl q => q.2 ∈ S q.1 | Sum.inr a => a ∈ SA} → Fin (w * T - 1) :=
    fun p => match hp : p.1 with
      | Sum.inl q => ⟨finOff k q.1 + (g q.1 ⟨q.2, by simpa [hp] using p.2⟩).1,
          finOff_lt_one_sub hT2 j₀ q.1 (g q.1 ⟨q.2, by simpa [hp] using p.2⟩).2⟩
      | Sum.inr a => gA ⟨a, by simpa [hp] using p.2⟩
  refine ⟨⟨f, ?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  cases x with
  | inl q1 =>
    cases y with
    | inl q2 =>
      rcases hxy with hne | hadj
      · exact fun heq => finOff_val_ne k hne (g q1.1 ⟨q1.2, hx⟩).2 (g q2.1 ⟨q2.2, hy⟩).2 (congrArg Fin.val heq)
      · by_cases hq : q1.1 = q2.1
        · rcases q1 with ⟨i1, u1⟩; rcases q2 with ⟨i2, u2⟩; dsimp at hq hx hy hadj; subst hq
          intro heq
          exact (g i1).valid (v := ⟨u1, hx⟩) (w := ⟨u2, hy⟩) hadj (Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
        · exact fun heq => finOff_val_ne k hq (g q1.1 ⟨q1.2, hx⟩).2 (g q2.1 ⟨q2.2, hy⟩).2 (congrArg Fin.val heq)
    | inr a2 => intro heq; exact hcompat ⟨a2, hy⟩ q1.1 q1.2 hx hxy (congrArg Fin.val heq).symm
  | inr a1 =>
    cases y with
    | inl q2 => intro heq; exact hcompat ⟨a1, hx⟩ q2.1 q2.2 hy hxy (congrArg Fin.val heq)
    | inr a2 => exact hxy.elim

/-- Modular case: delete a target edge in line cell `t` (direction `j₀ = dirs t`). -/
lemma simExt_del_target (hT2 : 2 ≤ T)
    (hdisj_cell : ∀ c₁ c₂ : CellIdD dirs base, c₁ ≠ c₂ →
      ∃ j : Fin w, ∃ b : Bool, fixedValD dirs base c₁ j = some b ∧ fixedValD dirs base c₂ j = some (!b))
    (cjFix : Bool → J.Coloring (Fin T)) (colFix : Bool → Fin T)
    (hcolFix : ∀ b v, v ∈ nbr2 (!b) → cjFix b v ≠ colFix b)
    (t : Fin K) (u₀ v₀ : JV)
    (hdt : ((addStable J (tgts t).2.nbr).induce (Sum.inl '' ({u₀, v₀} : Set JV))ᶜ).Colorable (T - 1)) :
    ((addStable (joinPow w J) (cellNbrD dirs base nbr2 tgts)).induce
      ({Sum.inl (dirs t, u₀), Sum.inl (dirs t, v₀)}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T - 1) := by
  classical
  rcases hdt with ⟨dt⟩
  let j₀ := dirs t
  let cid : CellIdD dirs base := Sum.inr t
  let k : Fin w → ℕ := fun i => if i = j₀ then T - 1 else T
  let S : Fin w → Set JV := fun j => if j = j₀ then {u₀, v₀}ᶜ else Set.univ
  let SA : Set (AddedVD dirs base tgts) := Set.univ
  have hmem_inl : ∀ v : JV, v ∉ ({u₀, v₀} : Set JV) → (Sum.inl v : JV ⊕ Fin (tgts t).2.m) ∈ (Sum.inl '' ({u₀, v₀} : Set JV))ᶜ :=
    fun v hv hmem => by rcases hmem with ⟨z, hz, h⟩; exact hv (Sum.inl.inj h ▸ hz)
  have hmem_inr : ∀ u : Fin (tgts t).2.m, Sum.inr u ∈ (Sum.inl '' ({u₀, v₀} : Set JV))ᶜ :=
    fun _ ⟨_, _, h⟩ => by cases h
  let g : ∀ j : Fin w, (J.induce (S j)).Coloring (Fin (k j)) := fun j =>
    if hj : j = j₀ then
      { toFun := fun v => Fin.cast (by simp [k, hj]) (dt ⟨Sum.inl v.1, hmem_inl v.1 (by simpa [S, hj] using v.2)⟩)
        map_rel' := fun {a b} hab heq =>
          dt.valid (v := ⟨Sum.inl a.1, hmem_inl a.1 (by simpa [S, hj] using a.2)⟩)
            (w := ⟨Sum.inl b.1, hmem_inl b.1 (by simpa [S, hj] using b.2)⟩) hab (fin_eq_of_cast_eq heq) }
    else
      { toFun := fun v => Fin.cast (by simp [k, hj]) (cjFix (base t j) v.1)
        map_rel' := fun {a b} hab heq => (cjFix (base t j)).valid hab (fin_eq_of_cast_eq heq) }
  let gA : SA → Fin (w * T - 1) := fun a =>
    if hsame : cellOfD dirs base tgts a.1 = cid then
      match ha : a.1 with
      | Sum.inl _ => absurd hsame (by simp [cellOfD, cid, ha])
      | Sum.inr ⟨t', u'⟩ =>
        have ht' : t' = t := by simpa [cellOfD, cid, ha] using hsame
        ⟨finOff k j₀ + (dt ⟨Sum.inr (ht' ▸ u'), hmem_inr _⟩).1,
          finOff_lt_one_sub hT2 j₀ j₀ (by simpa [k] using (dt ⟨Sum.inr (ht' ▸ u'), hmem_inr _⟩).2)⟩
    else
      let hd := hdisj_cell cid (cellOfD dirs base tgts a.1) (Ne.symm hsame)
      let jd := Classical.choose hd
      let bd := Classical.choose (Classical.choose_spec hd)
      have hjd_ne : jd ≠ j₀ := (fixedValD_inr_eq_some dirs base (Classical.choose_spec (Classical.choose_spec hd)).1).1
      ⟨finOff k jd + (colFix bd).1,
        finOff_lt_one_sub hT2 j₀ jd (by simp only [k, if_neg hjd_ne]; exact (colFix bd).2)⟩
  have hcol := simExt_assemble dirs base nbr2 tgts hT2 j₀ S SA g gA fun a j v hv hnbr => by
    by_cases hsame : cellOfD dirs base tgts a.1 = cid
    · have hcases : ∃ t' u', a.1 = Sum.inr ⟨t', u'⟩ := by
        cases ha : a.1 with
        | inl _ => simp [cellOfD, cid, ha] at hsame
        | inr tu' => exact ⟨tu'.1, tu'.2, rfl⟩
      rcases hcases with ⟨t', u', ha⟩
      have ht' : t' = t := by simpa [cellOfD, cid, ha] using hsame
      have hgA_eq : (gA a).1 = finOff k j₀ + (dt ⟨Sum.inr (ht' ▸ u'), hmem_inr _⟩).1 := by
        simp only [gA, dif_pos hsame]
        split
        · rename_i _ ha2; rw [ha] at ha2; cases ha2
        · rename_i t'' u'' ha2; rw [ha] at ha2; cases ha2; rfl
      rw [hgA_eq]
      by_cases hj : j = j₀
      · subst hj
        have hv_in : v ∈ (tgts t).2.nbr (ht' ▸ u') := by
          have h' : (j₀, v) ∈ cellNbrD dirs base nbr2 tgts (Sum.inr ⟨t', u'⟩) := by simpa [ha] using hnbr
          subst ht'; simpa [cellNbrD, j₀] using h'
        intro heq
        have heq' : (dt ⟨Sum.inr (ht' ▸ u'), hmem_inr _⟩).1 =
            (dt ⟨Sum.inl v, hmem_inl v (by simpa [S] using hv)⟩).1 := by
          have := Nat.add_left_cancel heq; simp only [g, dif_pos rfl] at this; exact this
        exact dt.valid (v := ⟨Sum.inr (ht' ▸ u'), hmem_inr _⟩)
          (w := ⟨Sum.inl v, hmem_inl v (by simpa [S] using hv)⟩) hv_in (Fin.ext heq')
      · exact finOff_val_ne k (Ne.symm hj)
          (by simp only [k, ite_true]; exact (dt ⟨Sum.inr (ht' ▸ u'), hmem_inr _⟩).2) (g j ⟨v, hv⟩).2
    · simp only [gA, dif_neg hsame]
      set hd := hdisj_cell cid (cellOfD dirs base tgts a.1) (Ne.symm hsame)
      set jd := Classical.choose hd
      set bd := Classical.choose (Classical.choose_spec hd)
      set hb := Classical.choose_spec (Classical.choose_spec hd)
      have hjd_ne : jd ≠ j₀ := (fixedValD_inr_eq_some dirs base hb.1).1
      have hbd_eq : bd = base t jd := (fixedValD_inr_eq_some dirs base hb.1).2.symm
      by_cases hj : j = jd
      · subst hj
        have hv_in : v ∈ nbr2 (!base t jd) := mem_cellNbrD_of_fixedVal dirs base nbr2 tgts (hbd_eq ▸ hb.2) hnbr
        intro heq
        have heq' : colFix bd = cjFix (base t jd) v := Fin.ext (by
          have := Nat.add_left_cancel heq; simp only [g, dif_neg hjd_ne] at this; exact this)
        exact hcolFix bd v (by rw [hbd_eq]; exact hv_in) (by rw [← hbd_eq] at heq'; exact heq'.symm)
      · exact finOff_val_ne k (Ne.symm hj) (by simp only [k, if_neg hjd_ne]; exact (colFix bd).2) (g j ⟨v, hv⟩).2
  refine colorable_induce_of_subset ?_ hcol
  rintro (q | a) h
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp only [Set.mem_ofPred_eq, S]
    by_cases hqq : q.1 = j₀
    · simp only [hqq, ite_true, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun hv => h.1 (congrArg Sum.inl (Prod.ext hqq hv)),
             fun hv => h.2 (congrArg Sum.inl (Prod.ext hqq hv))⟩
    · simp [hqq]
  · simp [SA]

/-- Modular case: delete edge from `Sum.inr ⟨t, u⟩` to `(dirs t, z₀)` (varying coordinate). -/
lemma simExt_del_var (hT2 : 2 ≤ T)
    (hdisj_cell : ∀ c₁ c₂ : CellIdD dirs base, c₁ ≠ c₂ →
      ∃ j : Fin w, ∃ b : Bool, fixedValD dirs base c₁ j = some b ∧ fixedValD dirs base c₂ j = some (!b))
    (cjFix : Bool → J.Coloring (Fin T)) (colFix : Bool → Fin T)
    (hcolFix : ∀ b v, v ∈ nbr2 (!b) → cjFix b v ≠ colFix b)
    (t : Fin K) (u : Fin (tgts t).2.m) (z₀ : JV) (hz : z₀ ∈ (tgts t).2.nbr u) :
    ((addStable (joinPow w J) (cellNbrD dirs base nbr2 tgts)).induce
      ({Sum.inl (dirs t, z₀), Sum.inr (Sum.inr ⟨t, u⟩)}ᶜ :
        Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T - 1) := by
  classical
  let j₀ := dirs t
  let cid : CellIdD dirs base := Sum.inr t
  let k : Fin w → ℕ := fun i => if i = j₀ then T - 1 else T
  rcases (tgts t).2.del_edge u z₀ hz with ⟨dt⟩
  let S : Fin w → Set JV := fun j => if j = j₀ then {z₀}ᶜ else Set.univ
  let SA : Set (AddedVD dirs base tgts) := {Sum.inr ⟨t, u⟩}ᶜ
  let g : ∀ j : Fin w, (J.induce (S j)).Coloring (Fin (k j)) := fun j =>
    if hj : j = j₀ then
      { toFun := fun v => Fin.cast (by simp [k, hj]) (dt ⟨Sum.inl v.1, by simp [show v.1 ≠ z₀ from by simpa [S, hj] using v.2]⟩)
        map_rel' := fun {p q} hpq heq =>
          dt.valid (v := ⟨Sum.inl p.1, by simp [show p.1 ≠ z₀ from by simpa [S, hj] using p.2]⟩)
            (w := ⟨Sum.inl q.1, by simp [show q.1 ≠ z₀ from by simpa [S, hj] using q.2]⟩) hpq (fin_eq_of_cast_eq heq) }
    else
      { toFun := fun v => Fin.cast (by simp [k, hj]) (cjFix (base t j) v.1)
        map_rel' := fun {p q} hpq heq => (cjFix (base t j)).valid hpq (fin_eq_of_cast_eq heq) }
  let gA : SA → Fin (w * T - 1) := fun a =>
    if hsame : cellOfD dirs base tgts a.1 = cid then
      match ha : a.1 with
      | Sum.inl _ => absurd hsame (by simp [cellOfD, cid, ha])
      | Sum.inr ⟨t', u'⟩ =>
        have ht' : t' = t := by simpa [cellOfD, cid, ha] using hsame
        have hu' : ht' ▸ u' ≠ u := fun heq => a.2 (by rw [ha]; subst ht'; subst heq; rfl)
        ⟨finOff k j₀ + (dt ⟨Sum.inr (ht' ▸ u'), by simp [hu']⟩).1,
          finOff_lt_one_sub hT2 j₀ j₀ (by simp only [k, ite_true]; exact (dt ⟨Sum.inr (ht' ▸ u'), by simp [hu']⟩).2)⟩
    else
      let hd := hdisj_cell cid (cellOfD dirs base tgts a.1) (Ne.symm hsame)
      let jd := Classical.choose hd
      let bd := Classical.choose (Classical.choose_spec hd)
      have hjd_ne : jd ≠ j₀ := (fixedValD_inr_eq_some dirs base (Classical.choose_spec (Classical.choose_spec hd)).1).1
      ⟨finOff k jd + (colFix bd).1,
        finOff_lt_one_sub hT2 j₀ jd (by simp only [k, if_neg hjd_ne]; exact (colFix bd).2)⟩
  have hcol := simExt_assemble dirs base nbr2 tgts hT2 j₀ S SA g gA fun a j v hv hnbr => by
    by_cases hsame : cellOfD dirs base tgts a.1 = cid
    · have hcases : ∃ t' u', a.1 = Sum.inr ⟨t', u'⟩ := by
        cases ha : a.1 with
        | inl _ => simp [cellOfD, cid, ha] at hsame
        | inr tu' => exact ⟨tu'.1, tu'.2, rfl⟩
      rcases hcases with ⟨t', u', ha⟩
      have ht' : t' = t := by simpa [cellOfD, cid, ha] using hsame
      have hu' : ht' ▸ u' ≠ u := fun heq => a.2 (by rw [ha]; subst ht'; subst heq; rfl)
      have hgA_eq : (gA a).1 = finOff k j₀ + (dt ⟨Sum.inr (ht' ▸ u'), by simp [hu']⟩).1 := by
        simp only [gA, dif_pos hsame]
        split
        · rename_i _ ha2; rw [ha] at ha2; cases ha2
        · rename_i t'' u'' ha2
          rw [ha] at ha2
          cases ha2
          rfl
      rw [hgA_eq]
      by_cases hj : j = j₀
      · subst hj
        have hv_in : v ∈ (tgts t).2.nbr (ht' ▸ u') := by
          have h' : (j₀, v) ∈ cellNbrD dirs base nbr2 tgts (Sum.inr ⟨t', u'⟩) := by simpa [ha] using hnbr
          subst ht'; simpa [cellNbrD, j₀] using h'
        intro heq
        have heq' : (dt ⟨Sum.inr (ht' ▸ u'), by simp [hu']⟩).1 =
            (dt ⟨Sum.inl v, by simp [show v ≠ z₀ from by simpa [S] using hv]⟩).1 := by
          have := Nat.add_left_cancel heq; simp only [g, dif_pos rfl, Fin.val_cast] at this; exact this
        exact dt.valid (v := ⟨Sum.inr (ht' ▸ u'), by simp [hu']⟩)
          (w := ⟨Sum.inl v, by simp [show v ≠ z₀ from by simpa [S] using hv]⟩) hv_in (Fin.ext heq')
      · exact finOff_val_ne k (Ne.symm hj)
          (by simp only [k, ite_true]; exact (dt ⟨Sum.inr (ht' ▸ u'), by simp [hu']⟩).2) (g j ⟨v, hv⟩).2
    · simp only [gA, dif_neg hsame]
      set hd := hdisj_cell cid (cellOfD dirs base tgts a.1) (Ne.symm hsame)
      set jd := Classical.choose hd
      set bd := Classical.choose (Classical.choose_spec hd)
      set hb := Classical.choose_spec (Classical.choose_spec hd)
      have hjd_ne : jd ≠ j₀ := (fixedValD_inr_eq_some dirs base hb.1).1
      have hbd_eq : bd = base t jd := (fixedValD_inr_eq_some dirs base hb.1).2.symm
      by_cases hj : j = jd
      · subst hj
        have hv_in : v ∈ nbr2 (!base t jd) := mem_cellNbrD_of_fixedVal dirs base nbr2 tgts (hbd_eq ▸ hb.2) hnbr
        intro heq
        have heq' : colFix bd = cjFix (base t jd) v := Fin.ext (by
          have := Nat.add_left_cancel heq; simp only [g, dif_neg hjd_ne] at this; exact this)
        exact hcolFix bd v (by rw [hbd_eq]; exact hv_in) (by rw [← hbd_eq] at heq'; exact heq'.symm)
      · exact finOff_val_ne k (Ne.symm hj) (by simp only [k, if_neg hjd_ne]; exact (colFix bd).2) (g j ⟨v, hv⟩).2
  refine colorable_induce_of_subset ?_ hcol
  rintro (q | a) h
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp only [Set.mem_ofPred_eq, S]
    by_cases hq : q.1 = j₀
    · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun hv => h.1 (congrArg Sum.inl (Prod.ext hq hv))
    · simp [hq]
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact fun heq => h.2 (congrArg Sum.inr heq)

/-- Modular case: delete edge from `a₀` to `(j₀, z₀)` where `j₀` is fixed in `cellOf a₀`. -/
lemma simExt_del_fix (hJ : IsVtxCrit J T)
    (e2 : ExtOf J T) (finOf : Bool → Fin e2.m) (hfin_ne : ∀ b, finOf (!b) ≠ finOf b)
    (hnbr2 : ∀ b, nbr2 b = e2.nbr (finOf b))
    (hdisj_cell : ∀ c₁ c₂ : CellIdD dirs base, c₁ ≠ c₂ →
      ∃ j : Fin w, ∃ b : Bool, fixedValD dirs base c₁ j = some b ∧ fixedValD dirs base c₂ j = some (!b))
    (cjFix : Bool → J.Coloring (Fin T)) (colFix : Bool → Fin T)
    (hcolFix : ∀ b v, v ∈ nbr2 (!b) → cjFix b v ≠ colFix b)
    (a₀ : AddedVD dirs base tgts) (j₀ : Fin w) (z₀ : JV) (b₀ : Bool)
    (hb₀ : fixedValD dirs base (cellOfD dirs base tgts a₀) j₀ = some b₀)
    (hz₀ : (j₀, z₀) ∈ cellNbrD dirs base nbr2 tgts a₀) :
    ((addStable (joinPow w J) (cellNbrD dirs base nbr2 tgts)).induce
      ({Sum.inl (j₀, z₀), Sum.inr a₀}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T - 1) := by
  classical
  let cid := cellOfD dirs base tgts a₀
  let k : Fin w → ℕ := fun i => if i = j₀ then T - 1 else T
  have hz_in : z₀ ∈ e2.nbr (finOf b₀) := by rw [← hnbr2]; exact mem_cellNbrD_of_fixedVal dirs base nbr2 tgts hb₀ hz₀
  rcases e2.del_edge (finOf b₀) z₀ hz_in with ⟨dj₀⟩
  let col_j₀ : Fin (T - 1) := dj₀ ⟨Sum.inr (finOf (!b₀)), by simp [hfin_ne b₀]⟩
  have hfree_j₀ : ∀ v ∈ nbr2 (!b₀), ∀ hvz : v ≠ z₀,
      (dj₀ ⟨Sum.inl v, by simp [hvz]⟩).1 ≠ col_j₀.1 := fun v hv hvz heq =>
    dj₀.valid (v := ⟨Sum.inl v, by simp [hvz]⟩) (w := ⟨Sum.inr (finOf (!b₀)), by simp [hfin_ne b₀]⟩)
      (by show v ∈ e2.nbr (finOf (!b₀)); rw [← hnbr2 (!b₀)]; exact hv) (Fin.ext heq)
  let cjVar : ∀ t : Fin K, Fin (tgts t).2.m → J.Coloring (Fin T) :=
    fun t u => Classical.choose ((tgts t).2.blocks_only hJ u)
  let hcjVar : ∀ t u u', u' ≠ u → ∃ col : Fin T, ∀ v ∈ (tgts t).2.nbr u', cjVar t u v ≠ col :=
    fun t u => Classical.choose_spec ((tgts t).2.blocks_only hJ u)
  let S : Fin w → Set JV := fun j => if j = j₀ then {z₀}ᶜ else Set.univ
  let SA : Set (AddedVD dirs base tgts) := {a₀}ᶜ
  let g : ∀ j : Fin w, (J.induce (S j)).Coloring (Fin (k j)) := fun j =>
    if hj : j = j₀ then
      { toFun := fun v => Fin.cast (by simp [k, hj]) (dj₀ ⟨Sum.inl v.1, by simp [show v.1 ≠ z₀ from by simpa [S, hj] using v.2]⟩)
        map_rel' := fun {p q} hpq heq =>
          dj₀.valid (v := ⟨Sum.inl p.1, by simp [show p.1 ≠ z₀ from by simpa [S, hj] using p.2]⟩)
            (w := ⟨Sum.inl q.1, by simp [show q.1 ≠ z₀ from by simpa [S, hj] using q.2]⟩) hpq (fin_eq_of_cast_eq heq) }
    else
      match fixedValD dirs base cid j with
      | some b =>
        { toFun := fun v => Fin.cast (by simp [k, hj]) (cjFix b v.1)
          map_rel' := fun {p q} hpq heq => (cjFix b).valid hpq (fin_eq_of_cast_eq heq) }
      | none =>
        match a₀ with
        | Sum.inl _ =>
          { toFun := fun v => Fin.cast (by simp [k, hj]) (cjFix false v.1)
            map_rel' := fun {p q} hpq heq => (cjFix false).valid hpq (fin_eq_of_cast_eq heq) }
        | Sum.inr ⟨t, u⟩ =>
          { toFun := fun v => Fin.cast (by simp [k, hj]) (cjVar t u v.1)
            map_rel' := fun {p q} hpq heq => (cjVar t u).valid hpq (fin_eq_of_cast_eq heq) }
  let gA : SA → Fin (w * T - 1) := fun a =>
    if hsame : cellOfD dirs base tgts a.1 = cid then
      match ha₀ : a₀, ha : a.1 with
      | Sum.inl c₀, Sum.inl c => False.elim (a.2 (by
          have hc : c = c₀ := by simp only [cid, cellOfD, ha₀, ha] at hsame; exact Sum.inl.inj hsame
          rw [ha, ha₀, hc]; rfl))
      | Sum.inl _, Sum.inr _ => absurd hsame (by simp [cid, cellOfD, ha₀, ha])
      | Sum.inr _, Sum.inl _ => absurd hsame (by simp [cid, cellOfD, ha₀, ha])
      | Sum.inr ⟨t, u⟩, Sum.inr ⟨t', u'⟩ =>
        have ht' : t' = t := by simpa [cid, cellOfD, ha₀, ha] using hsame
        have hu' : ht' ▸ u' ≠ u := fun heq => a.2 (by rw [ha, ha₀]; subst ht'; subst heq; rfl)
        have hi₀_ne : dirs t ≠ j₀ := fun heq => by simp [cid, cellOfD, ha₀, fixedValD, heq] at hb₀
        let colv := Classical.choose (hcjVar t u (ht' ▸ u') hu')
        ⟨finOff k (dirs t) + colv.1, finOff_lt_one_sub hJ.two_le j₀ (dirs t) (by simp only [k, if_neg hi₀_ne]; exact colv.2)⟩
    else
      let hd := hdisj_cell cid (cellOfD dirs base tgts a.1) (Ne.symm hsame)
      let jd := Classical.choose hd
      let bd := Classical.choose (Classical.choose_spec hd)
      if hjd : jd = j₀ then
        ⟨finOff k j₀ + col_j₀.1, finOff_lt_one_sub hJ.two_le j₀ j₀ (by simp only [k, ite_true]; exact col_j₀.2)⟩
      else
        ⟨finOff k jd + (colFix bd).1, finOff_lt_one_sub hJ.two_le j₀ jd (by simp only [k, if_neg hjd]; exact (colFix bd).2)⟩
  have hcol := simExt_assemble dirs base nbr2 tgts hJ.two_le j₀ S SA g gA fun a j v hv hnbr => by
    by_cases hsame : cellOfD dirs base tgts a.1 = cid
    · cases ha₀ : a₀ with
      | inl c₀ =>
        exfalso; cases ha : a.1 with
        | inl c => exact a.2 (by
            have hc : c = c₀ := by simp only [cid, cellOfD, ha₀, ha] at hsame; exact Sum.inl.inj hsame
            rw [ha, ha₀, hc]; rfl)
        | inr _ => simp [cid, cellOfD, ha₀, ha] at hsame
      | inr tu₀ =>
        rcases tu₀ with ⟨t, u⟩
        have hcases : ∃ t' u', a.1 = Sum.inr ⟨t', u'⟩ := by
          cases ha : a.1 with
          | inl _ => simp [cid, cellOfD, ha₀, ha] at hsame
          | inr tu' => exact ⟨tu'.1, tu'.2, rfl⟩
        rcases hcases with ⟨t', u', ha⟩
        have ht' : t' = t := by simpa [cid, cellOfD, ha₀, ha] using hsame
        subst ht'
        have hu' : u' ≠ u := fun heq => a.2 (by rw [ha, ha₀, heq]; rfl)
        have hi₀_ne : dirs t' ≠ j₀ := fun heq => by
          have hb1 := hb₀; simp only [cellOfD, ha₀, fixedValD, heq, ↓reduceIte, reduceCtorEq] at hb1
        have hgA_eq : (gA a).1 = finOff k (dirs t') + (Classical.choose (hcjVar t' u u' hu')).1 := by
          simp only [gA, dif_pos hsame]
          split <;> simp_all only [Sum.inr.injEq, Sigma.mk.injEq, reduceCtorEq, heq_eq_eq, and_true, true_and]
          rcases ha with ⟨ht1, hu1⟩; subst ht1; simp only [heq_eq_eq] at hu1; subst hu1
          rcases ha₀ with ⟨ht0, hu0⟩; subst ht0; simp only [heq_eq_eq] at hu0; subst hu0; rfl
        rw [hgA_eq]
        by_cases hj : j = dirs t'
        · subst hj
          have hfx : fixedValD dirs base cid (dirs t') = none := by simp [cid, cellOfD, ha₀, fixedValD]
          have hv_in : v ∈ (tgts t').2.nbr u' := by
            have h' : (dirs t', v) ∈ cellNbrD dirs base nbr2 tgts (Sum.inr ⟨t', u'⟩) := by simpa [ha] using hnbr
            simpa [cellNbrD] using h'
          intro heq
          have hg_eq : (g (dirs t') ⟨v, hv⟩).1 = (cjVar t' u v).1 := by
            simp only [g, dif_neg hi₀_ne, hfx]
            split <;> simp_all only [Sum.inr.injEq, Sigma.mk.injEq, reduceCtorEq, heq_eq_eq, and_true, true_and]
            rcases ha₀ with ⟨ht0, hu0⟩; subst ht0; simp only [heq_eq_eq] at hu0; subst hu0; rfl
          have heq' : Classical.choose (hcjVar t' u u' hu') = cjVar t' u v :=
            Fin.ext (by rw [← hg_eq]; exact Nat.add_left_cancel heq)
          exact Classical.choose_spec (hcjVar t' u u' hu') v hv_in heq'.symm
        · exact finOff_val_ne k (Ne.symm hj)
            (by simp only [k, if_neg hi₀_ne]; exact (Classical.choose (hcjVar t' u u' hu')).2) (g j ⟨v, hv⟩).2
    · set hd := hdisj_cell cid (cellOfD dirs base tgts a.1) (Ne.symm hsame)
      set jd := Classical.choose hd
      set bd := Classical.choose (Classical.choose_spec hd)
      set hb := Classical.choose_spec (Classical.choose_spec hd)
      by_cases hjd : jd = j₀
      · have hgA_pos : (gA a).1 = finOff k j₀ + col_j₀.1 := by
          simp only [gA, dif_neg hsame]; rw [dif_pos hjd]
        rw [hgA_pos]
        by_cases hj : j = j₀
        · subst hj
          have h1 : fixedValD dirs base cid jd = some bd := hb.1; rw [hjd] at h1
          have hbd : bd = b₀ := Option.some.inj (h1.symm.trans hb₀)
          have h2 : fixedValD dirs base (cellOfD dirs base tgts a.1) jd = some (!bd) := hb.2; rw [hjd, hbd] at h2
          have hv_in : v ∈ nbr2 (!b₀) := mem_cellNbrD_of_fixedVal dirs base nbr2 tgts h2 hnbr
          intro heq
          have heq' : col_j₀.1 = (dj₀ ⟨Sum.inl v, by simp [show v ≠ z₀ from by simpa [S] using hv]⟩).1 := by
            have := Nat.add_left_cancel heq; simp only [g, dif_pos rfl, Fin.val_cast] at this; exact this
          exact hfree_j₀ v hv_in (by simpa [S] using hv) heq'.symm
        · exact finOff_val_ne k (Ne.symm hj) (by simpa [k] using col_j₀.2) (g j ⟨v, hv⟩).2
      · have hgA_neg : (gA a).1 = finOff k jd + (colFix bd).1 := by
          simp only [gA, dif_neg hsame]; rw [dif_neg hjd]
        rw [hgA_neg]
        by_cases hj : j = jd
        · subst hj
          have hv_in : v ∈ nbr2 (!bd) := mem_cellNbrD_of_fixedVal dirs base nbr2 tgts hb.2 hnbr
          intro heq
          have heq' : colFix bd = cjFix bd v := Fin.ext (by
            have := Nat.add_left_cancel heq; simp only [g, dif_neg hjd] at this; rw [hb.1] at this; exact this)
          exact hcolFix bd v hv_in heq'.symm
        · exact finOff_val_ne k (Ne.symm hj) (by simpa [k, hjd] using (colFix bd).2) (g j ⟨v, hv⟩).2
  refine colorable_induce_of_subset ?_ hcol
  rintro (q | a) h
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp only [Set.mem_ofPred_eq, S]
    by_cases hq : q.1 = j₀
    · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun hv => h.1 (congrArg Sum.inl (Prod.ext hq hv))
    · simp [hq]
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact fun heq => h.2 (congrArg Sum.inr heq)

end SimExtModular

/-- Lemma 2.2 (Simultaneous extension). -/
theorem simultaneous_extension {JV : Type} [Fintype JV] [DecidableEq JV] {J : SimpleGraph JV} {T w : ℕ}
    (hJ : IsVtxCrit J T) (hT3 : 3 ≤ T) (hw : 2 ≤ w)
    (e2 : ExtOf J T) (he2 : e2.m = 2)
    (targets : List (Finset JV × ExtOf J T))
    (htgt_col : ∀ p ∈ targets,
      ((addStable J p.2.nbr).induce (Sum.inl '' (p.1 : Set JV))ᶜ).Colorable (T - 1))
    (hcover_edges : ∀ u v : JV, J.Adj u v →
      (J.induce ({u, v}ᶜ : Set JV)).Colorable (T - 2) ∨ ∃ p ∈ targets, p.1 = {u, v})
    (hbound : 2 * w * targets.length < 2 ^ (w - 1)) :
    ∃ (G_V : Type) (_ : Fintype G_V) (G : SimpleGraph G_V),
      IsDoubleCrit G (w * T + 1) ∧ (∃ x y : G_V, x ≠ y ∧ ¬ G.Adj x y) := by
  classical
  have hT2 : 2 ≤ T := by omega
  let bitOf : Fin e2.m → Bool := fun a => decide (a.1 = 1)
  let finOf : Bool → Fin e2.m := fun b => ⟨if b then 1 else 0, by cases b <;> dsimp <;> omega⟩
  have hfin_bit : ∀ a : Fin e2.m, finOf (bitOf a) = a := fun a =>
    Fin.ext (by simp only [finOf, bitOf]; by_cases h : a.1 = 1 <;> simp [h] <;> have := a.2 <;> omega)
  have hbit_fin : ∀ b : Bool, bitOf (finOf b) = b := fun b => by cases b <;> simp [finOf, bitOf]
  have hfin_ne : ∀ b : Bool, finOf (!b) ≠ finOf b := fun b h => by
    have := congrArg bitOf h; simp [hbit_fin] at this
  let nbr2 : Bool → Set JV := fun b => e2.nbr (finOf b)
  let pairs : List (Fin w × Fin targets.length) :=
    (List.finRange w).flatMap (fun i => (List.finRange targets.length).map (fun j => (i, j)))
  have hpairs_len : pairs.length = w * targets.length := by
    simp [pairs, List.length_flatMap, List.length_map, List.length_finRange]
  have hmem_pairs : ∀ i : Fin w, ∀ j : Fin targets.length, (i, j) ∈ pairs := fun i j => by
    simp only [pairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]; exact ⟨i, j, rfl⟩
  let dirsList : List (Fin w) := pairs.map Prod.fst
  have hdirs_len : dirsList.length = w * targets.length := by simp [dirsList, hpairs_len]
  rcases reserve_lines dirsList (by rw [hdirs_len]; nlinarith) with ⟨base, hbase_zero, hline_disj⟩
  let K := dirsList.length
  let dirs : Fin K → Fin w := dirsList.get
  let tgts : Fin K → Finset JV × ExtOf J T := fun t =>
    targets.get ((pairs.get ⟨t.1, by simpa [K, dirsList] using t.2⟩).2)
  have hdir_eq : ∀ t : Fin K, dirs t = (pairs.get ⟨t.1, by simpa [K, dirsList] using t.2⟩).1 :=
    fun t => by simp [dirs, dirsList]
  have hdisj_cell := cellId_disagree dirs base (fun t₁ t₂ hne x h1 h2 => hline_disj t₁ t₂ hne x h1 h2)
  have hfree2 : ∀ b : Bool, ∃ c : J.Coloring (Fin T), ∃ col : Fin T, ∀ v ∈ nbr2 (!b), c v ≠ col := fun b => by
    rcases e2.blocks_only hJ (finOf b) with ⟨c, hc⟩; exact ⟨c, hc (finOf (!b)) (hfin_ne b)⟩
  let cjFix : Bool → J.Coloring (Fin T) := fun b => Classical.choose (hfree2 b)
  let colFix : Bool → Fin T := fun b => Classical.choose (Classical.choose_spec (hfree2 b))
  have hcolFix : ∀ b v, v ∈ nbr2 (!b) → cjFix b v ≠ colFix b :=
    fun b => Classical.choose_spec (Classical.choose_spec (hfree2 b))
  let G := addStable (joinPow w J) (cellNbrD dirs base nbr2 tgts)
  have hG_col : G.Colorable (w * T + 1) := by
    rcases joinPow_colorable (w := w) hJ.col with ⟨c⟩
    let f : (Fin w × JV) ⊕ AddedVD dirs base tgts → Fin (w * T + 1)
      | Sum.inl q => ⟨(c q).1, by have := (c q).2; omega⟩
      | Sum.inr _ => ⟨w * T, by omega⟩
    refine ⟨⟨f, ?_⟩⟩
    rintro (q1 | a1) (q2 | a2) h
    · intro heq; exact c.valid h (Fin.ext (Fin.mk.inj heq))
    · intro heq; have h1 := (c q1).2; have h2 : (c q1).1 = w * T := congrArg Fin.val heq; omega
    · intro heq; have h1 := (c q2).2; have h2 : w * T = (c q2).1 := congrArg Fin.val heq; omega
    · exact h.elim
  have hG_not_col : ¬ G.Colorable (w * T) := by
    intro ⟨f⟩
    let g : (joinPow w J).Coloring (Fin (w * T)) := ⟨fun q => f (Sum.inl q), fun {q1 q2} h => f.valid h⟩
    have ⟨hcard, _, hcov⟩ := joinPow_palette_decomp hJ g
    let P : Fin w → Finset (Fin (w * T)) := fun j => Finset.univ.image (fun v : JV => g (j, v))
    have hblock_j : ∀ j : Fin w, ∃ b : Bool, ∀ col ∈ P j, ∃ v ∈ nbr2 b, g (j, v) = col := fun j => by
      let e := (P j).equivFin; have hc : (P j).card = T := hcard j
      let cj : J.Coloring (Fin T) := {
        toFun := fun v => Fin.cast hc (e ⟨g (j, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
        map_rel' := fun {u v} huv heq => g.valid (v := (j, u)) (w := (j, v)) (Or.inr huv)
          (congrArg Subtype.val (e.injective (fin_eq_of_cast_eq heq))) }
      rcases e2.blocks_some cj with ⟨a, ha⟩
      refine ⟨bitOf a, fun col hcol => ?_⟩
      rcases ha (Fin.cast hc (e ⟨col, hcol⟩)) with ⟨v, hv, hcv⟩
      exact ⟨v, by simpa [nbr2, hfin_bit] using hv,
        congrArg Subtype.val (e.injective (fin_eq_of_cast_eq hcv))⟩
    choose x hx using hblock_j
    by_cases hlin : ∃ t : Fin K, inLineD dirs base t x
    · rcases hlin with ⟨t, ht⟩
      let i₀ := dirs t; let e := (P i₀).equivFin; have hc : (P i₀).card = T := hcard i₀
      let ci : J.Coloring (Fin T) := {
        toFun := fun v => Fin.cast hc (e ⟨g (i₀, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
        map_rel' := fun {u v} huv heq => g.valid (v := (i₀, u)) (w := (i₀, v)) (Or.inr huv)
          (congrArg Subtype.val (e.injective (fin_eq_of_cast_eq heq))) }
      rcases (tgts t).2.blocks_some ci with ⟨u, hu⟩
      let a : AddedVD dirs base tgts := Sum.inr ⟨t, u⟩
      rcases hcov (f (Sum.inr a)) with ⟨j, hj⟩
      by_cases hji : j = i₀
      · subst hji
        rcases hu (Fin.cast hc (e ⟨f (Sum.inr a), hj⟩)) with ⟨v, hv, hcv⟩
        exact f.valid (v := Sum.inl (i₀, v)) (w := Sum.inr a)
          (by show (i₀, v) ∈ cellNbrD dirs base nbr2 tgts a; simp [cellNbrD, a, i₀, hv])
          (congrArg Subtype.val (e.injective (fin_eq_of_cast_eq hcv)))
      · rcases hx j (f (Sum.inr a)) hj with ⟨v, hv, hgv⟩
        exact f.valid (v := Sum.inl (j, v)) (w := Sum.inr a)
          (by show (j, v) ∈ cellNbrD dirs base nbr2 tgts a; simp [cellNbrD, a, show j ≠ dirs t from hji, ← ht j hji, hv]) hgv
    · let c : FreePtD dirs base := ⟨x, by push Not at hlin; exact hlin⟩
      let a : AddedVD dirs base tgts := Sum.inl c
      rcases hcov (f (Sum.inr a)) with ⟨j, hj⟩
      rcases hx j (f (Sum.inr a)) hj with ⟨v, hv, hgv⟩
      exact f.valid (v := Sum.inl (j, v)) (w := Sum.inr a) hv hgv
  have hold_two : ∀ q1 q2 : Fin w × JV,
      ((joinPow w J).induce ({q1, q2}ᶜ : Set (Fin w × JV))).Colorable (w * T - 2) →
      (G.induce ({Sum.inl q1, Sum.inl q2}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T - 1) := by
    intro q1 q2 ⟨d⟩
    have hm : ∀ (q : Fin w × JV), Sum.inl q ∈ ({Sum.inl q1, Sum.inl q2}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts)) →
        q ∈ ({q1, q2}ᶜ : Set (Fin w × JV)) :=
      fun q h hq => h (hq.elim (fun h1 => Or.inl (congrArg Sum.inl h1)) (fun h2 => Or.inr (congrArg Sum.inl h2)))
    let f : ({Sum.inl q1, Sum.inl q2}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts)) → Fin (w * T - 1) :=
      fun p => match hp : p.1 with
        | Sum.inl q => ⟨(d ⟨q, hm q (hp ▸ p.2)⟩).1, by have := (d ⟨q, hm q (hp ▸ p.2)⟩).2; omega⟩
        | Sum.inr _ => ⟨w * T - 2, Nat.sub_lt_sub_left (by nlinarith) (by decide)⟩
    refine ⟨⟨f, ?_⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    cases a with
    | inl u =>
      cases b with
      | inl v => intro heq; exact d.valid (v := ⟨u, hm u ha⟩) (w := ⟨v, hm v hb⟩) hab (Fin.ext (Fin.mk.inj heq))
      | inr _ => intro heq; have h1 := (d ⟨u, hm u ha⟩).2; have h2 : (d ⟨u, hm u ha⟩).1 = w * T - 2 := congrArg Fin.val heq; omega
    | inr _ =>
      cases b with
      | inl v => intro heq; have h1 := (d ⟨v, hm v hb⟩).2; have h2 : w * T - 2 = (d ⟨v, hm v hb⟩).1 := congrArg Fin.val heq; omega
      | inr _ => exact hab.elim
  have hnew_old : ∀ (a₀ : AddedVD dirs base tgts) (j₀ : Fin w) (z₀ : JV),
      (j₀, z₀) ∈ cellNbrD dirs base nbr2 tgts a₀ →
      (G.induce ({Sum.inl (j₀, z₀), Sum.inr a₀}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T - 1) := by
    intro a₀ j₀ z₀ hz₀
    cases a₀ with
    | inl c =>
      exact simExt_del_fix dirs base nbr2 tgts hJ e2 finOf hfin_ne (fun _ => rfl) hdisj_cell cjFix colFix hcolFix
        (Sum.inl c) j₀ z₀ (c.1 j₀) rfl hz₀
    | inr tu =>
      rcases tu with ⟨t, u⟩
      by_cases hj : j₀ = dirs t
      · subst hj; exact simExt_del_var dirs base nbr2 tgts hT2 hdisj_cell cjFix colFix hcolFix t u z₀ (by simpa [cellNbrD] using hz₀)
      · exact simExt_del_fix dirs base nbr2 tgts hJ e2 finOf hfin_ne (fun _ => rfl) hdisj_cell cjFix colFix hcolFix
          (Sum.inr ⟨t, u⟩) j₀ z₀ (base t j₀) (by simp [cellOfD, fixedValD, hj]) hz₀
  have hdel_edge : ∀ x y : (Fin w × JV) ⊕ AddedVD dirs base tgts, G.Adj x y →
      (G.induce ({x, y}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T - 1) := by
    intro x y hxy
    cases x with
    | inl q1 =>
      cases y with
      | inl q2 =>
        rcases hxy with hne | hadj
        · exact hold_two q1 q2 (joinPow_del_cross_edge hJ hne q1.2 q2.2)
        · by_cases hq : q1.1 = q2.1
          · rcases hcover_edges q1.2 q2.2 hadj with htwo | ⟨p, hp, hp_eq⟩
            · rw [show q2 = (q1.1, q2.2) from Prod.ext hq.symm rfl]
              exact hold_two q1 (q1.1, q2.2) (joinPow_del_same_two hJ q1.1 q1.2 q2.2 htwo hT3)
            · rcases List.mem_iff_get.mp hp with ⟨idx, hidx⟩
              rcases List.mem_iff_get.mp (hmem_pairs q1.1 idx) with ⟨tp, htp⟩
              let t : Fin K := ⟨tp.1, by simpa [K, dirsList] using tp.2⟩
              have hdir_t : dirs t = q1.1 := by rw [hdir_eq]; exact congrArg Prod.fst htp
              have htgt_t : tgts t = p := by simp only [tgts]; rw [← hidx]; congr 1; exact congrArg Prod.snd htp
              have hdt : ((addStable J (tgts t).2.nbr).induce (Sum.inl '' ({q1.2, q2.2} : Set JV))ᶜ).Colorable (T - 1) := by
                rw [htgt_t, show ({q1.2, q2.2} : Set JV) = (p.1 : Set JV) by rw [hp_eq]; simp]
                exact htgt_col p hp
              have hres := simExt_del_target dirs base nbr2 tgts hT2 hdisj_cell cjFix colFix hcolFix t q1.2 q2.2 hdt
              rwa [hdir_t, show (q1.1, q2.2) = q2 from Prod.ext hq rfl] at hres
          · exact hold_two q1 q2 (joinPow_del_cross_edge hJ hq q1.2 q2.2)
      | inr a2 => exact hnew_old a2 q1.1 q1.2 hxy
    | inr a1 =>
      cases y with
      | inl q2 =>
        rw [show ({Sum.inr a1, Sum.inl q2}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts)) =
          {Sum.inl q2, Sum.inr a1}ᶜ by ext z; simp [or_comm]]
        exact hnew_old a1 q2.1 q2.2 hxy
      | inr a2 => exact hxy.elim
  have hG_del_vtx : ∀ z : (Fin w × JV) ⊕ AddedVD dirs base tgts,
      (G.induce ({z}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts))).Colorable (w * T) := by
    intro z
    have hnb : ∃ y, G.Adj z y := by
      cases z with
      | inl q =>
        let j' : Fin w := if q.1.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        exact ⟨Sum.inl (j', q.2), Or.inl fun h => by
          have := congrArg Fin.val h; by_cases h0 : q.1.1 = 0 <;> simp [j', h0] at this⟩
      | inr a =>
        cases a with
        | inl c =>
          rcases e2.nbr_ne (finOf (c.1 ⟨0, by omega⟩)) with ⟨v, hv⟩
          exact ⟨Sum.inl (⟨0, by omega⟩, v), hv⟩
        | inr tu =>
          rcases (tgts tu.1).2.nbr_ne tu.2 with ⟨v, hv⟩
          exact ⟨Sum.inl (dirs tu.1, v), by show (dirs tu.1, v) ∈ cellNbrD _ _ _ _ _; simp [cellNbrD, hv]⟩
    rcases hnb with ⟨y, hy⟩
    rcases hdel_edge z y hy with ⟨d⟩
    have hTpos : 1 ≤ w * T := by nlinarith
    let f : ({z}ᶜ : Set ((Fin w × JV) ⊕ AddedVD dirs base tgts)) → Fin (w * T) := fun p =>
      if hp : p.1 = y then ⟨w * T - 1, by omega⟩
      else ⟨(d ⟨p.1, fun h => h.elim (fun h1 => p.2 h1) (fun h2 => hp h2)⟩).1, by
        have := (d ⟨p.1, fun h => h.elim (fun h1 => p.2 h1) (fun h2 => hp h2)⟩).2; omega⟩
    refine ⟨⟨f, ?_⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    by_cases h1 : a = y <;> by_cases h2 : b = y
    · subst h1; subst h2; exact (G.loopless.irrefl _ hab).elim
    · intro heq; simp only [f, dif_pos h1, dif_neg h2] at heq
      have ha' := (d ⟨b, fun h => h.elim (fun x => hb x) (fun x => h2 x)⟩).2
      have hval : w * T - 1 = (d ⟨b, fun h => h.elim (fun x => hb x) (fun x => h2 x)⟩).1 := congrArg Fin.val heq; omega
    · intro heq; simp only [f, dif_neg h1, dif_pos h2] at heq
      have ha' := (d ⟨a, fun h => h.elim (fun x => ha x) (fun x => h1 x)⟩).2
      have hval : (d ⟨a, fun h => h.elim (fun x => ha x) (fun x => h1 x)⟩).1 = w * T - 1 := congrArg Fin.val heq; omega
    · intro heq; simp only [f, dif_neg h1, dif_neg h2] at heq
      exact d.valid (v := ⟨a, fun h => h.elim (fun x => ha x) (fun x => h1 x)⟩)
        (w := ⟨b, fun h => h.elim (fun x => hb x) (fun x => h2 x)⟩) hab (Fin.ext (Fin.mk.inj heq))
  have hG_dc : IsDoubleCrit G (w * T + 1) := {
    two_le := by nlinarith, col := hG_col, not_col := by simpa using hG_not_col,
    del_vtx := by simpa using hG_del_vtx, del_edge := fun x y hxy => by simpa using hdel_edge x y hxy
  }
  have htwo_free : ∃ c₁ c₂ : FreePtD dirs base, c₁ ≠ c₂ := by
    let used : Finset (Fin w → Bool) := Finset.univ.filter (fun c => ∃ t : Fin K, inLineD dirs base t c)
    have hused_card : used.card ≤ 2 * K := by
      have hsub : used ⊆ (Finset.univ : Finset (Fin K)).biUnion
          (fun t => {base t, Function.update (base t) (dirs t) true}) := fun c hc => by
        rcases (Finset.mem_filter.mp hc).2 with ⟨t, ht⟩
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
        by_cases hct : c (dirs t) = false
        · refine Finset.mem_insert.mpr (Or.inl ?_); ext j
          by_cases hj : j = dirs t
          · subst hj; rw [hct, hbase_zero t]
          · exact ht j hj
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
          have hctt : c (dirs t) = true := by cases h : c (dirs t) <;> simp_all
          ext j; by_cases hj : j = dirs t
          · subst hj; simp [hctt]
          · simp [hj, ht j hj]
      exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_le_two)).trans (by simp [mul_comm]))
    have hfree_card : 2 ≤ (Finset.univ.filter (fun c : Fin w → Bool => ¬ ∃ t : Fin K, inLineD dirs base t c)).card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w → Bool)))
        (p := fun c => ∃ t : Fin K, inLineD dirs base t c)
      have htot : (Finset.univ : Finset (Fin w → Bool)).card = 2 ^ w := by simp
      have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
        have : w = (w - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [show K = w * targets.length from hdirs_len] at hused_card
      change used.card + _ = _ at hpart
      rw [htot, hpow] at hpart
      nlinarith
    rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun c : Fin w → Bool => ¬ ∃ t : Fin K, inLineD dirs base t c)).card)
      with ⟨c₁, hc₁, c₂, hc₂, hne⟩
    exact ⟨⟨c₁, by simpa using (Finset.mem_filter.mp hc₁).2⟩,
           ⟨c₂, by simpa using (Finset.mem_filter.mp hc₂).2⟩,
           fun h => hne (congrArg Subtype.val h)⟩
  rcases htwo_free with ⟨c₁, c₂, hcne⟩
  exact ⟨(Fin w × JV) ⊕ AddedVD dirs base tgts, inferInstance, G, hG_dc,
    Sum.inr (Sum.inl c₁), Sum.inr (Sum.inl c₂),
    fun h => hcne (Sum.inl.inj (Sum.inr.inj h)), id⟩

end Extensions

end Mod_Comb

section Mod_Cover

/-- A subcube (box) in `Bool^k` agrees with `box : Fin k → Option Bool` on fixed coordinates. -/
def matchesBox {k : ℕ} (box : Fin k → Option Bool) (x : Fin k → Bool) : Prop :=
  ∀ i : Fin k, ∀ b : Bool, box i = some b → x i = b

lemma charTwo_add_self {E : Type*} [Ring E] [CharP E 2] (x : E) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

lemma charTwo_add_sq {E : Type*} [CommRing E] [CharP E 2] (x y : E) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [this, charTwo_add_self, add_zero]

lemma charTwo_add_cube {E : Type*} [CommRing E] [CharP E 2] (x y : E) :
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
  have : (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 +
      (x ^ 2 * y + x ^ 2 * y) + (x * y ^ 2 + x * y ^ 2) := by ring
  rw [this, charTwo_add_self (x ^ 2 * y), charTwo_add_self (x * y ^ 2), add_zero, add_zero]

/-- For odd `j`, `3` is coprime to `2^j - 1`. -/
lemma coprime_three_two_pow_sub_one {j : ℕ} (hodd : Odd j) : Nat.Coprime 3 (2 ^ j - 1) := by
  rcases hodd with ⟨m, rfl⟩
  have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
      rw [this, Nat.mul_mod, ih]
  have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun ⟨q, hq⟩ => by
    have he : 2 ^ (2 * m + 1) = 3 * q + 1 := by rw [← hq, Nat.sub_add_cancel hpos]
    rw [he] at hmod
    omega

/-- Over `GF(2^j)` with `j` odd, `x ↦ x^3` is injective. -/
lemma cube_injective_GF2 {j : ℕ} (hj : j ≠ 0) (hodd : Odd j) :
    Function.Injective (fun x : GaloisField 2 j => x ^ 3) := by
  haveI : Fintype (GaloisField 2 j) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 j) = 2 ^ j := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (n := j) hj
  intro x y hxy
  by_cases hx : x = 0
  · subst hx; exact (pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp (by simpa using hxy.symm)).symm
  · by_cases hy : y = 0
    · subst hy; simpa using hxy
    · let z : GaloisField 2 j := x * y⁻¹
      have hz0 : z ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
      have hz3 : z ^ 3 = 1 := by
        simp only [z, mul_pow, inv_pow, hxy]
        exact mul_inv_cancel₀ (pow_ne_zero 3 hy)
      have hzq : z ^ (2 ^ j - 1) = 1 := by
        rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one z hz0
      have hd3 : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hz3
      have hdq : orderOf z ∣ 2 ^ j - 1 := orderOf_dvd_of_pow_eq_one hzq
      have hord1 : orderOf z = 1 :=
        Nat.dvd_one.mp ((coprime_three_two_pow_sub_one hodd).gcd_eq_one ▸ Nat.dvd_gcd hd3 hdq)
      have hz1 : z = 1 := orderOf_eq_one_iff.mp hord1
      calc x = z * y := by simp [z, mul_assoc, inv_mul_cancel₀ hy]
        _ = y := by rw [hz1, one_mul]

/-- Any `(ZMod 2)`-linear functional on a finite field `E` has the form `x ↦ τ (a * x)`. -/
lemma dual_repr_GF2 {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (τ : E →ₗ[ZMod 2] ZMod 2) (hτ1 : τ 1 = 1) (φ : E →ₗ[ZMod 2] ZMod 2) :
    ∃ a : E, ∀ x : E, φ x = τ (a * x) := by
  let mapL : E →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := {
    toFun := fun a => {
      toFun := fun x => τ (a * x)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, ← mul_assoc, mul_comm a (algebraMap (ZMod 2) E c),
          mul_assoc, ← Algebra.smul_def, map_smul]
    }
    map_add' := fun a b => by ext x; simp [add_mul, map_add]
    map_smul' := fun c a => by
      ext x; simp [Algebra.smul_def, mul_assoc, ← Algebra.smul_def, map_smul]
  }
  have hinj : Function.Injective mapL := by
    rw [injective_iff_map_eq_zero]
    intro a ha; by_contra hne
    have h0 : τ (a * a⁻¹) = 0 := by
      have := congrArg (fun f => f a⁻¹) ha; simpa [mapL] using this
    rw [mul_inv_cancel₀ hne, hτ1] at h0; exact one_ne_zero h0
  have hcard : Nat.card E = Nat.card (E →ₗ[ZMod 2] ZMod 2) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E),
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E →ₗ[ZMod 2] ZMod 2),
        Subspace.dual_finrank_eq]
  haveI : Finite (E →ₗ[ZMod 2] ZMod 2) := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Nat.card_pos.ne')
  haveI : Fintype (E →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hfc : Fintype.card E = Fintype.card (E →ₗ[ZMod 2] ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard
  rcases ((Fintype.bijective_iff_injective_and_card mapL).mpr ⟨hinj, hfc⟩).2 φ with ⟨a, ha⟩
  exact ⟨a, fun x => (congrArg (fun f => f x) ha).symm⟩

open scoped Pointwise in
/-- Adding one linear equation over `ZMod 2` cuts a nonempty affine set by at most a factor of `2`. -/
lemma affine_filter_half {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (W : Submodule (ZMod 2) V) (p₀ : V) (ψ : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    ∃ (W' : Submodule (ZMod 2) V) (p₁ : V),
      (∀ v, (v ∈ p₀ +ᵥ (W : Set V) ∧ ψ v = c) ↔ v ∈ p₁ +ᵥ (W' : Set V)) ∧
      Nat.card W ≤ 2 * Nat.card W' ∨
      ∀ v ∈ p₀ +ᵥ (W : Set V), ψ v ≠ c := by
  classical
  by_cases hex : ∃ p₁, p₁ ∈ p₀ +ᵥ (W : Set V) ∧ ψ p₁ = c
  · rcases hex with ⟨p₁, hp1, hψ1⟩
    let W' := W ⊓ LinearMap.ker ψ
    refine ⟨W', p₁, Or.inl ⟨?_, ?_⟩⟩
    · intro v
      constructor
      · rintro ⟨hv, hψv⟩
        rcases hp1 with ⟨w1, hw1, rfl⟩
        rcases hv with ⟨w, hw, rfl⟩
        refine ⟨w - w1, ⟨W.sub_mem hw hw1, ?_⟩, by simp only [vadd_eq_add]; abel⟩
        show ψ (w - w1) = 0
        have : w - w1 = (p₀ + w) - (p₀ + w1) := by abel
        rw [this, map_sub, show ψ (p₀ + w) = c from hψv, show ψ (p₀ + w1) = c from hψ1, sub_self]
      · rintro ⟨w', ⟨hw'W, hw'k⟩, rfl⟩
        rcases hp1 with ⟨w1, hw1, rfl⟩
        refine ⟨⟨w' + w1, W.add_mem hw'W hw1, by simp only [vadd_eq_add]; abel⟩, ?_⟩
        change ψ (p₀ + w1 + w') = c
        rw [map_add, show ψ (p₀ + w1) = c from hψ1, LinearMap.mem_ker.mp hw'k, add_zero]
    · let ψW : W →ₗ[ZMod 2] ZMod 2 := ψ.comp W.subtype
      have hker_eq : Fintype.card (LinearMap.ker ψW) = Fintype.card W' := by
        let e : LinearMap.ker ψW ≃ W' := {
          toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        exact Fintype.card_congr e
      have hprod : Fintype.card W = Fintype.card (LinearMap.range ψW) * Fintype.card (LinearMap.ker ψW) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ψW),
            Nat.card_congr (LinearMap.quotKerEquivRange ψW).toEquiv, mul_comm]
      have hrng : Fintype.card (LinearMap.range ψW) ≤ 2 := by
        calc Fintype.card (LinearMap.range ψW) ≤ Fintype.card (ZMod 2) := Fintype.card_subtype_le _
          _ = 2 := by decide
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hprod, hker_eq]
      exact Nat.mul_le_mul_right _ hrng
  · push Not at hex
    exact ⟨⊥, 0, Or.inr hex⟩

/-- Any nonempty intersection of 3 affine hyperplanes over `ZMod 2` has density ≥ `1/8`. -/
lemma three_aff_card_ge {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (f₁ f₂ f₃ : V →ₗ[ZMod 2] ZMod 2) (c₁ c₂ c₃ : ZMod 2)
    (hne : ∃ p : V, f₁ p = c₁ ∧ f₂ p = c₂ ∧ f₃ p = c₃) :
    Fintype.card V ≤ 8 * (Finset.univ.filter (fun p : V => f₁ p = c₁ ∧ f₂ p = c₂ ∧ f₃ p = c₃)).card := by
  classical
  let K : Submodule (ZMod 2) V := LinearMap.ker f₁ ⊓ LinearMap.ker f₂ ⊓ LinearMap.ker f₃
  let F : V →ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) :=
    f₁.prod (f₂.prod f₃)
  have hker : LinearMap.ker F = K := by
    ext v; simp [F, K, LinearMap.mem_ker, Prod.ext_iff, and_assoc]
  have hprod : Fintype.card V = Fintype.card (LinearMap.range F) * Fintype.card K := by
    rw [← hker, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker F),
        Nat.card_congr (LinearMap.quotKerEquivRange F).toEquiv, mul_comm]
  have hrng : Fintype.card (LinearMap.range F) ≤ 8 := by
    calc Fintype.card (LinearMap.range F) ≤ Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) :=
          Fintype.card_subtype_le _
      _ = 8 := by decide
  rcases hne with ⟨p₀, h1, h2, h3⟩
  have hbij : (Finset.univ.filter (fun p : V => f₁ p = c₁ ∧ f₂ p = c₂ ∧ f₃ p = c₃)).card = Fintype.card K := by
    let S := Finset.univ.filter (fun p : V => f₁ p = c₁ ∧ f₂ p = c₂ ∧ f₃ p = c₃)
    have hcard_S : S.card = Fintype.card S := (Fintype.card_coe S).symm
    rw [hcard_S]
    refine Fintype.card_congr {
      toFun := fun x => ⟨x.1 - p₀, by
        have hx := (Finset.mem_filter.mp x.2).2
        simp [K, LinearMap.mem_ker, map_sub, hx.1, hx.2.1, hx.2.2, h1, h2, h3]⟩
      invFun := fun k => ⟨p₀ + k.1, by
        have hk1 : f₁ k.1 = 0 := k.2.1.1
        have hk2 : f₂ k.1 = 0 := k.2.1.2
        have hk3 : f₃ k.1 = 0 := k.2.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, map_add]
        exact ⟨by rw [h1, hk1, add_zero], by rw [h2, hk2, add_zero], by rw [h3, hk3, add_zero]⟩⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel _ _)
      right_inv := fun k => Subtype.ext (add_sub_cancel_left _ _)
    }
  rw [hprod, hbij]
  exact Nat.mul_le_mul_right _ hrng

/-- Subset-sum representation from any list whose span over `ZMod 2` contains `w`. -/
lemma subset_sum_of_mem_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (L : List V) {w : V} (hw : w ∈ Submodule.span (ZMod 2) {x | x ∈ L}) :
    ∃ pick : Fin L.length → Bool, (∑ i : Fin L.length, if pick i then L.get i else 0) = w := by
  induction L generalizing w with
  | nil =>
    have hw0 : w = 0 := by simpa using hw
    exact ⟨Fin.elim0, by simp [hw0]⟩
  | cons d rest ih =>
    have hspan : Submodule.span (ZMod 2) {x | x ∈ d :: rest} =
        Submodule.span (ZMod 2) {d} ⊔ Submodule.span (ZMod 2) {x | x ∈ rest} := by
      rw [← Submodule.span_union]; congr 1; ext x; simp
    rw [hspan, Submodule.mem_sup] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rcases ih hv with ⟨pick, hpick⟩
    refine ⟨Fin.cases (decide (c = 1)) pick, ?_⟩
    have hsf : (∑ i : Fin (d :: rest).length, if (Fin.cases (decide (c = 1)) pick i : Bool) = true then (d :: rest).get i else 0) =
        (if decide (c = 1) = true then d else 0) + ∑ i : Fin rest.length, if pick i = true then rest.get i else 0 := by
      let g : Fin (rest.length + 1) → V := fun i =>
        if (Fin.cases (decide (c = 1)) pick i : Bool) = true then (d :: rest).get i else 0
      have h1 : ∑ i : Fin (rest.length + 1), g i = g 0 + ∑ i : Fin rest.length, g i.succ := Fin.sum_univ_succ g
      have h0 : g 0 = if decide (c = 1) = true then d else 0 := by simp [g, List.get_eq_getElem]
      have hs : ∀ i : Fin rest.length, g i.succ = if pick i = true then rest.get i else 0 :=
        fun i => by dsimp only [g]; rw [Fin.cases_succ]; rfl
      rw [show (∑ i : Fin (d :: rest).length, if (Fin.cases (decide (c = 1)) pick i : Bool) = true then (d :: rest).get i else 0) =
          ∑ i : Fin (rest.length + 1), g i from rfl, h1, h0]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => hs i)
    rw [hsf]
    have hc : (if decide (c = 1) = true then d else 0) = c • d := by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl <;> simp
    rw [hc, hpick]

/-- Given a nonzero `(ZMod 2)`-linear functional `μ` not vanishing on `K`, there exist
    elements `B s ∈ K` with `μ (B s) = 1` and dual functionals `c s : E →ₗ[ZMod 2] ZMod 2`
    separating `K \ {0}` with `c s (B t) = δ_{st}`. -/
lemma dual_basis_on_slice {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (K : Submodule (ZMod 2) E) (μ : E →ₗ[ZMod 2] ZMod 2)
    (he0 : ∃ e₀ ∈ K, μ e₀ = 1) :
    ∃ (r : ℕ) (B : Fin r → E) (c : Fin r → (E →ₗ[ZMod 2] ZMod 2)),
      (∀ s, B s ∈ K ∧ μ (B s) = 1) ∧
      (∀ s t, c s (B t) = if s = t then 1 else 0) ∧
      (∀ e ∈ K, e = 0 ↔ ∀ s, c s e = 0) := by
  classical
  rcases he0 with ⟨e₀, he₀K, hμe₀⟩
  let S : Set K := {x : K | μ x.1 = 1}
  have hspan : Submodule.span (ZMod 2) S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : μ x.1 = 1
    · exact Submodule.subset_span hx
    · have hx0 : μ x.1 = 0 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (μ x.1)).resolve_right hx
      have h1 : (⟨e₀, he₀K⟩ : K) ∈ Submodule.span (ZMod 2) S := Submodule.subset_span hμe₀
      have h2 : (⟨e₀, he₀K⟩ + x : K) ∈ Submodule.span (ZMod 2) S :=
        Submodule.subset_span (by show μ (e₀ + x.1) = 1; rw [map_add, hμe₀, hx0, add_zero])
      have hsub : (⟨e₀, he₀K⟩ + x) - ⟨e₀, he₀K⟩ = x := add_sub_cancel_left _ _
      exact hsub ▸ Submodule.sub_mem _ h2 h1
  rcases exists_linearIndependent (ZMod 2) S with ⟨Tset, hTS, hTspan, hTli⟩
  let b : Module.Basis Tset (ZMod 2) K :=
    Module.Basis.mk hTli (by rw [Subtype.range_coe, hTspan, hspan])
  haveI : Fintype Tset := Fintype.ofFinite Tset
  let e : Tset ≃ Fin (Fintype.card Tset) := Fintype.equivFin Tset
  let r := Fintype.card Tset
  let B : Fin r → E := fun s => (b (e.symm s)).1
  have hB_mem : ∀ s, B s ∈ K ∧ μ (B s) = 1 := fun s => by
    refine ⟨(b (e.symm s)).2, ?_⟩
    have : b (e.symm s) = (e.symm s).1 := by simp [b]
    rw [show B s = (b (e.symm s)).1 from rfl, this]
    exact hTS (e.symm s).2
  have hext : ∀ s : Fin r, ∃ f : E →ₗ[ZMod 2] ZMod 2, ∀ x : K, f x.1 = b.coord (e.symm s) x := by
    intro s
    rcases Submodule.exists_isCompl (p := K) with ⟨K', hcomp⟩
    let proj : E →ₗ[ZMod 2] K := Submodule.linearProjOfIsCompl K K' hcomp
    refine ⟨(b.coord (e.symm s)).comp proj, fun x => ?_⟩
    exact congrArg (b.coord (e.symm s)) (Submodule.linearProjOfIsCompl_apply_left hcomp x)
  choose c hc using hext
  refine ⟨r, B, c, hB_mem, ?_, ?_⟩
  · intro s t
    rw [show B t = (b (e.symm t)).1 from rfl, hc s (b (e.symm t)), Module.Basis.coord_apply,
        Module.Basis.repr_self]
    by_cases hst : s = t
    · subst hst; simp
    · have : e.symm t ≠ e.symm s := fun h => hst (e.symm.injective h).symm
      simp [hst, Finsupp.single_eq_of_ne this]
  · intro x hxK
    constructor
    · intro hx0; subst hx0; intro s; simp
    · intro hall
      have h0 : b.repr ⟨x, hxK⟩ = 0 := by
        ext t
        have := hall (e t)
        rw [hc (e t) ⟨x, hxK⟩, Equiv.symm_apply_apply, Module.Basis.coord_apply] at this
        exact this
      have : (⟨x, hxK⟩ : K) = 0 := b.repr.injective (by simpa using h0)
      exact congrArg Subtype.val this

/-- Greedy iteration: reduces a set of nonempty density-`≥ 1/8` events by `≤ 7/8` per step. -/
lemma greedy_blocking {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (inSet : C → V → Prop) [DecidableRel inSet]
    (hden : ∀ t : C, (Finset.univ.filter (inSet t)).Nonempty →
      Fintype.card V ≤ 8 * (Finset.univ.filter (inSet t)).card)
    (r : ℕ) (𝒜 : Finset C) (h𝒜 : ∀ t ∈ 𝒜, (Finset.univ.filter (inSet t)).Nonempty) :
    ∃ D : List V, D.length ≤ r ∧
      8 ^ r * (𝒜.filter (fun t => ∀ p ∈ D, ¬ inSet t p)).card ≤ 7 ^ r * 𝒜.card := by
  induction r generalizing 𝒜 with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ r ih =>
    by_cases hempty : 𝒜.card = 0
    · exact ⟨[], by simp, by
        have h0 : 𝒜 = ∅ := Finset.card_eq_zero.mp hempty
        simp [h0]⟩
    · have hsum : 𝒜.card * Fintype.card V ≤
          8 * ∑ p : V, (𝒜.filter (fun t => inSet t p)).card := by
        calc 𝒜.card * Fintype.card V
            = ∑ _t ∈ 𝒜, Fintype.card V := by simp
          _ ≤ ∑ t ∈ 𝒜, 8 * (Finset.univ.filter (inSet t)).card :=
              Finset.sum_le_sum fun t ht => hden t (h𝒜 t ht)
          _ = 8 * ∑ t ∈ 𝒜, (Finset.univ.filter (inSet t)).card := by rw [← Finset.mul_sum]
          _ = 8 * ∑ t ∈ 𝒜, ∑ p : V, (if inSet t p then 1 else 0) := by
              congr 1; refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          _ = 8 * ∑ p : V, ∑ t ∈ 𝒜, (if inSet t p then 1 else 0) := by rw [Finset.sum_comm]
          _ = 8 * ∑ p : V, (𝒜.filter (fun t => inSet t p)).card := by
              congr 1; refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hex_p : ∃ p : V, 𝒜.card ≤ 8 * (𝒜.filter (fun t => inSet t p)).card := by
        by_contra hall; push Not at hall
        have hVpos : 0 < Fintype.card V := by
          rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hempty) with ⟨t, ht⟩
          rcases h𝒜 t ht with ⟨p, _⟩
          exact Fintype.card_pos_iff.mpr ⟨p⟩
        have hlt : 8 * ∑ p : V, (𝒜.filter (fun t => inSet t p)).card < 𝒜.card * Fintype.card V := by
          calc 8 * ∑ p : V, (𝒜.filter (fun t => inSet t p)).card
              = ∑ p : V, 8 * (𝒜.filter (fun t => inSet t p)).card := Finset.mul_sum ..
            _ < ∑ _p : V, 𝒜.card := Finset.sum_lt_sum (fun p _ => le_of_lt (hall p))
                (let ⟨p⟩ := Fintype.card_pos_iff.mp hVpos; ⟨p, Finset.mem_univ _, hall p⟩)
            _ = 𝒜.card * Fintype.card V := by simp [mul_comm]
        omega
      rcases hex_p with ⟨p₀, hp₀⟩
      let 𝒜' := 𝒜.filter (fun t => ¬ inSet t p₀)
      have hpart : (𝒜.filter (fun t => inSet t p₀)).card + 𝒜'.card = 𝒜.card :=
        Finset.card_filter_add_card_filter_not (p := fun t => inSet t p₀)
      have hred : 8 * 𝒜'.card ≤ 7 * 𝒜.card := by omega
      rcases ih 𝒜' (fun t ht => h𝒜 t (Finset.mem_filter.mp ht).1) with ⟨D, hDlen, hDbound⟩
      refine ⟨p₀ :: D, by simp; omega, ?_⟩
      have heq : 𝒜.filter (fun t => ∀ p ∈ p₀ :: D, ¬ inSet t p) =
          𝒜'.filter (fun t => ∀ p ∈ D, ¬ inSet t p) := by
        ext t; simp [𝒜', and_assoc]
      rw [heq]
      calc 8 ^ (r + 1) * (𝒜'.filter (fun t => ∀ p ∈ D, ¬ inSet t p)).card
          = 8 * (8 ^ r * (𝒜'.filter (fun t => ∀ p ∈ D, ¬ inSet t p)).card) := by ring
        _ ≤ 8 * (7 ^ r * 𝒜'.card) := Nat.mul_le_mul_left 8 hDbound
        _ = 7 ^ r * (8 * 𝒜'.card) := by ring
        _ ≤ 7 ^ r * (7 * 𝒜.card) := Nat.mul_le_mul_left _ hred
        _ = 7 ^ (r + 1) * 𝒜.card := by ring

/-- Generic corollary of `greedy_blocking`: if `7^k * |𝒜| < 8^k`, some `≤ k`-list hits every member. -/
lemma greedy_blocking_cover {V T : Type*} [Fintype V] [DecidableEq T]
    (inSet : T → V → Prop) [∀ t, DecidablePred (inSet t)]
    (hden : ∀ t, (Finset.univ.filter (inSet t)).Nonempty →
      Fintype.card V ≤ 8 * (Finset.univ.filter (inSet t)).card)
    (k : ℕ) (𝒜 : Finset T)
    (h𝒜 : ∀ t ∈ 𝒜, (Finset.univ.filter (inSet t)).Nonempty)
    (hlt : 7 ^ k * 𝒜.card < 8 ^ k) :
    ∃ D : List V, D.length ≤ k ∧ ∀ t ∈ 𝒜, ∃ p ∈ D, inSet t p := by
  classical
  rcases greedy_blocking inSet hden k 𝒜 h𝒜 with ⟨D, hDlen, hDbound⟩
  refine ⟨D, hDlen, fun t ht => ?_⟩
  by_contra hnone; push Not at hnone
  have hge1 : 1 ≤ (𝒜.filter (fun t => ∀ p ∈ D, ¬ inSet t p)).card :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hnone⟩⟩
  have hfin : 8 ^ k ≤ 7 ^ k * 𝒜.card :=
    calc 8 ^ k = 8 ^ k * 1 := (mul_one _).symm
      _ ≤ 8 ^ k * (𝒜.filter (fun t => ∀ p ∈ D, ¬ inSet t p)).card := Nat.mul_le_mul_left _ hge1
      _ ≤ 7 ^ k * 𝒜.card := hDbound
  exact (not_le_of_gt hlt) hfin

/-- Affine flat defined by two linear equations over `ZMod 2`. -/
structure Flat2 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] where
  f₁ : V →ₗ[ZMod 2] ZMod 2
  c₁ : ZMod 2
  f₂ : V →ₗ[ZMod 2] ZMod 2
  c₂ : ZMod 2

def Flat2.mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (F : Flat2 V) (p : V) : Prop :=
  F.f₁ p = F.c₁ ∧ F.f₂ p = F.c₂

def Flat2.dir {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (F : Flat2 V) : Submodule (ZMod 2) V :=
  LinearMap.ker F.f₁ ⊓ LinearMap.ker F.f₂

/-- Build the doubled-bit box cover from a list of flats with private points. -/
lemma boxes_from_flats {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {U : Type*} [DecidableEq U] (outV : V → U)
    (D : List V)
    (hspan_dir : ∀ (f₁ f₂ : V →ₗ[ZMod 2] ZMod 2),
      Submodule.span (ZMod 2) {d : V | d ∈ D ∧ f₁ d = 0 ∧ f₂ d = 0} =
        LinearMap.ker f₁ ⊓ LinearMap.ker f₂)
    (a b : U)
    (rf : ℕ) (flats : Fin rf → Flat2 V) (priv : Fin rf → V)
    (hcov : ∀ p : V, outV p ≠ a ↔ ∃ s : Fin rf, (flats s).mem p)
    (hpriv_out : ∀ s : Fin rf, outV (priv s) = b)
    (hpriv_in : ∀ s : Fin rf, (flats s).mem (priv s))
    (hpriv_only : ∀ s s' : Fin rf, (flats s').mem (priv s) → s' = s) :
    let k := 2 * D.length
    let sumVec : (Fin k → Bool) → V := fun x =>
      ∑ i : Fin k, if x i then D.get ⟨i.1 / 2, by omega⟩ else 0
    ∃ (m : ℕ) (boxes : Fin m → (Fin k → Option Bool)),
      (∀ x : Fin k → Bool, outV (sumVec x) ≠ a ↔ ∃ t : Fin m, matchesBox (boxes t) x) ∧
      (∀ (t : Fin m) (i : Fin k) (v : Bool),
        (boxes t i = none ∨ boxes t i = some v) →
        ∃ x : Fin k → Bool, matchesBox (boxes t) x ∧ x i = v ∧ outV (sumVec x) = b ∧
          ∀ t' : Fin m, matchesBox (boxes t') x → t' = t) := by
  classical
  intro k sumVec
  let isFree : Fin rf → Fin D.length → Prop := fun s j => (flats s).f₁ (D.get j) = 0 ∧ (flats s).f₂ (D.get j) = 0
  let BoxIdx := Σ s : Fin rf, {α : Fin k → Bool //
    (∀ i : Fin k, isFree s ⟨i.1 / 2, by omega⟩ → α i = false) ∧ (flats s).mem (sumVec α)}
  let mkBox : BoxIdx → (Fin k → Option Bool) := fun ⟨s, α⟩ i =>
    if isFree s ⟨i.1 / 2, by omega⟩ then none else some (α.1 i)
  have hsum_split : ∀ (s : Fin rf) (x : Fin k → Bool),
      let α₀ : Fin k → Bool := fun i => if isFree s ⟨i.1 / 2, by omega⟩ then false else x i
      (flats s).mem (sumVec x) ↔ (flats s).mem (sumVec α₀) := by
    intro s x α₀
    have hdiff : sumVec x - sumVec α₀ ∈ (flats s).dir := by
      have : sumVec x - sumVec α₀ = ∑ i : Fin k,
          ((if x i then D.get ⟨i.1 / 2, by omega⟩ else 0) -
           (if α₀ i then D.get ⟨i.1 / 2, by omega⟩ else 0)) := by
        simp [sumVec, Finset.sum_sub_distrib]
      rw [this]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hf : isFree s ⟨i.1 / 2, by omega⟩
      · simp only [α₀, if_pos hf, Bool.false_eq_true, ite_false, sub_zero]
        by_cases hx : x i = true
        · simp only [hx, ite_true]; exact hf
        · simp [hx]
      · simp [α₀, hf]
    rcases hdiff with ⟨h1, h2⟩
    have he1 : (flats s).f₁ (sumVec x) = (flats s).f₁ (sumVec α₀) := sub_eq_zero.mp (by rw [← map_sub]; exact h1)
    have he2 : (flats s).f₂ (sumVec x) = (flats s).f₂ (sumVec α₀) := sub_eq_zero.mp (by rw [← map_sub]; exact h2)
    simp only [Flat2.mem, he1, he2]
  have hsum_eq_of_match : ∀ (bi : BoxIdx) (x : Fin k → Bool),
      matchesBox (mkBox bi) x →
      (fun i : Fin k => if isFree bi.1 ⟨i.1 / 2, by omega⟩ then false else x i) = bi.2.1 := by
    rintro ⟨s, ⟨α, hαf, _⟩⟩ x hx
    ext i
    by_cases hf : isFree s ⟨i.1 / 2, by omega⟩
    · simp [hf, hαf i hf]
    · simp only [hf, ite_false]
      exact hx i (α i) (by simp [mkBox, hf])
  let m := Fintype.card BoxIdx
  let e : Fin m ≃ BoxIdx := (Fintype.equivFin BoxIdx).symm
  refine ⟨m, fun t => mkBox (e t), ?_, ?_⟩
  · intro x
    rw [hcov]
    constructor
    · rintro ⟨s, hs⟩
      let α₀ : Fin k → Bool := fun i => if isFree s ⟨i.1 / 2, by omega⟩ then false else x i
      have hα₀m : (flats s).mem (sumVec α₀) := (hsum_split s x).mp hs
      let bi : BoxIdx := ⟨s, ⟨α₀, fun i hf => by simp [α₀, hf], hα₀m⟩⟩
      refine ⟨e.symm bi, ?_⟩
      simp only [Equiv.apply_symm_apply]
      intro i b hb
      simp only [mkBox] at hb
      dsimp only [mkBox, bi] at hb
      by_cases hf : isFree s ⟨i.1 / 2, by omega⟩
      · rw [if_pos hf] at hb; cases hb
      · rw [if_neg hf] at hb; cases hb; simp [α₀, hf]
    · rintro ⟨t, ht⟩
      rcases hbi : e t with ⟨s, α⟩
      refine ⟨s, ?_⟩
      have hsp := hsum_split s x; dsimp only at hsp; rw [hsp, hsum_eq_of_match ⟨s, α⟩ x (hbi ▸ ht)]
      exact α.2.2
  · intro t i₀ v hperm
    rcases hbi : e t with ⟨s, ⟨α, hαf, hαm⟩⟩
    have hperm' : mkBox ⟨s, ⟨α, hαf, hαm⟩⟩ i₀ = none ∨ mkBox ⟨s, ⟨α, hαf, hαm⟩⟩ i₀ = some v :=
      hbi ▸ hperm
    let α₁ : Fin k → Bool := if isFree s ⟨i₀.1 / 2, by omega⟩ then Function.update α i₀ v else α
    have hα₁_match : ∀ i, ¬ isFree s ⟨i.1 / 2, by omega⟩ → α₁ i = α i := by
      intro i hi; simp only [α₁]
      by_cases hf : isFree s ⟨i₀.1 / 2, by omega⟩
      · simp only [if_pos hf]
        have hne : i ≠ i₀ := fun h => hi (h ▸ hf)
        simp [hne]
      · simp [hf]
    have hα₁_i₀ : α₁ i₀ = v := by
      simp only [α₁]
      by_cases hf : isFree s ⟨i₀.1 / 2, by omega⟩
      · simp [hf]
      · simp only [if_neg hf]
        rcases hperm' with hn | hs
        · simp [mkBox, hf] at hn
        · simp [mkBox, hf] at hs; exact hs
    have hα₁_mem : (flats s).mem (sumVec α₁) := by
      have hsp := hsum_split s α₁; dsimp only at hsp; rw [hsp]
      have : (fun i : Fin k => if isFree s ⟨i.1 / 2, by omega⟩ then false else α₁ i) = α := by
        ext i; by_cases hf : isFree s ⟨i.1 / 2, by omega⟩
        · simp [hf, hαf i hf]
        · simp [hf, hα₁_match i hf]
      rw [this]; exact hαm
    -- Need w = priv s - sumVec α₁ ∈ (flats s).dir
    have hw_mem : priv s - sumVec α₁ ∈ (flats s).dir := by
      have hp := hpriv_in s
      exact ⟨by show (flats s).f₁ _ = 0; rw [map_sub, hp.1, hα₁_mem.1, sub_self],
             by show (flats s).f₂ _ = 0; rw [map_sub, hp.2, hα₁_mem.2, sub_self]⟩
    -- Express w as a subset sum of free directions using the twin bit avoiding i₀
    let freeList : List V := (List.finRange D.length).filterMap fun j =>
      if isFree s j then some (D.get j) else none
    let freeIdxList : List (Fin D.length) := (List.finRange D.length).filter fun j => decide (isFree s j)
    have hspan_free : Submodule.span (ZMod 2) {d : V | d ∈ freeIdxList.map D.get} = (flats s).dir := by
      rw [Flat2.dir, ← hspan_dir (flats s).f₁ (flats s).f₂]
      congr 1; ext d
      simp only [Set.mem_ofPred_eq, freeIdxList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, isFree]
      constructor
      · rintro ⟨j, hfree, rfl⟩; exact ⟨List.get_mem D j, hfree⟩
      · rintro ⟨hmem, hfree⟩; rcases List.mem_iff_get.mp hmem with ⟨j, rfl⟩; exact ⟨j, hfree, rfl⟩
    have hw_span : priv s - sumVec α₁ ∈ Submodule.span (ZMod 2) {d : V | d ∈ freeIdxList.map D.get} := by
      rw [hspan_free]; exact hw_mem
    rcases subset_sum_of_mem_span (freeIdxList.map D.get) hw_span with ⟨pick, hpick⟩
    -- For each j : Fin D.length, choose the bit in {2j, 2j+1} that is ≠ i₀
    let spareBit : Fin D.length → Fin k := fun j =>
      if i₀.1 = 2 * j.1 then ⟨2 * j.1 + 1, by omega⟩ else ⟨2 * j.1, by omega⟩
    have hspare_ne : ∀ j, spareBit j ≠ i₀ := fun j heq => by
      simp only [spareBit] at heq
      by_cases h : i₀.1 = 2 * j.1
      · simp only [if_pos h] at heq; have hv : 2 * j.1 + 1 = i₀.1 := Fin.mk.inj heq; omega
      · simp only [if_neg h] at heq; exact h (Fin.mk.inj heq).symm
    have hspare_div : ∀ j : Fin D.length, (spareBit j).1 / 2 = j.1 := fun j => by
      simp only [spareBit]
      by_cases h : i₀.1 = 2 * j.1
      · simp [h]; omega
      · simp [h]
    have hspare_inj : Function.Injective spareBit := fun j₁ j₂ h => by
      apply Fin.ext; have := congrArg (fun x : Fin k => x.1 / 2) h
      simpa [hspare_div] using this
    let chosen : Finset (Fin D.length) :=
      (Finset.univ : Finset (Fin (freeIdxList.map D.get).length)).biUnion fun idx =>
        if pick idx then {freeIdxList.get ⟨idx.1, by simpa using idx.2⟩} else ∅
    have hchosen_free : ∀ j ∈ chosen, isFree s j := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨idx, _, hidx⟩
      by_cases hp : pick idx = true
      · simp only [hp, ite_true, Finset.mem_singleton] at hidx
        subst hidx
        have hmem := List.get_mem freeIdxList ⟨idx.1, by simpa using idx.2⟩
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      · simp [hp] at hidx
    let x : Fin k → Bool := fun i =>
      if ∃ j ∈ chosen, spareBit j = i then true else α₁ i
    have hnodup : freeIdxList.Nodup := (List.nodup_finRange _).filter _
    have hfree_sum : sumVec x = sumVec α₁ + (priv s - sumVec α₁) := by
      have hα_at_spare : ∀ j ∈ chosen, α₁ (spareBit j) = false := by
        intro j hj
        have hfj : isFree s ⟨(spareBit j).1 / 2, by omega⟩ := by
          have : (⟨(spareBit j).1 / 2, by omega⟩ : Fin D.length) = j := Fin.ext (hspare_div j)
          rw [this]; exact hchosen_free j hj
        have hne := hspare_ne j
        simp only [α₁]
        by_cases hfi₀ : isFree s ⟨i₀.1 / 2, by omega⟩
        · simp only [if_pos hfi₀, Function.update_of_ne hne]
          exact hαf (spareBit j) hfj
        · simp only [if_neg hfi₀]; exact hαf (spareBit j) hfj
      have hdiff_x : sumVec x - sumVec α₁ = ∑ j ∈ chosen, D.get j := by
        have h1 : sumVec x - sumVec α₁ = ∑ i : Fin k,
            (if ∃ j ∈ chosen, spareBit j = i then D.get ⟨i.1 / 2, by omega⟩ else 0) := by
          dsimp only [sumVec]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          by_cases h : ∃ j ∈ chosen, spareBit j = i
          · rcases h with ⟨j, hj, rfl⟩
            have hax := hα_at_spare j hj
            simp [x, show ∃ j' ∈ chosen, spareBit j' = spareBit j from ⟨j, hj, rfl⟩, hax]
          · simp [x, h]
        rw [h1]
        have himg : Finset.univ.filter (fun i : Fin k => ∃ j ∈ chosen, spareBit j = i) =
            chosen.image spareBit := by ext i; simp
        rw [← Finset.sum_filter, himg, Finset.sum_image (fun a _ b _ h => hspare_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; exact Fin.ext (hspare_div j)
      have hsum_chosen : ∑ j ∈ chosen, D.get j =
          ∑ idx : Fin (freeIdxList.map D.get).length, if pick idx then (freeIdxList.map D.get).get idx else 0 := by
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (freeIdxList.map D.get).length)) : Set _)
            (fun idx => if pick idx then {freeIdxList.get ⟨idx.1, by simpa using idx.2⟩} else (∅ : Finset (Fin D.length))) := by
          intro a _ b _ hab
          by_cases ha : pick a = true <;> by_cases hb : pick b = true
          · change Disjoint (if pick a = true then _ else ∅) (if pick b = true then _ else ∅)
            rw [if_pos ha, if_pos hb, Finset.disjoint_singleton]
            intro heq; exact hab (Fin.ext (Fin.mk.inj (hnodup.get_inj_iff.mp heq)))
          · change Disjoint (if pick a = true then _ else ∅) (if pick b = true then _ else ∅)
            rw [if_pos ha, if_neg hb]; exact Finset.disjoint_empty_right _
          · change Disjoint (if pick a = true then _ else ∅) (if pick b = true then _ else ∅)
            rw [if_neg ha, if_pos hb]; exact Finset.disjoint_empty_left _
          · change Disjoint (if pick a = true then _ else ∅) (if pick b = true then _ else ∅)
            rw [if_neg ha, if_neg hb]; exact Finset.disjoint_empty_left _
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hp : pick idx = true
        · simp [hp]
        · simp [hp]
      rw [← hpick, ← hsum_chosen, ← hdiff_x]; abel
    have hsum_x : sumVec x = priv s := by rw [hfree_sum]; abel
    have hx_match : matchesBox (mkBox ⟨s, ⟨α, hαf, hαm⟩⟩) x := by
      intro i b hb
      simp only [mkBox] at hb
      by_cases hf : isFree s ⟨i.1 / 2, by omega⟩
      · simp only [hf, ↓reduceIte, reduceCtorEq] at hb
      · simp only [hf, ite_false] at hb
        have hb_eq := Option.some.inj hb; subst hb_eq
        have hnot : ¬ ∃ j ∈ chosen, spareBit j = i := by
          rintro ⟨j, hj, rfl⟩
          have : (⟨(spareBit j).1 / 2, by omega⟩ : Fin D.length) = j := Fin.ext (hspare_div j)
          rw [this] at hf; exact hf (hchosen_free j hj)
        simp [x, hnot, hα₁_match i hf]
    have hx_i₀ : x i₀ = v := by
      have hnot : ¬ ∃ j ∈ chosen, spareBit j = i₀ := by rintro ⟨j, _, hj⟩; exact hspare_ne j hj
      simp [x, hnot, hα₁_i₀]
    refine ⟨x, by change matchesBox (mkBox (e t)) x; rw [hbi]; exact hx_match, hx_i₀, by rw [hsum_x, hpriv_out s], ?_⟩
    intro t' ht'
    apply e.injective
    rw [hbi]
    rcases hbi' : e t' with ⟨s', ⟨α', hα'f, hα'm⟩⟩
    have hs'_mem : (flats s').mem (priv s) := by
      have hsp := hsum_split s' x; dsimp only at hsp; rw [← hsum_x, hsp, hsum_eq_of_match ⟨s', ⟨α', hα'f, hα'm⟩⟩ x (hbi' ▸ ht')]
      exact hα'm
    have hs'_eq : s' = s := hpriv_only s s' hs'_mem
    subst hs'_eq
    congr 1; apply Subtype.ext
    have h1 := hsum_eq_of_match ⟨s', ⟨α', hα'f, hα'm⟩⟩ x (hbi' ▸ ht')
    have h2 := hsum_eq_of_match ⟨s', ⟨α, hαf, hαm⟩⟩ x hx_match
    exact h1.symm.trans h2

set_option maxHeartbeats 800000 in
/-- Lemma 3.1: cover with prescribed private points in `Bool^k` (`k ≤ 96 * j`). -/
theorem cover_with_private_points {j : ℕ} (hj : 3 ≤ j) (hodd : Odd j)
    {U : Type} [Fintype U] [DecidableEq U]
    (hU_lo : 2 ^ j / 2 ≤ Fintype.card U) (hU_hi : Fintype.card U ≤ 2 ^ j) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 96 * j) (out : (Fin k → Bool) → U),
      (∀ (i : Fin k) (b : Bool) (u : U), ∃ x : Fin k → Bool, x i = b ∧ out x = u) ∧
      (∀ (a b : U), a ≠ b →
        ∃ (m : ℕ) (boxes : Fin m → (Fin k → Option Bool)),
          (∀ x : Fin k → Bool, out x ≠ a ↔ ∃ t : Fin m, matchesBox (boxes t) x) ∧
          (∀ (t : Fin m) (i : Fin k) (v : Bool),
            (boxes t i = none ∨ boxes t i = some v) →
            ∃ x : Fin k → Bool, matchesBox (boxes t) x ∧ x i = v ∧ out x = b ∧
              ∀ t' : Fin m, matchesBox (boxes t') x → t' = t)) := by
  classical
  let E := GaloisField 2 j
  haveI : Fintype E := Fintype.ofFinite E
  haveI : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hj0 : j ≠ 0 := by omega
  have hcardE : Fintype.card E = 2 ^ j := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (n := j) hj0
  let Q := 2 ^ j
  have hQ_even : Q = 2 * 2 ^ (j - 1) := by
    have hj1 : j = (j - 1) + 1 := by omega
    change 2 ^ j = 2 * 2 ^ (j - 1)
    conv_lhs => rw [hj1, pow_succ]
    ring
  have hcube_inj : Function.Injective (fun x : E => x ^ 3) := cube_injective_GF2 hj0 hodd
  have hcube_bij : Function.Bijective (fun x : E => x ^ 3) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hcube_inj, rfl⟩
  let L : E → E × E → E := fun u p => p.2 + (p.1 + u) ^ 3 + p.1 ^ 3
  let linL : E → (E × E →ₗ[ZMod 2] E) := fun u => {
    toFun := fun p => p.2 + u * p.1 ^ 2 + u ^ 2 * p.1
    map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, charTwo_add_sq]; ring
    map_smul' := fun c p => by
      have hc2 : (algebraMap (ZMod 2) E c) ^ 2 = algebraMap (ZMod 2) E c := by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl <;> simp
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl <;> simp
  }
  have hL_eq : ∀ u p, L u p = linL u p + u ^ 3 := fun u p => by
    simp only [L, linL, LinearMap.coe_mk, AddHom.coe_mk, charTwo_add_cube]
    have : p.2 + (p.1 ^ 3 + p.1 ^ 2 * u + p.1 * u ^ 2 + u ^ 3) + p.1 ^ 3 =
        (p.2 + u * p.1 ^ 2 + u ^ 2 * p.1 + u ^ 3) + (p.1 ^ 3 + p.1 ^ 3) := by ring
    rw [this, charTwo_add_self, add_zero]
  have hL_zero_iff : ∀ u x y, L u (x, y) = 0 ↔ (x + u) ^ 3 = x ^ 3 + y := fun u x y => by
    simp only [L]
    constructor
    · intro h
      have := congrArg (· + (y + x ^ 3)) h
      simp only [zero_add] at this
      have h1 : y + (x + u) ^ 3 + x ^ 3 + (y + x ^ 3) =
          (x + u) ^ 3 + (y + y) + (x ^ 3 + x ^ 3) := by ring
      rw [h1, charTwo_add_self, charTwo_add_self, add_zero, add_zero] at this
      exact this.trans (add_comm _ _)
    · intro h; rw [h]
      have : y + (x ^ 3 + y) + x ^ 3 = (y + y) + (x ^ 3 + x ^ 3) := by ring
      rw [this, charTwo_add_self, charTwo_add_self, add_zero]
  let fiberOf : E × E → E := fun p => Classical.choose (hcube_bij.2 (p.1 ^ 3 + p.2)) + p.1
  have hfiber_spec : ∀ p u, L u p = 0 ↔ u = fiberOf p := by
    intro ⟨x, y⟩ u; rw [hL_zero_iff]
    set t := Classical.choose (hcube_bij.2 (x ^ 3 + y))
    have ht : t ^ 3 = x ^ 3 + y := Classical.choose_spec (hcube_bij.2 (x ^ 3 + y))
    constructor
    · intro h
      have := congrArg (· + x) (hcube_inj (h.trans ht.symm))
      have h1 : x + u + x = u + (x + x) := by ring
      rw [h1, charTwo_add_self, add_zero] at this; exact this
    · intro h; subst h
      have : x + (t + x) = t + (x + x) := by ring
      rw [this, charTwo_add_self, add_zero, ht]
  have hfiber_ne : ∀ u : E, ∃ p : E × E, fiberOf p = u := fun u =>
    ⟨(0, u ^ 3), ((hfiber_spec (0, u ^ 3) u).mp (by simp [L, charTwo_add_self])).symm⟩
  -- Trace hyperplane T = {z^2 + z : z ∈ E}
  let φ : E →ₗ[ZMod 2] E := {
    toFun := fun z => z ^ 2 + z
    map_add' := fun x y => by rw [charTwo_add_sq]; ring
    map_smul' := fun c z => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl <;> simp
  }
  let T : Submodule (ZMod 2) E := LinearMap.range φ
  have h1_not_T : (1 : E) ∉ T := by
    rintro ⟨z, hz⟩
    have hz1 : z ≠ 1 := fun h => by subst h; simp [φ, charTwo_add_self] at hz
    have hsq : z ^ 2 = z + 1 := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hz
      have := congrArg (· + z) hz
      have h1 : z ^ 2 + z + z = z ^ 2 + (z + z) := by ring
      rw [h1, charTwo_add_self, add_zero] at this; exact this.trans (add_comm 1 z)
    have hz3 : z ^ 3 = 1 := by
      calc z ^ 3 = z * z ^ 2 := by ring
        _ = z * (z + 1) := by rw [hsq]
        _ = z ^ 2 + z := by ring
        _ = 1 := hz
    exact hz1 (hcube_inj (by simpa using hz3))
  have hker_card : Fintype.card (LinearMap.ker φ) = 2 := by
    have hset : ∀ z : E, z ∈ LinearMap.ker φ ↔ z ∈ ({0, 1} : Finset E) := by
      intro z; simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases mul_eq_zero.mp (show z * (z + 1) = 0 by
          have : z * (z + 1) = z ^ 2 + z := by ring
          rw [this, hz]) with h | h
        · exact Or.inl h
        · right; have := congrArg (· + 1) h
          rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this
      · rintro (rfl | rfl) <;> simp [charTwo_add_self]
    rw [Fintype.card_of_subtype ({0, 1} : Finset E) (fun z => (hset z).symm), Finset.card_pair zero_ne_one]
  have hT_card : Fintype.card T = 2 ^ (j - 1) := by
    have hprod : Fintype.card E = Fintype.card (LinearMap.ker φ) * Fintype.card T := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ),
          Nat.card_congr (LinearMap.quotKerEquivRange φ).toEquiv, mul_comm]
    rw [hcardE, hker_card, show 2 ^ j = Q from rfl, hQ_even] at hprod; omega
  have hT_cover : ∀ x : E, x ∉ T → x + 1 ∈ T := by
    let S0 : Finset E := Finset.univ.filter (· ∈ T)
    let S1 : Finset E := S0.image (· + 1)
    have hS0 : S0.card = 2 ^ (j - 1) := by rw [← hT_card, Fintype.card_subtype]
    have hS1 : S1.card = 2 ^ (j - 1) := by
      rw [Finset.card_image_of_injective _ (add_left_injective 1), hS0]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rcases Finset.mem_image.mp hx1 with ⟨t, ht, rfl⟩
      have h1 : (t + 1) + t ∈ T := T.add_mem (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp ht).2
      have h2 : (t + 1) + t = 1 := by
        have : t + 1 + t = 1 + (t + t) := by ring
        rw [this, charTwo_add_self, add_zero]
      exact h1_not_T (h2 ▸ h1)
    have hunion : S0 ∪ S1 = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hS0, hS1, hcardE, show 2 ^ j = Q from rfl, hQ_even]; ring
    intro x hx
    rcases Finset.mem_union.mp (show x ∈ S0 ∪ S1 by rw [hunion]; exact Finset.mem_univ _) with h0 | h1
    · exact (hx (Finset.mem_filter.mp h0).2).elim
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      rw [add_assoc, charTwo_add_self, add_zero]; exact (Finset.mem_filter.mp ht).2
  let τ : E →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun x => if x ∈ T then 0 else 1
    map_add' := fun x y => by
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · simp [hx, hy, T.add_mem hx hy]
      · have hxy : x + y ∉ T := fun h => hy (by
          have : x + (x + y) = y := by rw [← add_assoc, charTwo_add_self, zero_add]
          exact this ▸ T.add_mem hx h)
        simp [hx, hy, hxy]
      · have hxy : x + y ∉ T := fun h => hx (by
          have : (x + y) + y = x := by rw [add_assoc, charTwo_add_self, add_zero]
          exact this ▸ T.add_mem h hy)
        simp [hx, hy, hxy]
      · have hxy : x + y ∈ T := by
          have : (x + 1) + (y + 1) = x + y := by
            have h' : x + 1 + (y + 1) = x + y + (1 + 1) := by ring
            rw [h', charTwo_add_self, add_zero]
          exact this ▸ T.add_mem (hT_cover x hx) (hT_cover y hy)
        simp [hx, hy, hxy]; decide
    map_smul' := fun c x => by rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl <;> simp [T.zero_mem]
  }
  have hτ_zero_iff : ∀ x : E, τ x = 0 ↔ x ∈ T := fun x => by
    simp only [τ, LinearMap.coe_mk, AddHom.coe_mk]; by_cases hx : x ∈ T <;> simp [hx]
  have hτ1 : τ 1 = 1 := by simp [τ, h1_not_T]
  -- Image identity (4)
  have himg_eq : ∀ u v : E, u ≠ v →
      ∀ e : E, (∃ p : E × E, fiberOf p = v ∧ L u p = e) ↔ τ ((u + v)⁻¹ ^ 3 * e) = 1 := by
    intro u v huv e
    set c := u + v
    have hc0 : c ≠ 0 := fun h => huv (by
      have := congrArg (· + v) h; rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this)
    have hc3_0 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc0
    constructor
    · rintro ⟨⟨x, y⟩, hf, hu⟩
      have hv : L v (x, y) = 0 := (hfiber_spec (x, y) v).mpr hf.symm
      have hy : y = (x + v) ^ 3 + x ^ 3 := by
        have h1 := congrArg (· + x ^ 3) ((hL_zero_iff v x y).mp hv)
        have h2 : x ^ 3 + y + x ^ 3 = y + (x ^ 3 + x ^ 3) := by ring
        rw [h2, charTwo_add_self, add_zero] at h1; exact h1.symm
      let z : E := c⁻¹ * (x + v)
      have hxv : x + v = c * z := by simp [z, ← mul_assoc, mul_inv_cancel₀ hc0]
      have hxu : x + u = c * (z + 1) := by
        calc x + u = (x + v) + (u + v) := by
              have : x + v + (u + v) = x + u + (v + v) := by ring
              rw [this, charTwo_add_self, add_zero]
          _ = c * (z + 1) := by rw [hxv]; ring
      have he : e = c ^ 3 * (1 + (z ^ 2 + z)) := by
        rw [← hu]; simp only [L, hy]
        have h1 : (x + v) ^ 3 + x ^ 3 + (x + u) ^ 3 + x ^ 3 = (x + v) ^ 3 + (x + u) ^ 3 := by
          have : (x + v) ^ 3 + x ^ 3 + (x + u) ^ 3 + x ^ 3 =
              (x + v) ^ 3 + (x + u) ^ 3 + (x ^ 3 + x ^ 3) := by ring
          rw [this, charTwo_add_self, add_zero]
        rw [h1, hxv, hxu, mul_pow c z 3, mul_pow c (z + 1) 3, charTwo_add_cube z 1]
        have h2 : (u + v) ^ 3 * z ^ 3 + (u + v) ^ 3 * (z ^ 3 + z ^ 2 * 1 + z * 1 ^ 2 + 1 ^ 3) =
            (u + v) ^ 3 * (1 + (z ^ 2 + z)) + ((u + v) ^ 3 * z ^ 3 + (u + v) ^ 3 * z ^ 3) := by ring
        rw [h2, charTwo_add_self, add_zero]
      rw [he, ← mul_assoc, inv_pow, inv_mul_cancel₀ hc3_0, one_mul, map_add, hτ1,
          show τ (z ^ 2 + z) = 0 from (hτ_zero_iff _).mpr ⟨z, rfl⟩, add_zero]
    · intro hτe
      rcases hT_cover _ (fun h => zero_ne_one ((hτ_zero_iff _).mpr h |>.symm.trans hτe)) with ⟨z, hz⟩
      let x : E := c * z + v
      let y : E := (x + v) ^ 3 + x ^ 3
      refine ⟨(x, y), ?_, ?_⟩
      · exact ((hfiber_spec (x, y) v).mp ((hL_zero_iff v x y).mpr (by
          have : x ^ 3 + y = (x + v) ^ 3 + (x ^ 3 + x ^ 3) := by simp only [y]; ring
          rw [this, charTwo_add_self, add_zero]))).symm
      · have hxv : x + v = c * z := by simp only [x]; rw [add_assoc, charTwo_add_self, add_zero]
        have hxu : x + u = c * (z + 1) := by
          calc x + u = (x + v) + (u + v) := by
                have : x + v + (u + v) = x + u + (v + v) := by ring
                rw [this, charTwo_add_self, add_zero]
            _ = c * (z + 1) := by rw [hxv]; ring
        simp only [L, y]
        have h1 : (x + v) ^ 3 + x ^ 3 + (x + u) ^ 3 + x ^ 3 = (x + v) ^ 3 + (x + u) ^ 3 := by
          have : (x + v) ^ 3 + x ^ 3 + (x + u) ^ 3 + x ^ 3 =
              (x + v) ^ 3 + (x + u) ^ 3 + (x ^ 3 + x ^ 3) := by ring
          rw [this, charTwo_add_self, add_zero]
        rw [h1, hxv, hxu, mul_pow c z 3, mul_pow c (z + 1) 3, charTwo_add_cube z 1]
        have h2 : (u + v) ^ 3 * z ^ 3 + (u + v) ^ 3 * (z ^ 3 + z ^ 2 * 1 + z * 1 ^ 2 + 1 ^ 3) =
            (u + v) ^ 3 * ((z ^ 2 + z) + 1) + ((u + v) ^ 3 * z ^ 3 + (u + v) ^ 3 * z ^ 3) := by ring
        rw [h2, charTwo_add_self, add_zero, show z ^ 2 + z = c⁻¹ ^ 3 * e + 1 from hz,
            add_assoc, charTwo_add_self, add_zero, ← mul_assoc, inv_pow, mul_inv_cancel₀ hc3_0, one_mul]
  -- Distinct directions
  have hstab_one : ∀ a : E, a ≠ 0 → (∀ t ∈ T, a * t ∈ T) → a = 1 := by
    intro a ha0 hstab
    let Tne : Finset E := Finset.univ.filter (fun t => t ∈ T ∧ t ≠ 0)
    have hTne_card : Tne.card = 2 ^ (j - 1) - 1 := by
      have : Tne = (Finset.univ.filter (· ∈ T)).erase 0 := by ext t; simp [Tne, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.zero_mem⟩)]
      have hc : (Finset.univ.filter (· ∈ T)).card = 2 ^ (j - 1) := by
        rw [← hT_card, Fintype.card_subtype]
      rw [hc]
    have himg : Tne.image (a * ·) = Tne := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rcases (Finset.mem_filter.mp ht).2 with ⟨htT, ht0⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstab t htT, mul_ne_zero ha0 ht0⟩
      · rw [Finset.card_image_of_injective _ (mul_right_injective₀ ha0)]
    have hprod : ∏ t ∈ Tne, (a * t) = ∏ t ∈ Tne, t := by
      have hi := Finset.prod_image (s := Tne) (g := fun t => a * t) (f := id)
        (fun x _ y _ h => mul_right_injective₀ ha0 h)
      simpa [himg] using hi.symm
    rw [Finset.prod_mul_distrib, Finset.prod_const, hTne_card] at hprod
    have hpow1 : a ^ (2 ^ (j - 1) - 1) = 1 :=
      mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun t ht => ((Finset.mem_filter.mp ht).2 : t ∈ T ∧ t ≠ 0).2) (by simpa using hprod)
    have hfermat : a ^ (2 ^ j - 1) = 1 := by rw [← hcardE]; exact FiniteField.pow_card_sub_one_eq_one a ha0
    have hexp : 2 ^ j - 1 = 2 * (2 ^ (j - 1) - 1) + 1 := by
      have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow; omega
    rw [hexp, pow_succ, mul_comm 2 _, pow_mul, hpow1, one_pow, one_mul] at hfermat
    exact hfermat
  let dirFunc : E → (E →ₗ[ZMod 2] ZMod 2) := fun c => {
    toFun := fun e => τ (c⁻¹ ^ 3 * e)
    map_add' := fun x y => by rw [mul_add, map_add]
    map_smul' := fun r x => by
      rw [RingHom.id_apply, Algebra.smul_def, ← mul_assoc, mul_comm (c⁻¹ ^ 3) (algebraMap (ZMod 2) E r),
        mul_assoc, ← Algebra.smul_def, map_smul]
  }
  have hdir_inj : ∀ c₁ c₂ : E, c₁ ≠ 0 → c₂ ≠ 0 → dirFunc c₁ = dirFunc c₂ → c₁ = c₂ := by
    intro c₁ c₂ hc1 hc2 heq
    have hstab : ∀ t ∈ T, (c₂⁻¹ ^ 3 * c₁ ^ 3) * t ∈ T := by
      intro t ht
      have h0 : τ (c₁⁻¹ ^ 3 * (c₁ ^ 3 * t)) = 0 := by
        rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hc1), one_mul]
        exact (hτ_zero_iff t).mpr ht
      have h1 : τ (c₂⁻¹ ^ 3 * (c₁ ^ 3 * t)) = 0 := by
        have h_eq : τ (c₁⁻¹ ^ 3 * (c₁ ^ 3 * t)) = τ (c₂⁻¹ ^ 3 * (c₁ ^ 3 * t)) := congrArg (fun f => f (c₁ ^ 3 * t)) heq; rw [h0] at h_eq; exact h_eq.symm
      rw [← mul_assoc] at h1; exact (hτ_zero_iff _).mp h1
    have hone := hstab_one _ (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hc2)) (pow_ne_zero 3 hc1)) hstab
    exact hcube_inj (by
      calc c₁ ^ 3 = c₂ ^ 3 * (c₂⁻¹ ^ 3 * c₁ ^ 3) := by
            rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hc2), one_mul]
        _ = c₂ ^ 3 := by rw [hone, mul_one])
  -- Helper: L u p + L w p always satisfies dirFunc (u + w) = 1
  have hlam_sum : ∀ u w : E, u ≠ w → ∀ p : E × E,
      dirFunc (u + w) (L u p) + dirFunc (u + w) (L w p) = 1 := by
    intro u w huw ⟨x, y⟩
    rw [← map_add]
    have hadd : L u (x, y) + L w (x, y) = L u (x, (x + w) ^ 3 + x ^ 3) := by
      simp only [L]
      have : y + (x + u) ^ 3 + x ^ 3 + (y + (x + w) ^ 3 + x ^ 3) =
          (x + w) ^ 3 + x ^ 3 + (x + u) ^ 3 + x ^ 3 + (y + y) := by ring
      rw [this, charTwo_add_self y, add_zero]
    rw [hadd]
    exact (himg_eq u w huw _).mp ⟨(x, (x + w) ^ 3 + x ^ 3),
      ((hfiber_spec _ w).mp ((hL_zero_iff w _ _).mpr (by
        have : x ^ 3 + ((x + w) ^ 3 + x ^ 3) = (x + w) ^ 3 + (x ^ 3 + x ^ 3) := by ring
        rw [this, charTwo_add_self, add_zero]))).symm, rfl⟩
  -- Group fibers E into singles and pairs indexed by U
  have hgroup : ∃ grp : E → U, ∀ u : U,
      1 ≤ (Finset.univ.filter (fun e => grp e = u)).card ∧
      (Finset.univ.filter (fun e => grp e = u)).card ≤ 2 := by
    set nU := Fintype.card U
    let eE := Fintype.equivFin E
    let eU := Fintype.equivFin U
    let assign : Fin Q → Fin nU := fun i =>
      if hi : i.1 < nU then ⟨i.1, hi⟩ else ⟨i.1 - nU, by omega⟩
    let grp : E → U := fun e => eU.symm (assign (Fin.cast hcardE (eE e)))
    refine ⟨grp, fun u => ?_⟩
    let iu := eU u
    have hbij : (Finset.univ.filter (fun e : E => grp e = u)).card =
        (Finset.univ.filter (fun i : Fin Q => assign i = iu)).card := by
      apply Finset.card_bij (fun e _ => Fin.cast hcardE (eE e))
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have := congrArg eU he; simpa [grp] using this
      · intro _ _ _ _ h; exact eE.injective (Fin.ext (Fin.mk.inj h))
      · intro i hi; refine ⟨eE.symm (Fin.cast hcardE.symm i), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simp [grp, hi, iu]
    rw [hbij]
    constructor
    · refine Finset.card_pos.mpr ⟨⟨iu.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change (if hi : iu.1 < nU then ⟨iu.1, hi⟩ else _) = iu
      rw [dif_pos iu.2]
    · have hle : (Finset.univ.filter (fun i : Fin Q => assign i = iu)).card ≤
          ((Finset.univ.filter (fun i : Fin Q => i.1 = iu.1)) ∪
           (Finset.univ.filter (fun i : Fin Q => i.1 = iu.1 + nU))).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : i.1 < nU
        · simp only [dif_pos h] at hi; exact Or.inl (congrArg Fin.val hi)
        · simp only [dif_neg h] at hi; right; have hv : i.1 - nU = iu.1 := Fin.mk.inj hi; omega
      have hc1 : (Finset.univ.filter (fun i : Fin Q => i.1 = iu.1)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => Fin.ext
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hc2 : (Finset.univ.filter (fun i : Fin Q => i.1 = iu.1 + nU)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => Fin.ext
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      exact hle.trans ((Finset.card_union_le _ _).trans (by omega))
  rcases hgroup with ⟨grp, hgrp⟩
  let outV : E × E → U := fun p => grp (fiberOf p)
  -- Greedy blocking set D ⊆ (E × E) \ {0} of size ≤ 48 * j
  have hblock : ∃ D : List (E × E), D.length ≤ 48 * j ∧
      ∀ (f₁ f₂ f₃ : (E × E) →ₗ[ZMod 2] ZMod 2) (c₁ c₂ c₃ : ZMod 2),
        (∃ p : E × E, f₁ p = c₁ ∧ f₂ p = c₂ ∧ f₃ p = c₃) →
        (∃ p ∈ D, f₁ p = c₁ ∧ f₂ p = c₂ ∧ f₃ p = c₃) ∨ (f₁ 0 = c₁ ∧ f₂ 0 = c₂ ∧ f₃ 0 = c₃) := by
    let Code := (E × E × ZMod 2) × (E × E × ZMod 2) × (E × E × ZMod 2)
    let toLin : E × E → (E × E →ₗ[ZMod 2] ZMod 2) := fun ⟨a, b⟩ => {
      toFun := fun ⟨x, y⟩ => τ (a * x) + τ (b * y)
      map_add' := fun ⟨x1, y1⟩ ⟨x2, y2⟩ => by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring
      map_smul' := fun r ⟨x, y⟩ => by
        change τ (a * (r • x)) + τ (b * (r • y)) = r • (τ (a * x) + τ (b * y))
        rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_add]
    }
    let inSet : Code → E × E → Prop := fun ⟨t1, t2, t3⟩ p =>
      toLin (t1.1, t1.2.1) p = t1.2.2 ∧
      toLin (t2.1, t2.2.1) p = t2.2.2 ∧
      toLin (t3.1, t3.2.1) p = t3.2.2
    have hden : ∀ t : Code, (Finset.univ.filter (inSet t)).Nonempty →
        Fintype.card (E × E) ≤ 8 * (Finset.univ.filter (inSet t)).card := by
      rintro ⟨t1, t2, t3⟩ ⟨p, hp⟩
      exact three_aff_card_ge _ _ _ _ _ _ ⟨p, (Finset.mem_filter.mp hp).2⟩
    let 𝒜₀ : Finset Code := Finset.univ.filter (fun t => (Finset.univ.filter (inSet t)).Nonempty)
    have hcard_code : 𝒜₀.card ≤ 2 ^ (6 * j + 3) := by
      calc 𝒜₀.card ≤ Fintype.card Code := Finset.card_le_univ _
        _ = 2 ^ j * (2 ^ j * 2) * (2 ^ j * (2 ^ j * 2) * (2 ^ j * (2 ^ j * 2))) := by
            simp only [Code, Fintype.card_prod, hcardE, ZMod.card]
        _ = 2 ^ (6 * j + 3) := by ring_nf
    have hnum_lt : 7 ^ (48 * j) * 2 ^ (6 * j + 3) < 8 ^ (48 * j) := by
      have h6 : 2 * 7 ^ 6 < 8 ^ 6 := by decide
      have hpow : (2 * 7 ^ 6) ^ (8 * j) < (8 ^ 6) ^ (8 * j) :=
        Nat.pow_lt_pow_left h6 (by omega)
      have h1 : 2 ^ (6 * j + 3) ≤ 2 ^ (8 * j) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 7 ^ (48 * j) * 2 ^ (6 * j + 3)
          ≤ 2 ^ (8 * j) * 7 ^ (48 * j) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
        _ = (2 * 7 ^ 6) ^ (8 * j) := by rw [mul_pow, ← pow_mul]; ring_nf
        _ < (8 ^ 6) ^ (8 * j) := hpow
        _ = 8 ^ (48 * j) := by rw [← pow_mul]; ring_nf
    have hlt_cover : 7 ^ (48 * j) * 𝒜₀.card < 8 ^ (48 * j) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcard_code) hnum_lt
    rcases greedy_blocking_cover inSet hden (48 * j) 𝒜₀ (fun _ ht => (Finset.mem_filter.mp ht).2) hlt_cover
      with ⟨D, hDlen, hrem_zero⟩
    have hrepr_pair : ∀ f : (E × E) →ₗ[ZMod 2] ZMod 2, ∃ a b : E, ∀ p : E × E, f p = toLin (a, b) p := by
      intro f
      rcases dual_repr_GF2 τ hτ1 (f.comp (LinearMap.inl (ZMod 2) E E)) with ⟨a, ha⟩
      rcases dual_repr_GF2 τ hτ1 (f.comp (LinearMap.inr (ZMod 2) E E)) with ⟨b, hb⟩
      refine ⟨a, b, fun ⟨x, y⟩ => ?_⟩
      have : (x, y) = (x, 0) + (0, y) := by simp
      rw [this, map_add]
      simpa [toLin] using congrArg₂ (· + ·) (ha x) (hb y)
    refine ⟨D.filter (· ≠ 0), (List.length_filter_le _ _).trans hDlen, ?_⟩
    intro f₁ f₂ f₃ c₁ c₂ c₃ hne
    by_cases h0 : f₁ 0 = c₁ ∧ f₂ 0 = c₂ ∧ f₃ 0 = c₃
    · exact Or.inr h0
    · left
      rcases hrepr_pair f₁ with ⟨a₁, b₁, hf₁⟩
      rcases hrepr_pair f₂ with ⟨a₂, b₂, hf₂⟩
      rcases hrepr_pair f₃ with ⟨a₃, b₃, hf₃⟩
      let t : Code := ((a₁, b₁, c₁), (a₂, b₂, c₂), (a₃, b₃, c₃))
      have ht_mem : t ∈ 𝒜₀ := by
        rcases hne with ⟨p, hp1, hp2, hp3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, show inSet t p from ⟨by rw [← hf₁]; exact hp1, by rw [← hf₂]; exact hp2, by rw [← hf₃]; exact hp3⟩⟩⟩⟩
      have hhit : ∃ p ∈ D, inSet t p := by
        by_contra hno; push Not at hno
        have : t ∈ 𝒜₀.filter (fun t => ∀ p ∈ D, ¬ inSet t p) :=
          Finset.mem_filter.mpr ⟨ht_mem, hno⟩
        exact absurd (hrem_zero t ht_mem) (by push Not; exact hno)
      rcases hhit with ⟨p, hpD, hp1, hp2, hp3⟩
      have hp0 : p ≠ 0 := fun h => by
        subst h; exact h0 ⟨by simpa [hf₁] using hp1, by simpa [hf₂] using hp2, by simpa [hf₃] using hp3⟩
      exact ⟨p, List.mem_filter.mpr ⟨hpD, decide_eq_true hp0⟩,
        by simpa [hf₁] using hp1, by simpa [hf₂] using hp2, by simpa [hf₃] using hp3⟩
  rcases hblock with ⟨D, hDlen, hDhit⟩
  -- Span property: for any f₁, f₂, D ∩ (ker f₁ ⊓ ker f₂) spans ker f₁ ⊓ ker f₂
  have hspan_dir : ∀ (f₁ f₂ : (E × E) →ₗ[ZMod 2] ZMod 2),
      Submodule.span (ZMod 2) {d : E × E | d ∈ D ∧ f₁ d = 0 ∧ f₂ d = 0} =
        LinearMap.ker f₁ ⊓ LinearMap.ker f₂ := by
    intro f₁ f₂
    apply le_antisymm
    · rw [Submodule.span_le]; rintro d ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · intro w hw
      let Usub := Submodule.span (ZMod 2) {d : E × E | d ∈ D ∧ f₁ d = 0 ∧ f₂ d = 0}
      by_contra hnw
      rcases Submodule.exists_isCompl Usub with ⟨Wcomp, hcomp⟩
      let projW : (E × E) →ₗ[ZMod 2] Wcomp := Submodule.linearProjOfIsCompl Wcomp Usub hcomp.symm
      have hproj_iff : ∀ z : E × E, projW z = 0 ↔ z ∈ Usub := fun z => by
        constructor
        · intro hz
          have hmem : z ∈ Wcomp ⊔ Usub := by rw [hcomp.symm.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
          have ha0 : a = 0 := by
            have hpa : projW a = ⟨a, ha⟩ := Submodule.linearProjOfIsCompl_apply_left hcomp.symm ⟨a, ha⟩
            have hpb : projW b = 0 := Submodule.linearProjOfIsCompl_apply_right hcomp.symm ⟨b, hb⟩
            rw [map_add, hpa, hpb, add_zero] at hz
            exact congrArg Subtype.val hz
          simpa [ha0] using hb
        · intro hz; exact Submodule.linearProjOfIsCompl_apply_right hcomp.symm ⟨z, hz⟩
      have hpw_ne : projW w ≠ 0 := fun h0 => hnw ((hproj_iff w).mp h0)
      rcases Module.Basis.ofVectorSpace (ZMod 2) Wcomp |> fun bw => by
        have hnz : ∃ i, bw.repr (projW w) i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hpw_ne (bw.repr.injective (by ext i; simpa using hall i))
        exact hnz with ⟨i0, hi0⟩
      let bw := Module.Basis.ofVectorSpace (ZMod 2) Wcomp
      let f₃ : (E × E) →ₗ[ZMod 2] ZMod 2 := (bw.coord i0).comp projW
      have hf3w : f₃ w ≠ 0 := hi0
      have hf3_1 : f₃ w = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (f₃ w)).resolve_left hf3w
      rcases hDhit f₁ f₂ f₃ 0 0 1 ⟨w, hw.1, hw.2, hf3_1⟩ with ⟨d, hdD, h1, h2, h3⟩ | ⟨_, _, h30⟩
      · have hdU : d ∈ Usub := Submodule.subset_span ⟨hdD, h1, h2⟩
        have h0 : projW d = 0 := (hproj_iff d).mpr hdU
        have : f₃ d = 0 := by simp [f₃, h0]
        rw [this] at h3; exact zero_ne_one h3
      · simp at h30
  let k := 2 * D.length
  let sumVec : (Fin k → Bool) → E × E := fun x =>
    ∑ i : Fin k, if x i then D.get ⟨i.1 / 2, by omega⟩ else 0
  let out : (Fin k → Bool) → U := fun x => outV (sumVec x)
  have hk_pos : 1 ≤ k := by
    have hspan_top : Submodule.span (ZMod 2) {d : E × E | d ∈ D} = ⊤ := by
      have := hspan_dir 0 0; simpa using this
    have hDne : D ≠ [] := by
      intro hnil
      have h0 : (⊤ : Submodule (ZMod 2) (E × E)) = ⊥ := by simpa [hnil] using hspan_top.symm
      have h10 : ((1 : E), (0 : E)) ∈ (⊥ : Submodule (ZMod 2) (E × E)) := by rw [← h0]; trivial
      exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot (ZMod 2)).mp h10))
    have : 1 ≤ D.length := List.length_pos_iff.mpr hDne
    omega
  refine ⟨k, hk_pos, by omega, out, ?_, ?_⟩
  -- Property 1: every letter occurs even after fixing one bit
  · intro i₀ b u
    rcases Finset.card_pos.mp (by have := (hgrp u).1; omega : 0 < (Finset.univ.filter (fun e => grp e = u)).card)
      with ⟨eu, heu⟩
    rcases hfiber_ne eu with ⟨p, hp⟩
    let baseX : Fin k → Bool := fun i => if i = i₀ then b else false
    have hspan_top : Submodule.span (ZMod 2) {d : E × E | d ∈ D} = ⊤ := by
      have := hspan_dir 0 0; simpa using this
    rcases subset_sum_of_mem_span D (show p - sumVec baseX ∈ Submodule.span (ZMod 2) {d | d ∈ D} by
      rw [hspan_top]; trivial) with ⟨pick, hpick⟩
    let spareBit : Fin D.length → Fin k := fun j =>
      if i₀.1 = 2 * j.1 then ⟨2 * j.1 + 1, by omega⟩ else ⟨2 * j.1, by omega⟩
    have hspare_ne : ∀ j, spareBit j ≠ i₀ := fun j heq => by
      simp only [spareBit] at heq
      by_cases h : i₀.1 = 2 * j.1
      · simp only [if_pos h] at heq; have hv : 2 * j.1 + 1 = i₀.1 := Fin.mk.inj heq; omega
      · simp only [if_neg h] at heq; exact h (congrArg Fin.val heq).symm
    have hspare_div : ∀ j : Fin D.length, (spareBit j).1 / 2 = j.1 := fun j => by
      simp only [spareBit]; by_cases h : i₀.1 = 2 * j.1 <;> simp [h]; omega
    have hspare_inj : Function.Injective spareBit := fun j₁ j₂ h =>
      Fin.ext (by have := congrArg (fun x : Fin k => x.1 / 2) h; simpa [hspare_div] using this)
    let x : Fin k → Bool := fun i =>
      if h : ∃ j : Fin D.length, spareBit j = i then pick (Classical.choose h) else baseX i
    have hx_i₀ : x i₀ = b := by
      have hnot : ¬ ∃ j, spareBit j = i₀ := fun ⟨j, hj⟩ => hspare_ne j hj
      simp [x, hnot, baseX]
    have hsum_x : sumVec x = p := by
      have hdiff : sumVec x - sumVec baseX = ∑ j : Fin D.length, if pick j then D.get j else 0 := by
        have h1 : sumVec x - sumVec baseX = ∑ i : Fin k,
            (if h : ∃ j : Fin D.length, spareBit j = i then
              (if pick (Classical.choose h) then D.get ⟨i.1 / 2, by omega⟩ else 0) else 0) := by
          dsimp only [sumVec]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          by_cases h : ∃ j, spareBit j = i
          · rcases h with ⟨j, rfl⟩
            have hne := hspare_ne j
            simp [x, show ∃ j', spareBit j' = spareBit j from ⟨j, rfl⟩, baseX, hne]
          · simp [x, h]
        rw [h1]
        have himg : Finset.univ.filter (fun i : Fin k => ∃ j : Fin D.length, spareBit j = i) =
            Finset.univ.image spareBit := by ext i; simp
        calc ∑ i : Fin k, (if h : ∃ j : Fin D.length, spareBit j = i then (if pick (Classical.choose h) then D.get ⟨i.1 / 2, by omega⟩ else 0) else 0)
            = ∑ i ∈ Finset.univ.filter (fun i : Fin k => ∃ j : Fin D.length, spareBit j = i),
              (if h : ∃ j, spareBit j = i then (if pick (Classical.choose h) then D.get ⟨i.1 / 2, by omega⟩ else 0) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : ∃ j, spareBit j = i <;> simp [h]
          _ = ∑ i ∈ Finset.univ.image spareBit, _ := by rw [himg]
          _ = ∑ j : Fin D.length, _ := Finset.sum_image (fun a _ b _ h => hspare_inj h)
          _ = ∑ j : Fin D.length, if pick j then D.get j else 0 := Finset.sum_congr rfl fun j _ => by
              have hex : ∃ j', spareBit j' = spareBit j := ⟨j, rfl⟩
              have hch : Classical.choose hex = j := hspare_inj (Classical.choose_spec hex)
              simp only [dif_pos hex, hch]; congr 1; congr 1; exact Fin.ext (hspare_div j)
      rw [hpick] at hdiff
      have := congrArg (· + sumVec baseX) hdiff; rw [sub_add_cancel, sub_add_cancel] at this; exact this
    exact ⟨x, hx_i₀, by simp [out, outV, hsum_x, hp, (Finset.mem_filter.mp heu).2]⟩
  -- Property 2: box cover with prescribed private points
  · intro a b hab
    let Sa : Finset E := Finset.univ.filter (fun e => grp e = a)
    have hSa := hgrp a
    have hSb := Finset.card_pos.mp (by have := (hgrp b).1; omega : 0 < (Finset.univ.filter (fun e => grp e = b)).card)
    rcases hSb with ⟨v, hv⟩
    have hgv : grp v = b := (Finset.mem_filter.mp hv).2
    have hv_not_a : v ∉ Sa := fun h => hab ((Finset.mem_filter.mp h).2.symm.trans hgv)
    by_cases hsingle : Sa.card = 1
    · rcases Finset.card_eq_one.mp hsingle with ⟨u, hSu⟩
      have hgu : grp u = a := (Finset.mem_filter.mp (by change u ∈ Sa; rw [hSu]; exact Finset.mem_singleton_self u : u ∈ Finset.univ.filter (fun e => grp e = a))).2
      have huv : u ≠ v := fun h => hab (hgu.symm.trans (h ▸ hgv))
      let μ := dirFunc (u + v)
      have he0 : ∃ e₀ ∈ (⊤ : Submodule (ZMod 2) E), μ e₀ = 1 := by
        rcases (himg_eq u v huv ((u + v) ^ 3)).mpr (by
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 (fun h => huv (by
            have := congrArg (· + v) h; rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this))),
            hτ1]) with ⟨_, _, _⟩
        refine ⟨(u + v) ^ 3, trivial, ?_⟩
        simp only [μ, dirFunc, LinearMap.coe_mk, AddHom.coe_mk]
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 (fun h => huv (by
          have := congrArg (· + v) h; rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this))),
          hτ1]
      rcases dual_basis_on_slice ⊤ μ he0 with ⟨r, B, c, hB, hcB, hsep⟩
      have hpriv_ex : ∀ s : Fin r, ∃ p : E × E, fiberOf p = v ∧ L u p = B s :=
        fun s => (himg_eq u v huv (B s)).mpr (hB s).2
      choose priv hpriv_f hpriv_L using hpriv_ex
      let flats : Fin r → Flat2 (E × E) := fun s =>
        { f₁ := 0, c₁ := 0, f₂ := (c s).comp (linL u), c₂ := 1 + c s (u ^ 3) }
      have hmem_flat : ∀ s p, (flats s).mem p ↔ c s (L u p) = 1 := fun s p => by
        simp only [flats, Flat2.mem, LinearMap.zero_apply, true_and, LinearMap.comp_apply, hL_eq, map_add]
        constructor
        · intro h; rw [h]; have : 1 + c s (u ^ 3) + c s (u ^ 3) = 1 + (c s (u ^ 3) + c s (u ^ 3)) := by ring
          rw [this, charTwo_add_self, add_zero]
        · intro h
          have h1 := congrArg (· + c s (u ^ 3)) h
          have h2 : c s (linL u p) + c s (u ^ 3) + c s (u ^ 3) =
              c s (linL u p) + (c s (u ^ 3) + c s (u ^ 3)) := by ring
          rw [h2, charTwo_add_self, add_zero] at h1; exact h1
      exact boxes_from_flats outV D hspan_dir a b r flats priv
        (fun p => by
          have hne_iff : outV p ≠ a ↔ L u p ≠ 0 := by
            constructor
            · intro hna h0
              exact hna (by
                have hf : fiberOf p = u := ((hfiber_spec p u).mp h0).symm
                simp [outV, hf, hgu])
            · intro hL0 hout
              have : fiberOf p ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩
              rw [hSu, Finset.mem_singleton] at this
              exact hL0 ((hfiber_spec p u).mpr this.symm)
          rw [hne_iff]
          constructor
          · intro hL0
            have : ¬ ∀ s, c s (L u p) = 0 := fun h => hL0 ((hsep (L u p) trivial).mpr h)
            push Not at this
            rcases this with ⟨s, hs⟩
            exact ⟨s, (hmem_flat s p).mpr (((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c s (L u p))).resolve_left hs)⟩
          · rintro ⟨s, hs⟩ hL0
            have := (hmem_flat s p).mp hs; rw [hL0, map_zero] at this; exact zero_ne_one this)
        (fun s => by simp [outV, hpriv_f s, hgv])
        (fun s => (hmem_flat s (priv s)).mpr (by rw [hpriv_L s, hcB s s, if_pos rfl]))
        (fun s s' hs' => by
          have := (hmem_flat s' (priv s)).mp hs'
          rw [hpriv_L s, hcB s' s] at this
          by_contra hne; simp [hne] at this)
    · have hpair : Sa.card = 2 := by have h1 : 1 ≤ Sa.card := hSa.1; have h2 : Sa.card ≤ 2 := hSa.2; omega
      rcases Finset.card_eq_two.mp hpair with ⟨u, w, huw, hSu⟩
      have hgu : grp u = a := (Finset.mem_filter.mp (by change u ∈ Sa; rw [hSu]; exact Finset.mem_insert_self u {w} : u ∈ Finset.univ.filter (fun e => grp e = a))).2
      have hgw : grp w = a := (Finset.mem_filter.mp (by change w ∈ Sa; rw [hSu]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w) : w ∈ Finset.univ.filter (fun e => grp e = a))).2
      have huv : u ≠ v := fun h => hab (hgu.symm.trans (h ▸ hgv))
      have hwv : w ≠ v := fun h => hab (hgw.symm.trans (h ▸ hgv))
      have hslice_data : ∀ (x y : E), x ≠ y → x ≠ v → y ≠ v →
          ∃ (r : ℕ) (B : Fin r → E) (c : Fin r → (E →ₗ[ZMod 2] ZMod 2)),
            (∀ s, dirFunc (x + y) (B s) = 0 ∧ dirFunc (x + v) (B s) = 1) ∧
            (∀ s t, c s (B t) = if s = t then 1 else 0) ∧
            (∀ e : E, dirFunc (x + y) e = 0 → (e = 0 ↔ ∀ s, c s e = 0)) := by
        intro x y hxy hxv hyv
        let lam := dirFunc (x + y)
        let mu := dirFunc (x + v)
        have hne_fn : mu ≠ lam := fun heq => by
          have hc1 : x + v ≠ 0 := fun h => hxv (by
            have := congrArg (· + v) h; rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this)
          have hc2 : x + y ≠ 0 := fun h => hxy (by
            have := congrArg (· + y) h; rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this)
          have hvy := hdir_inj (x + v) (x + y) hc1 hc2 heq
          have := congrArg (x + ·) hvy
          rw [← add_assoc, charTwo_add_self, zero_add, ← add_assoc, charTwo_add_self, zero_add] at this
          exact hyv this.symm
        have he0 : ∃ e₀ ∈ LinearMap.ker lam, mu e₀ = 1 := by
          have hex : ∃ e, mu e ≠ lam e := by by_contra h; push Not at h; exact hne_fn (LinearMap.ext h)
          rcases hex with ⟨e, he⟩
          have hmu1 : mu ((x + v) ^ 3) = 1 := by
            simp only [mu, dirFunc, LinearMap.coe_mk, AddHom.coe_mk]
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 (fun h => hxv (by
              have := congrArg (· + v) h; rw [add_assoc, charTwo_add_self, add_zero, zero_add] at this; exact this))),
              hτ1]
          by_cases hl : lam e = 0
          · exact ⟨e, hl, ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (mu e)).resolve_left (fun h => he (by rw [h, hl]))⟩
          · have hl1 : lam e = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (lam e)).resolve_left hl
            have hm0 : mu e = 0 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (mu e)).resolve_right (fun h1 => he (by rw [h1, hl1]))
            by_cases hl2 : lam ((x + v) ^ 3) = 0
            · exact ⟨(x + v) ^ 3, hl2, hmu1⟩
            · have hl2_1 : lam ((x + v) ^ 3) = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (lam ((x + v) ^ 3))).resolve_left hl2
              refine ⟨e + (x + v) ^ 3, ?_, ?_⟩
              · show lam (e + (x + v) ^ 3) = 0; rw [map_add, hl1, hl2_1, charTwo_add_self]
              · rw [map_add, hm0, hmu1, zero_add]
        rcases dual_basis_on_slice (LinearMap.ker lam) mu he0 with ⟨r, B, c, hB, hcB, hsep⟩
        exact ⟨r, B, c, hB, hcB, hsep⟩
      rcases hslice_data u w huw huv hwv with ⟨r0, B0, c0, hB0, hc0B, hsep0⟩
      rcases hslice_data w u huw.symm hwv huv with ⟨r1, B1, c1, hB1, hc1B, hsep1⟩
      have hpriv0 : ∀ s : Fin r0, ∃ p : E × E, fiberOf p = v ∧ L u p = B0 s :=
        fun s => (himg_eq u v huv (B0 s)).mpr (hB0 s).2
      have hpriv1 : ∀ s : Fin r1, ∃ p : E × E, fiberOf p = v ∧ L w p = B1 s :=
        fun s => (himg_eq w v hwv (B1 s)).mpr (hB1 s).2
      choose p0 hp0f hp0L using hpriv0
      choose p1 hp1f hp1L using hpriv1
      let lam := dirFunc (u + w)
      have hlam_comm : dirFunc (w + u) = lam := by simp [lam, add_comm]
      let rf := r0 + r1
      let flats : Fin rf → Flat2 (E × E) := fun s =>
        match (finSumFinEquiv (m := r0) (n := r1)).symm s with
        | Sum.inl s0 =>
          { f₁ := lam.comp (linL u), c₁ := lam (u ^ 3),
            f₂ := (c0 s0).comp (linL u), c₂ := 1 + c0 s0 (u ^ 3) }
        | Sum.inr s1 =>
          { f₁ := lam.comp (linL w), c₁ := lam (w ^ 3),
            f₂ := (c1 s1).comp (linL w), c₂ := 1 + c1 s1 (w ^ 3) }
      let priv : Fin rf → E × E := fun s =>
        match (finSumFinEquiv (m := r0) (n := r1)).symm s with
        | Sum.inl s0 => p0 s0
        | Sum.inr s1 => p1 s1
      have hmem0 : ∀ s0 p, (flats (finSumFinEquiv (Sum.inl s0))).mem p ↔
          lam (L u p) = 0 ∧ c0 s0 (L u p) = 1 := fun s0 p => by
        simp only [flats, Equiv.symm_apply_apply, Flat2.mem, LinearMap.comp_apply, hL_eq, map_add]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [h1, charTwo_add_self],
                 by rw [h2, add_assoc, charTwo_add_self, add_zero]⟩
        · rintro ⟨h1, h2⟩
          constructor
          · have := congrArg (· + lam (u ^ 3)) h1
            rwa [add_assoc, charTwo_add_self, add_zero, zero_add] at this
          · have := congrArg (· + c0 s0 (u ^ 3)) h2
            rwa [add_assoc, charTwo_add_self, add_zero] at this
      have hmem1 : ∀ s1 p, (flats (finSumFinEquiv (Sum.inr s1))).mem p ↔
          lam (L w p) = 0 ∧ c1 s1 (L w p) = 1 := fun s1 p => by
        simp only [flats, Equiv.symm_apply_apply, Flat2.mem, LinearMap.comp_apply, hL_eq, map_add]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [h1, charTwo_add_self],
                 by rw [h2, add_assoc, charTwo_add_self, add_zero]⟩
        · rintro ⟨h1, h2⟩
          constructor
          · have := congrArg (· + lam (w ^ 3)) h1
            rwa [add_assoc, charTwo_add_self, add_zero, zero_add] at this
          · have := congrArg (· + c1 s1 (w ^ 3)) h2
            rwa [add_assoc, charTwo_add_self, add_zero] at this
      exact boxes_from_flats outV D hspan_dir a b rf flats priv
        (fun p => by
          have hne_iff : outV p ≠ a ↔ L u p ≠ 0 ∧ L w p ≠ 0 := by
            constructor
            · intro hna; constructor
              · intro h0; exact hna (by simp [outV, ((hfiber_spec p u).mp h0).symm, hgu])
              · intro h0; exact hna (by simp [outV, ((hfiber_spec p w).mp h0).symm, hgw])
            · rintro ⟨hu0, hw0⟩ hout
              have : fiberOf p ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩
              rw [hSu, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h
              · exact hu0 ((hfiber_spec p u).mpr h.symm)
              · exact hw0 ((hfiber_spec p w).mpr h.symm)
          rw [hne_iff]
          have hsum := hlam_sum u w huw p
          constructor
          · rintro ⟨hu0, hw0⟩
            by_cases hl : lam (L u p) = 0
            · have : ¬ ∀ s0, c0 s0 (L u p) = 0 := fun h => hu0 ((hsep0 (L u p) hl).mpr h)
              push Not at this; rcases this with ⟨s0, hs0⟩
              exact ⟨finSumFinEquiv (Sum.inl s0), (hmem0 s0 p).mpr ⟨hl, ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c0 s0 (L u p))).resolve_left hs0⟩⟩
            · have hl1 : lam (L u p) = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (lam (L u p))).resolve_left hl
              have hlw0 : lam (L w p) = 0 := by
                have hsum' : lam (L u p) + lam (L w p) = 1 := hsum
                have := congrArg (1 + ·) hsum'; rw [hl1, ← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, zero_add] at this
                exact this
              have : ¬ ∀ s1, c1 s1 (L w p) = 0 := fun h => hw0 ((hsep1 (L w p) (by rwa [hlam_comm])).mpr h)
              push Not at this; rcases this with ⟨s1, hs1⟩
              exact ⟨finSumFinEquiv (Sum.inr s1), (hmem1 s1 p).mpr ⟨hlw0, ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c1 s1 (L w p))).resolve_left hs1⟩⟩
          · rintro ⟨s, hs⟩
            have hsum' : lam (L u p) + lam (L w p) = 1 := hsum
            rcases hse : (finSumFinEquiv (m := r0) (n := r1)).symm s with s0 | s1
            · have hs' : s = finSumFinEquiv (Sum.inl s0) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
              have hms : (flats (finSumFinEquiv (Sum.inl s0))).mem p := by rwa [← hs']
              rcases (hmem0 s0 p).mp hms with ⟨hl, hc⟩
              exact ⟨fun h0 => by rw [h0, (c0 s0).map_zero] at hc; exact zero_ne_one hc,
                     fun h0 => by rw [h0, lam.map_zero, add_zero, hl] at hsum'; exact zero_ne_one hsum'⟩
            · have hs' : s = finSumFinEquiv (Sum.inr s1) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
              have hms : (flats (finSumFinEquiv (Sum.inr s1))).mem p := by rwa [← hs']
              rcases (hmem1 s1 p).mp hms with ⟨hl, hc⟩
              exact ⟨fun h0 => by rw [h0, lam.map_zero, zero_add, hl] at hsum'; exact zero_ne_one hsum',
                     fun h0 => by rw [h0, (c1 s1).map_zero] at hc; exact zero_ne_one hc⟩)
        (fun s => by
          rcases hse : (finSumFinEquiv (m := r0) (n := r1)).symm s with s0 | s1
          · show grp (fiberOf (priv s)) = b; simp only [priv, hse, hp0f s0, hgv]
          · show grp (fiberOf (priv s)) = b; simp only [priv, hse, hp1f s1, hgv])
        (fun s => by
          rcases hse : (finSumFinEquiv (m := r0) (n := r1)).symm s with s0 | s1
          · have hs' : s = finSumFinEquiv (Sum.inl s0) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
            rw [hs']; refine (hmem0 s0 _).mpr ?_
            have hp : priv (finSumFinEquiv (Sum.inl s0)) = p0 s0 := by simp only [priv, Equiv.symm_apply_apply]
            rw [hp, hp0L s0, hc0B s0 s0, if_pos rfl]
            exact ⟨(hB0 s0).1, rfl⟩
          · have hs' : s = finSumFinEquiv (Sum.inr s1) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
            rw [hs']; refine (hmem1 s1 _).mpr ?_
            have hp : priv (finSumFinEquiv (Sum.inr s1)) = p1 s1 := by simp only [priv, Equiv.symm_apply_apply]
            rw [hp, hp1L s1, hc1B s1 s1, if_pos rfl]
            exact ⟨by rw [← hlam_comm]; exact (hB1 s1).1, rfl⟩)
        (fun s s' hs' => by
          rcases hse : (finSumFinEquiv (m := r0) (n := r1)).symm s with s0 | s1 <;>
          rcases hse' : (finSumFinEquiv (m := r0) (n := r1)).symm s' with s0' | s1'
          · have heq : s = finSumFinEquiv (Sum.inl s0) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
            have heq' : s' = finSumFinEquiv (Sum.inl s0') := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse')
            have hc := ((hmem0 s0' _).mp (by rwa [← heq', ← heq] : (flats (finSumFinEquiv (Sum.inl s0'))).mem (priv (finSumFinEquiv (Sum.inl s0))))).2
            simp only [priv, Equiv.symm_apply_apply, hp0L s0, hc0B s0' s0] at hc
            have : s0' = s0 := by by_contra h; simp [h] at hc
            rw [heq, heq', this]
          · have heq : s = finSumFinEquiv (Sum.inl s0) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
            have heq' : s' = finSumFinEquiv (Sum.inr s1') := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse')
            have hlw := ((hmem1 s1' _).mp (by rwa [← heq', ← heq] : (flats (finSumFinEquiv (Sum.inr s1'))).mem (priv (finSumFinEquiv (Sum.inl s0))))).1
            have hlu : lam (L u (p0 s0)) = 0 := by simp [hp0L s0, (hB0 s0).1, lam]
            have hsum := hlam_sum u w huw (p0 s0)
            simp only [priv, Equiv.symm_apply_apply] at hlw
            rw [hlu, hlw, add_zero] at hsum; exact (zero_ne_one hsum).elim
          · have heq : s = finSumFinEquiv (Sum.inr s1) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
            have heq' : s' = finSumFinEquiv (Sum.inl s0') := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse')
            have hlu := ((hmem0 s0' _).mp (by rwa [← heq', ← heq] : (flats (finSumFinEquiv (Sum.inl s0'))).mem (priv (finSumFinEquiv (Sum.inr s1))))).1
            have hlw : lam (L w (p1 s1)) = 0 := by
              rw [hp1L s1, ← hlam_comm]; exact (hB1 s1).1
            have hsum := hlam_sum u w huw (p1 s1)
            simp only [priv, Equiv.symm_apply_apply] at hlu
            rw [hlu, hlw, add_zero] at hsum; exact (zero_ne_one hsum).elim
          · have heq : s = finSumFinEquiv (Sum.inr s1) := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse)
            have heq' : s' = finSumFinEquiv (Sum.inr s1') := ((finSumFinEquiv (m := r0) (n := r1)).symm_apply_eq.mp hse')
            have hc := ((hmem1 s1' _).mp (by rwa [← heq', ← heq] : (flats (finSumFinEquiv (Sum.inr s1'))).mem (priv (finSumFinEquiv (Sum.inr s1))))).2
            simp only [priv, Equiv.symm_apply_apply, hp1L s1, hc1B s1' s1] at hc
            have : s1' = s1 := by by_contra h; simp [h] at hc
            rw [heq, heq', this])

end Mod_Cover

section Mod_Ext

open SimpleGraph Finset

/-- Helper: color `joinPow R F` + stable set `A` in `R * T - 1` colors when factor `r_drop`
    gets `T - 1` colors and every `a ∈ SA` misses a color in some factor `r`. -/
lemma prop41_assemble {R T m : ℕ} {FV : Type*} {F : SimpleGraph FV}
    (hT2 : 2 ≤ T) (nbr : Fin m → Set (Fin R × FV))
    (r_drop : Fin R) (S : Fin R → Set FV)
    (g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = r_drop then T - 1 else T)))
    (SA : Set (Fin m))
    (hserve : ∀ a ∈ SA, ∃ (r : Fin R) (col : Fin (if r = r_drop then T - 1 else T)),
      ∀ v : FV, ∀ hv : v ∈ S r, (r, v) ∈ nbr a → (g r ⟨v, hv⟩) ≠ col) :
    ((addStable (joinPow R F) nbr).induce
      {p : (Fin R × FV) ⊕ Fin m | match p with | Sum.inl q => q.2 ∈ S q.1 | Sum.inr a => a ∈ SA}).Colorable (R * T - 1) := by
  classical
  let k : Fin R → ℕ := fun r => if r = r_drop then T - 1 else T
  have hsum : ∑ r : Fin R, k r = R * T - 1 := sum_one_sub hT2 r_drop
  choose srvR srvCol hsrv using hserve
  let f : {p : (Fin R × FV) ⊕ Fin m | match p with | Sum.inl q => q.2 ∈ S q.1 | Sum.inr a => a ∈ SA} → Fin (R * T - 1) :=
    fun p => match hp : p.1 with
      | Sum.inl q =>
        ⟨finOff k q.1 + (g q.1 ⟨q.2, by simpa [hp] using p.2⟩).1,
          finOff_lt_one_sub hT2 r_drop q.1 (g q.1 ⟨q.2, by simpa [hp] using p.2⟩).2⟩
      | Sum.inr a =>
        let r := srvR a (by simpa [hp] using p.2)
        let col := srvCol a (by simpa [hp] using p.2)
        ⟨finOff k r + col.1, finOff_lt_one_sub hT2 r_drop r col.2⟩
  refine ⟨⟨f, ?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  cases x with
  | inl q1 =>
    cases y with
    | inl q2 =>
      rcases hxy with hne | hadj
      · exact fun heq => finOff_val_ne k hne (g q1.1 ⟨q1.2, hx⟩).2 (g q2.1 ⟨q2.2, hy⟩).2
          (congrArg Fin.val heq)
      · by_cases hq : q1.1 = q2.1
        · rcases q1 with ⟨i1, u1⟩; rcases q2 with ⟨i2, u2⟩
          dsimp at hq hx hy hadj; subst hq
          intro heq
          exact (g i1).valid (v := ⟨u1, hx⟩) (w := ⟨u2, hy⟩) hadj
            (Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
        · exact fun heq => finOff_val_ne k hq (g q1.1 ⟨q1.2, hx⟩).2 (g q2.1 ⟨q2.2, hy⟩).2
            (congrArg Fin.val heq)
    | inr a2 =>
      intro heq
      have hval : finOff k q1.1 + (g q1.1 ⟨q1.2, hx⟩).1 =
          finOff k (srvR a2 hy) + (srvCol a2 hy).1 := congrArg Fin.val heq
      by_cases hr : q1.1 = srvR a2 hy
      · rcases q1 with ⟨i1, u1⟩; dsimp at hr hval hx hxy; subst hr
        exact hsrv a2 hy u1 hx hxy (Fin.ext (Nat.add_left_cancel hval))
      · exact finOff_val_ne k hr (g q1.1 ⟨q1.2, hx⟩).2 (srvCol a2 hy).2 hval
  | inr a1 =>
    cases y with
    | inl q2 =>
      intro heq
      have hval : finOff k (srvR a1 hx) + (srvCol a1 hx).1 =
          finOff k q2.1 + (g q2.1 ⟨q2.2, hy⟩).1 := congrArg Fin.val heq
      by_cases hr : q2.1 = srvR a1 hx
      · rcases q2 with ⟨i2, u2⟩; dsimp at hr hval hy hxy; subst hr
        exact hsrv a1 hx u2 hy hxy (Fin.ext (Nat.add_left_cancel hval.symm))
      · exact finOff_val_ne k (Ne.symm hr) (srvCol a1 hx).2 (g q2.1 ⟨q2.2, hy⟩).2 hval
    | inr a2 => exact hxy.elim

/-- In `ZMod ℓ` (`ℓ ≥ 1`), any nonempty proper subset `I` has an element `i ∈ I` with `i + 1 ∉ I`. -/
lemma zmod_exists_boundary {ℓ : ℕ} (hℓ : 0 < ℓ) (I : Finset (ZMod ℓ))
    (hne : I.Nonempty) (hlt : I.card < ℓ) : ∃ i ∈ I, i + 1 ∉ I := by
  have : NeZero ℓ := ⟨by omega⟩
  by_contra hall; push Not at hall
  rcases hne with ⟨i₀, hi₀⟩
  have hmem : ∀ n : ℕ, i₀ + (n : ZMod ℓ) ∈ I := by
    intro n; induction n with
    | zero => simpa using hi₀
    | succ n ih =>
      have : i₀ + ((n + 1 : ℕ) : ZMod ℓ) = (i₀ + (n : ZMod ℓ)) + 1 := by push_cast; ring
      rw [this]; exact hall _ ih
  have huniv : I = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]
    simpa [ZMod.natCast_zmod_val] using hmem (x - i₀).val
  rw [huniv, Finset.card_univ, ZMod.card] at hlt
  omega

/-- Proposition 4.1 specialized to `J = joinPow R F` where `F` has the bit property,
    for a target set `X` in factor `r₀` with a `(T - 1)`-coloring serving a transversal. -/
theorem prop41_extension {FV : Type} [Fintype FV] [DecidableEq FV] {F : SimpleGraph FV} {T : ℕ}
    (hF : HasBitProp F T)
    {s₀ b j R : ℕ} (hb : 0 < b) (hj : 3 ≤ j) (hodd : Odd j)
    (hQ_lo : 3 * s₀ * (b + 3) ≤ 2 ^ j) (hR : 1 + 96 * b * j ≤ R) (r₀ : Fin R)
    (req : Fin s₀ → Set FV) (hreq_prop : ∀ L, ∃ y, y ∉ req L)
    (B : Fin b → Finset (Fin s₀)) (hB_ne : ∀ g, (B g).Nonempty)
    (X : Finset FV)
    (hobs : ∀ c : F.Coloring (Fin T), ∃ g : Fin b, ∀ L ∈ B g, ∀ col : Fin T,
      ∃ v, v ∉ req L ∧ c v = col)
    (htgt : ∃ D : Finset (Fin s₀), (∀ g : Fin b, ∃ L ∈ B g, L ∈ D) ∧
      ∃ d : (F.induce (X : Set FV)ᶜ).Coloring (Fin (T - 1)),
        ∀ L ∈ D, ∃ col : Fin (T - 1), ∀ v : ((X : Set FV)ᶜ : Set FV), d v = col → v.1 ∈ req L)
    (hinc : ∀ (L : Fin s₀) (z : FV), z ∉ req L →
      ∃ D : Finset (Fin s₀), L ∈ D ∧ (∀ g : Fin b, ∃ L' ∈ B g, L' ∈ D) ∧
      ∃ d : (F.induce ({z}ᶜ : Set FV)).Coloring (Fin (T - 1)),
        ∀ L' ∈ D, L' ≠ L → ∃ col : Fin (T - 1), ∀ v : ({z}ᶜ : Set FV), d v = col → v.1 ∈ req L') :
    ∃ e : ExtOf (joinPow R F) (R * T),
      ((addStable (joinPow R F) e.nbr).induce
        (Sum.inl '' (Prod.mk r₀ '' (X : Set FV)))ᶜ).Colorable (R * T - 1) := by
  classical
  have hs₀_pos : 0 < s₀ := by
    rcases hB_ne ⟨0, hb⟩ with ⟨L, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) L.2
  have hT2 : 2 ≤ T := hF.crit.two_le
  let Q := 2 ^ j
  let ℓ := Q / (3 * s₀)
  have hℓ_ge : b + 3 ≤ ℓ := by rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact hQ_lo
  have hℓ_ge4 : 4 ≤ ℓ := by omega
  have : NeZero ℓ := ⟨by omega⟩
  have hℓ_hi : 3 * s₀ * ℓ ≤ Q := Nat.mul_div_le Q (3 * s₀)
  have hℓ_lo : Q / 2 ≤ 2 * s₀ * ℓ := by
    have h1 : Q < 3 * s₀ * (ℓ + 1) := by
      have := Nat.div_add_mod Q (3 * s₀)
      have hm := Nat.mod_lt Q (by omega : 0 < 3 * s₀)
      have hd := Nat.div_add_mod Q (3 * s₀)
      change 3 * s₀ * ℓ + Q % (3 * s₀) = Q at hd
      nlinarith
    have h2 : 12 * s₀ ≤ Q := (Nat.mul_le_mul_left (3 * s₀) hℓ_ge).trans hℓ_hi |>.trans' (by nlinarith)
    have h3 : Q ≤ 4 * s₀ * ℓ := by nlinarith
    have h4 : 2 * (2 * s₀ * ℓ) = 4 * s₀ * ℓ := by ring
    omega
  -- Pad labels with 2 * s₀ dummy empty-request labels
  let sPad := 3 * s₀
  let reqP : Fin sPad → Set FV := fun L => if h : L.1 < s₀ then req ⟨L.1, h⟩ else ∅
  let embL : Fin s₀ → Fin sPad := fun L => ⟨L.1, by omega⟩
  let BPad : Fin b → Finset (Fin sPad) := fun g =>
    (B g).image embL ∪ Finset.univ.filter (fun L : Fin sPad => s₀ ≤ L.1)
  have hBPad_card : ∀ g : Fin b, 2 * s₀ ≤ (BPad g).card ∧ (BPad g).card ≤ 3 * s₀ := by
    intro g
    have hdisj : Disjoint ((B g).image embL) (Finset.univ.filter (fun L : Fin sPad => s₀ ≤ L.1)) := by
      rw [Finset.disjoint_left]; intro L h1 h2
      rcases Finset.mem_image.mp h1 with ⟨L₀, _, rfl⟩
      have := (Finset.mem_filter.mp h2).2; dsimp [embL] at this; omega
    have hdummy : (Finset.univ.filter (fun L : Fin sPad => s₀ ≤ L.1)).card = 2 * s₀ := by
      let e : {L : Fin sPad // s₀ ≤ L.1} ≃ Fin (2 * s₀) := {
        toFun := fun x => ⟨x.1.1 - s₀, by have := x.1.2; have := x.2; omega⟩
        invFun := fun y => ⟨⟨y.1 + s₀, by have := y.2; omega⟩, Nat.le_add_left s₀ y.1⟩
        left_inv := fun ⟨⟨x, hx⟩, hx'⟩ => Subtype.ext (Fin.ext (by dsimp only at hx' ⊢; omega))
        right_inv := fun ⟨y, hy⟩ => Fin.ext (by dsimp; omega)
      }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    have hB_le : ((B g).image embL).card ≤ s₀ := by
      calc ((B g).image embL).card ≤ (B g).card := Finset.card_image_le
        _ ≤ Fintype.card (Fin s₀) := Finset.card_le_univ _
        _ = s₀ := Fintype.card_fin _
    rw [Finset.card_union_of_disjoint hdisj, hdummy]; omega
  have hreqP_prop : ∀ L : Fin sPad, ∃ y : FV, y ∉ reqP L := fun L => by
    simp only [reqP]; by_cases h : L.1 < s₀
    · simp only [dif_pos h]; exact hreq_prop ⟨L.1, h⟩
    · simp only [dif_neg h]; exact ⟨Classical.choice hF.crit.nonempty, by simp⟩
  have hobsP : ∀ c : F.Coloring (Fin T), ∃ g : Fin b, ∀ L ∈ BPad g, ∀ col : Fin T,
      ∃ v, v ∉ reqP L ∧ c v = col := by
    intro c; rcases hobs c with ⟨g, hg⟩
    refine ⟨g, fun L hL col => ?_⟩
    rcases Finset.mem_union.mp hL with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨L₀, hL₀, rfl⟩
      simpa [reqP, embL, L₀.2] using hg L₀ hL₀ col
    · have hge := (Finset.mem_filter.mp h2).2
      have hne : ∃ v : FV, c v = col := by
        by_contra hno; push Not at hno
        have he : (Finset.univ.image c).card < T := by
          calc (Finset.univ.image c).card ≤ ((Finset.univ : Finset (Fin T)).erase col).card := by
                refine Finset.card_le_card fun x hx => ?_
                rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
                exact Finset.mem_erase.mpr ⟨hno v, Finset.mem_univ _⟩
            _ = T - 1 := by simp
            _ < T := by omega
        let e := (Finset.univ.image c).equivFin
        have hcol : F.Colorable (Finset.univ.image c).card :=
          ⟨⟨fun v => e ⟨c v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩,
            fun {u v} huv h => c.valid huv (congrArg Subtype.val (e.injective h))⟩⟩
        exact hF.crit.not_col (hcol.mono (by omega))
      rcases hne with ⟨v, hv⟩
      exact ⟨v, by simp [reqP, show ¬ L.1 < s₀ by omega], hv⟩
  have htgtP : ∃ D : Finset (Fin sPad), (∀ g : Fin b, ∃ L ∈ BPad g, L ∈ D) ∧
      ∃ d : (F.induce (X : Set FV)ᶜ).Coloring (Fin (T - 1)),
        ∀ L ∈ D, ∃ col : Fin (T - 1), ∀ v : ((X : Set FV)ᶜ : Set FV), d v = col → v.1 ∈ reqP L := by
    rcases htgt with ⟨D, hD, d, hd⟩
    refine ⟨D.image embL, fun g => ?_, d, fun L hL => ?_⟩
    · rcases hD g with ⟨L₀, hLB, hLD⟩
      exact ⟨embL L₀, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨L₀, hLB, rfl⟩)),
             Finset.mem_image.mpr ⟨L₀, hLD, rfl⟩⟩
    · rcases Finset.mem_image.mp hL with ⟨L₀, hL₀, rfl⟩
      simpa [reqP, embL, L₀.2] using hd L₀ hL₀
  have hincP : ∀ (L : Fin sPad) (z : FV), z ∉ reqP L →
      ∃ D : Finset (Fin sPad), L ∈ D ∧ (∀ g : Fin b, ∃ L' ∈ BPad g, L' ∈ D) ∧
      ∃ d : (F.induce ({z}ᶜ : Set FV)).Coloring (Fin (T - 1)),
        ∀ L' ∈ D, L' ≠ L → ∃ col : Fin (T - 1), ∀ v : ({z}ᶜ : Set FV), d v = col → v.1 ∈ reqP L' := by
    intro L z hz
    by_cases hL : L.1 < s₀
    · rcases hinc ⟨L.1, hL⟩ z (by simpa [reqP, hL] using hz) with ⟨D, hLD, hDB, d, hd⟩
      refine ⟨D.image embL, Finset.mem_image.mpr ⟨⟨L.1, hL⟩, hLD, by ext; rfl⟩,
        fun g => ?_, d, fun L' hL' hne => ?_⟩
      · rcases hDB g with ⟨L₀, h1, h2⟩
        exact ⟨embL L₀, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨L₀, h1, rfl⟩)),
               Finset.mem_image.mpr ⟨L₀, h2, rfl⟩⟩
      · rcases Finset.mem_image.mp hL' with ⟨L₀, hL₀, rfl⟩
        have hne₀ : L₀ ≠ ⟨L.1, hL⟩ := fun h => hne (Fin.ext (by simp [embL, h]))
        simpa [reqP, embL, L₀.2] using hd L₀ hL₀ hne₀
    · rcases hF.crit.del_vtx z with ⟨d⟩
      refine ⟨{L}, Finset.mem_singleton_self L, fun g => ?_, d, fun L' hL' hne =>
        (hne (Finset.mem_singleton.mp hL')).elim⟩
      exact ⟨L, Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)),
             Finset.mem_singleton_self L⟩
  -- Apply Lemma 3.1 to each group g : Fin b
  have hcov_g : ∀ g : Fin b,
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 96 * j) (out : (Fin k → Bool) → (BPad g × ZMod ℓ)),
        (∀ (i : Fin k) (bt : Bool) (u : BPad g × ZMod ℓ), ∃ x : Fin k → Bool, x i = bt ∧ out x = u) ∧
        (∀ (a₁ a₂ : BPad g × ZMod ℓ), a₁ ≠ a₂ →
          ∃ (m : ℕ) (boxes : Fin m → (Fin k → Option Bool)),
            (∀ x : Fin k → Bool, out x ≠ a₁ ↔ ∃ t : Fin m, matchesBox (boxes t) x) ∧
            (∀ (t : Fin m) (i : Fin k) (v : Bool),
              (boxes t i = none ∨ boxes t i = some v) →
              ∃ x : Fin k → Bool, matchesBox (boxes t) x ∧ x i = v ∧ out x = a₂ ∧
                ∀ t' : Fin m, matchesBox (boxes t') x → t' = t)) := by
    intro g
    have ⟨hlo, hhi⟩ := hBPad_card g
    have hcard : Fintype.card (BPad g × ZMod ℓ) = (BPad g).card * ℓ := by
      simp [Fintype.card_prod, ZMod.card]
    exact cover_with_private_points hj hodd
      (by rw [hcard]; exact hℓ_lo.trans (Nat.mul_le_mul_right ℓ hlo))
      (by rw [hcard]; exact (Nat.mul_le_mul_right ℓ hhi).trans hℓ_hi)
  choose kg hkg_pos hkg_le outg houtg_one houtg_cov using hcov_g
  -- Map each bit (g, i) to a distinct factor in Fin R \ {r₀}
  let BitIdx := Σ g : Fin b, Fin (kg g)
  have hBitIdx_card : Fintype.card BitIdx ≤ R - 1 := by
    calc Fintype.card BitIdx = ∑ g : Fin b, kg g := by simp [BitIdx]
      _ ≤ ∑ _g : Fin b, 96 * j := Finset.sum_le_sum fun g _ => hkg_le g
      _ = 96 * b * j := by simp; ring
      _ ≤ R - 1 := by omega
  have hRest_card : Fintype.card {r : Fin R // r ≠ r₀} = R - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {x : Fin R // x = r₀} = 1 := by simp
    omega
  let eBitRaw : BitIdx ↪ {r : Fin R // r ≠ r₀} :=
    Function.Embedding.trans (Fintype.equivFin BitIdx).toEmbedding
      (Function.Embedding.trans (Fin.castLEEmb (by omega : Fintype.card BitIdx ≤ Fintype.card {r : Fin R // r ≠ r₀}))
        (Fintype.equivFin {r : Fin R // r ≠ r₀}).symm.toEmbedding)
  let bitCopy : ∀ g : Fin b, Fin (kg g) → Fin R := fun g i => (eBitRaw ⟨g, i⟩).1
  have hbitCopy_ne_r₀ : ∀ g i, bitCopy g i ≠ r₀ := fun g i => (eBitRaw ⟨g, i⟩).2
  have hbitCopy_inj : ∀ g₁ i₁ g₂ i₂, bitCopy g₁ i₁ = bitCopy g₂ i₂ → (⟨g₁, i₁⟩ : BitIdx) = ⟨g₂, i₂⟩ :=
    fun g₁ i₁ g₂ i₂ h => eBitRaw.injective (Subtype.ext h)
  have hne_pm : ∀ (g : Fin b) (L : Fin sPad) (hL : L ∈ BPad g) (idx : ZMod ℓ),
      ((⟨L, hL⟩, idx + 1) : BPad g × ZMod ℓ) ≠ (⟨L, hL⟩, idx - 1) := by
    intro g L hL idx heq
    have h1 : idx + 1 = idx - 1 := congrArg Prod.snd heq
    have h2 : (2 : ZMod ℓ) = 0 := by have := congrArg (· - idx + 1) h1; ring_nf at this; exact this
    have hv : ((2 : ℕ) : ZMod ℓ).val = 0 := by simpa using congrArg ZMod.val h2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < ℓ)] at hv; omega
  let mBox : ∀ (g : Fin b) (L : Fin sPad), L ∈ BPad g → ZMod ℓ → ℕ :=
    fun g L hL idx => Classical.choose (houtg_cov g (⟨L, hL⟩, idx + 1) (⟨L, hL⟩, idx - 1) (hne_pm g L hL idx))
  let boxesG : ∀ (g : Fin b) (L : Fin sPad) (hL : L ∈ BPad g) (idx : ZMod ℓ),
      Fin (mBox g L hL idx) → (Fin (kg g) → Option Bool) :=
    fun g L hL idx => Classical.choose (Classical.choose_spec
      (houtg_cov g (⟨L, hL⟩, idx + 1) (⟨L, hL⟩, idx - 1) (hne_pm g L hL idx)))
  have hboxesG_cov : ∀ g L hL idx x,
      outg g x ≠ (⟨L, hL⟩, idx + 1) ↔ ∃ t : Fin (mBox g L hL idx), matchesBox (boxesG g L hL idx t) x :=
    fun g L hL idx => (Classical.choose_spec (Classical.choose_spec
      (houtg_cov g (⟨L, hL⟩, idx + 1) (⟨L, hL⟩, idx - 1) (hne_pm g L hL idx)))).1
  have hboxesG_priv : ∀ g L hL idx t i v,
      (boxesG g L hL idx t i = none ∨ boxesG g L hL idx t i = some v) →
      ∃ x : Fin (kg g) → Bool, matchesBox (boxesG g L hL idx t) x ∧ x i = v ∧
        outg g x = (⟨L, hL⟩, idx - 1) ∧
        ∀ t' : Fin (mBox g L hL idx), matchesBox (boxesG g L hL idx t') x → t' = t :=
    fun g L hL idx => (Classical.choose_spec (Classical.choose_spec
      (houtg_cov g (⟨L, hL⟩, idx + 1) (⟨L, hL⟩, idx - 1) (hne_pm g L hL idx)))).2
  -- Product index type
  let ProdIdx := Σ (g₀ : Fin b) (L : BPad g₀) (idx : ZMod ℓ),
    {x₀ : Fin (kg g₀) → Bool // outg g₀ x₀ = (L, idx)} ×
    (∀ (g : Fin b), g ≠ g₀ → ∀ hL : L.1 ∈ BPad g, Fin (mBox g L.1 hL idx))
  let fixBit : ProdIdx → ∀ g : Fin b, Fin (kg g) → Option Bool :=
    fun ⟨g₀, L, idx, ⟨x₀, _⟩, ts⟩ g i =>
      if hg : g = g₀ then some (x₀ (hg ▸ i))
      else if hL : L.1 ∈ BPad g then boxesG g L.1 hL idx (ts g hg hL) i
      else none
  let isActive : ProdIdx → (∀ g : Fin b, Fin (kg g) → Bool) → Prop :=
    fun p w => ∀ (g : Fin b) (i : Fin (kg g)) (bt : Bool), fixBit p g i = some bt → w g i = bt
  -- Every word activates some product with label in every BPad g
  have hactive_exists : ∀ (w : ∀ g : Fin b, Fin (kg g) → Bool) (g : Fin b),
      ∃ p : ProdIdx, isActive p w ∧ p.2.1.1 ∈ BPad g := by
    intro w g
    let L := (outg g (w g)).1.1
    let I : Finset (ZMod ℓ) := Finset.univ.biUnion fun g' : Fin b =>
      if (outg g' (w g')).1.1 = L then {(outg g' (w g')).2} else ∅
    have hI_ne : I.Nonempty := ⟨(outg g (w g)).2,
      Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, by simp [L]⟩⟩
    have hI_lt : I.card < ℓ := by
      have hle : I.card ≤ b := by
        calc I.card ≤ ∑ _g' : Fin b, 1 := by
              refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g' _ => ?_)
              by_cases h : (outg g' (w g')).1.1 = L <;> simp [h]
          _ = b := by simp
      omega
    rcases zmod_exists_boundary (by omega) I hI_ne hI_lt with ⟨idx, hidx_in, hidx_out⟩
    rcases Finset.mem_biUnion.mp hidx_in with ⟨g₀, _, hg₀⟩
    by_cases heqL : (outg g₀ (w g₀)).1.1 = L
    · simp only [heqL, ite_true, Finset.mem_singleton] at hg₀
      have hLg₀ : L ∈ BPad g₀ := heqL ▸ (outg g₀ (w g₀)).1.2
      have hx₀_eq : outg g₀ (w g₀) = (⟨L, hLg₀⟩, idx) := Prod.ext (Subtype.ext heqL) hg₀.symm
      have hother : ∀ (g' : Fin b), g' ≠ g₀ → ∀ hL' : L ∈ BPad g',
          ∃ t : Fin (mBox g' L hL' idx), matchesBox (boxesG g' L hL' idx t) (w g') := by
        intro g' _ hL'
        rw [← hboxesG_cov]
        intro hout; apply hidx_out
        refine Finset.mem_biUnion.mpr ⟨g', Finset.mem_univ _, ?_⟩
        simp [congrArg (fun p => p.1.1) hout, congrArg Prod.snd hout]
      choose ts hts using hother
      let p : ProdIdx := ⟨g₀, ⟨L, hLg₀⟩, idx, ⟨w g₀, hx₀_eq⟩, ts⟩
      refine ⟨p, ?_, (outg g (w g)).1.2⟩
      intro g' i bt hfix; simp only [fixBit, p] at hfix
      by_cases hg' : g' = g₀
      · subst hg'; simp only [dif_pos rfl] at hfix; exact Option.some.inj hfix
      · simp only [dif_neg hg'] at hfix
        by_cases hL' : L ∈ BPad g'
        · simp only [dif_pos hL'] at hfix; exact hts g' hg' hL' i bt hfix
        · simp [hL'] at hfix
    · simp [heqL] at hg₀
  -- Word where every group outputs a label in transversal D
  have hword_transversal : ∀ (D : Finset (Fin sPad)), (∀ g : Fin b, ∃ L ∈ BPad g, L ∈ D) →
      ∃ w : ∀ g : Fin b, Fin (kg g) → Bool, ∀ p : ProdIdx, isActive p w → p.2.1.1 ∈ D := by
    intro D hD
    have hex : ∀ g : Fin b, ∃ x : Fin (kg g) → Bool, (outg g x).1.1 ∈ D := by
      intro g; rcases hD g with ⟨L, hLB, hLD⟩
      rcases houtg_one g ⟨0, hkg_pos g⟩ false (⟨L, hLB⟩, 0) with ⟨x, _, hx⟩
      exact ⟨x, by simp [hx, hLD]⟩
    choose w hw using hex
    refine ⟨w, fun p hp => ?_⟩
    rcases p with ⟨g₀, L, idx, ⟨x₀, hx₀⟩, ts⟩
    have hwx : w g₀ = x₀ := by ext i; exact hp g₀ i (x₀ i) (by simp [fixBit])
    have : L.1 = (outg g₀ (w g₀)).1.1 := by rw [hwx, hx₀]
    rw [this]; exact hw g₀
  -- Isolation lemma (with optional prescribed bit `(gz, iz, vz)` permitted by `p`)
  have hisolate : ∀ (p : ProdIdx) (D : Finset (Fin sPad)),
      p.2.1.1 ∈ D → (∀ g : Fin b, ∃ L ∈ BPad g, L ∈ D) →
      ∀ (gz : Fin b) (iz : Fin (kg gz)) (vz : Bool),
        (fixBit p gz iz = none ∨ fixBit p gz iz = some vz) →
        ∃ w : ∀ g : Fin b, Fin (kg g) → Bool,
          w gz iz = vz ∧
          isActive p w ∧
          (∀ p' : ProdIdx, isActive p' w → p'.2.1.1 ∈ D) ∧
          (∀ p' : ProdIdx, isActive p' w → p'.2.1.1 = p.2.1.1 → p' = p) := by
    intro ⟨g₀, L, idx, ⟨x₀, hx₀⟩, ts⟩ D hLD hD gz iz vz hperm
    have hex_w : ∀ g : Fin b, ∃ wg : Fin (kg g) → Bool,
        (∀ h : g = gz, wg (h ▸ iz) = vz) ∧
        (∀ h : g = g₀, wg = h ▸ x₀) ∧
        (∀ (hne : g ≠ g₀) (hLg : L.1 ∈ BPad g),
          matchesBox (boxesG g L.1 hLg idx (ts g hne hLg)) wg ∧
          outg g wg = (⟨L.1, hLg⟩, idx - 1) ∧
          ∀ t' : Fin (mBox g L.1 hLg idx), matchesBox (boxesG g L.1 hLg idx t') wg → t' = ts g hne hLg) ∧
        (outg g wg).1.1 ∈ D := by
      intro g
      by_cases hg : g = g₀
      · subst hg
        refine ⟨x₀, fun hz => ?_, fun _ => rfl, fun hne => (hne rfl).elim, by rw [hx₀]; exact hLD⟩
        subst hz
        simp only [fixBit, dif_pos rfl] at hperm
        rcases hperm with h | h
        · cases h
        · exact Option.some.inj h
      · by_cases hLg : L.1 ∈ BPad g
        · by_cases hz : g = gz
          · subst hz
            have hperm' : boxesG g L.1 hLg idx (ts g hg hLg) iz = none ∨
                boxesG g L.1 hLg idx (ts g hg hLg) iz = some vz := by
              simpa [fixBit, hg, hLg] using hperm
            rcases hboxesG_priv g L.1 hLg idx (ts g hg hLg) iz vz hperm' with ⟨wg, hm, hiz, hout, hpriv⟩
            exact ⟨wg, fun _ => hiz, fun h => (hg h).elim,
              fun _ _ => ⟨hm, hout, hpriv⟩, by simp [hout, hLD]⟩
          · let i0 : Fin (kg g) := ⟨0, hkg_pos g⟩
            let v0 : Bool := (boxesG g L.1 hLg idx (ts g hg hLg) i0).getD false
            have hp0 : boxesG g L.1 hLg idx (ts g hg hLg) i0 = none ∨
                boxesG g L.1 hLg idx (ts g hg hLg) i0 = some v0 := by
              cases h : boxesG g L.1 hLg idx (ts g hg hLg) i0 <;> simp [v0, h]
            rcases hboxesG_priv g L.1 hLg idx (ts g hg hLg) i0 v0 hp0 with ⟨wg, hm, _, hout, hpriv⟩
            exact ⟨wg, fun h => (hz h).elim, fun h => (hg h).elim,
              fun _ _ => ⟨hm, hout, hpriv⟩, by simp [hout, hLD]⟩
        · rcases hD g with ⟨Lg, hLgB, hLgD⟩
          by_cases hz : g = gz
          · subst hz
            rcases houtg_one g iz vz (⟨Lg, hLgB⟩, 0) with ⟨wg, hiz, hout⟩
            exact ⟨wg, fun _ => hiz, fun h => (hg h).elim,
              fun _ hL' => (hLg hL').elim, by simp [hout, hLgD]⟩
          · rcases houtg_one g ⟨0, hkg_pos g⟩ false (⟨Lg, hLgB⟩, 0) with ⟨wg, _, hout⟩
            exact ⟨wg, fun h => (hz h).elim, fun h => (hg h).elim,
              fun _ hL' => (hLg hL').elim, by simp [hout, hLgD]⟩
    choose w hw_z hw_0 hw_in hw_D using hex_w
    have hp_act : isActive ⟨g₀, L, idx, ⟨x₀, hx₀⟩, ts⟩ w := by
      intro g i bt hfix; simp only [fixBit] at hfix
      by_cases hg : g = g₀
      · subst hg; simp only [dif_pos rfl] at hfix
        rw [hw_0 g rfl]; exact Option.some.inj hfix
      · simp only [dif_neg hg] at hfix
        by_cases hLg : L.1 ∈ BPad g
        · simp only [dif_pos hLg] at hfix; exact (hw_in g hg hLg).1 i bt hfix
        · simp [hLg] at hfix
    refine ⟨w, hw_z gz rfl, hp_act, ?_, ?_⟩
    · rintro ⟨g₀', L', idx', ⟨x₀', hx₀'⟩, ts'⟩ hp'_act
      have hwx' : w g₀' = x₀' := by ext i; exact hp'_act g₀' i (x₀' i) (by simp [fixBit])
      have : L'.1 = (outg g₀' (w g₀')).1.1 := by rw [hwx', hx₀']
      rw [this]; exact hw_D g₀'
    · rintro ⟨g₀', L', idx', ⟨x₀', hx₀'⟩, ts'⟩ hp'_act hLeq
      have hg₀_eq : g₀' = g₀ := by
        by_contra hne
        have hLg' : L.1 ∈ BPad g₀' := hLeq ▸ L'.2
        have hwx' : w g₀' = x₀' := by ext i; exact hp'_act g₀' i (x₀' i) (by simp [fixBit])
        have hidx'_eq : idx' = idx - 1 :=
          congrArg Prod.snd (hx₀'.symm.trans (hwx' ▸ (hw_in g₀' hne hLg').2.1))
        have hL_in_g₀ : L'.1 ∈ BPad g₀ := hLeq.symm ▸ L.2
        have hg₀_ne : g₀ ≠ g₀' := Ne.symm hne
        have hmatch := fun i bt h => hp'_act g₀ i bt (by simpa [fixBit, hg₀_ne, hL_in_g₀] using h)
        have hnot_eq := (hboxesG_cov g₀ L'.1 hL_in_g₀ idx' (w g₀)).mpr ⟨ts' g₀ hg₀_ne hL_in_g₀, hmatch⟩
        apply hnot_eq
        rw [hw_0 g₀ rfl, hx₀]
        exact Prod.ext (Subtype.ext hLeq.symm) (by rw [hidx'_eq]; abel)
      subst g₀'
      have hwx : w g₀ = x₀ := hw_0 g₀ rfl
      have hwx' : w g₀ = x₀' := by ext i; exact hp'_act g₀ i (x₀' i) (by simp [fixBit])
      have hx_eq : x₀' = x₀ := hwx'.symm.trans hwx
      have hL_eq : L' = L := Subtype.ext hLeq
      have hidx_eq : idx' = idx := congrArg Prod.snd (hx₀'.symm.trans (hx_eq ▸ hx₀))
      subst hL_eq; subst hidx_eq; subst hx_eq
      have hts_eq : ts' = ts := by
        funext g hne hLg
        exact (hw_in g hne hLg).2.2 (ts' g hne hLg)
          (fun i bt h => hp'_act g i bt (by simpa [fixBit, hne, hLg] using h))
      subst hts_eq; rfl
  -- Index ProdIdx by Fin mP
  have : Fintype ProdIdx := inferInstance
  let mP := Fintype.card ProdIdx
  have hmP_pos : 0 < mP := by
    have g0 : Fin b := ⟨0, hb⟩
    let w0 : ∀ g : Fin b, Fin (kg g) → Bool := fun _ _ => false
    rcases hactive_exists w0 g0 with ⟨p, _, _⟩
    exact Fintype.card_pos_iff.mpr ⟨p⟩
  let eP : Fin mP ≃ ProdIdx := (Fintype.equivFin ProdIdx).symm
  -- Neighbor sets of products in joinPow R F
  let nbrP : ProdIdx → Set (Fin R × FV) := fun p q =>
    if q.1 = r₀ then q.2 ∉ reqP p.2.1.1
    else if h : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = q.1 then
      let bi := Classical.choose h
      match fixBit p bi.1 bi.2 with
      | some bt => q.2 ∈ hF.part bt
      | none => True
    else True
  have hnbrP_bit : ∀ p g i v, (bitCopy g i, v) ∈ nbrP p ↔
      (match fixBit p g i with | some bt => v ∈ hF.part bt | none => True) := by
    intro p g i v
    have hne := hbitCopy_ne_r₀ g i
    have hex : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = bitCopy g i := ⟨⟨g, i⟩, rfl⟩
    have hch : Classical.choose hex = ⟨g, i⟩ :=
      hbitCopy_inj _ _ _ _ (Classical.choose_spec hex)
    change (if bitCopy g i = r₀ then _ else if h : _ then _ else True) ↔ _; rw [if_neg hne, dif_pos hex, hch]
  have hnbrP_r₀ : ∀ p v, (r₀, v) ∈ nbrP p ↔ v ∉ reqP p.2.1.1 := by
    intro p v; change (if r₀ = r₀ then _ else _) ↔ _; rw [if_pos rfl]
  have hnbrP_free : ∀ p r v, r ≠ r₀ → (¬ ∃ bi : BitIdx, bitCopy bi.1 bi.2 = r) → (r, v) ∈ nbrP p := by
    intro p r v h1 h2; change (if r = r₀ then _ else if h : _ then _ else True); rw [if_neg h1, dif_neg h2]; trivial
  let nbr : Fin mP → Set (Fin R × FV) := fun a => nbrP (eP a)
  -- Helper: given a word w, a drop factor r_drop, colorings g satisfying:
  --   * each bitCopy g i has a free class contained in hF.part (w g i)
  --   * every active product p' ∈ SA is served in r₀
  -- then (addStable (joinPow R F) nbr) minus removed vertices is (R * T - 1)-colorable!
  have hword_col : ∀ (w : ∀ g : Fin b, Fin (kg g) → Bool)
      (r_drop : Fin R) (S : Fin R → Set FV)
      (g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = r_drop then T - 1 else T)))
      (SA : Set (Fin mP)),
      (∀ (gi : Fin b) (ii : Fin (kg gi)),
        ∃ col : Fin (if bitCopy gi ii = r_drop then T - 1 else T),
          ∀ v : FV, ∀ hv : v ∈ S (bitCopy gi ii), g (bitCopy gi ii) ⟨v, hv⟩ = col → v ∈ hF.part (w gi ii)) →
      (∀ a ∈ SA, isActive (eP a) w →
        ∃ col : Fin (if r₀ = r_drop then T - 1 else T),
          ∀ v : FV, ∀ hv : v ∈ S r₀, g r₀ ⟨v, hv⟩ = col → v ∈ reqP (eP a).2.1.1) →
      ((addStable (joinPow R F) nbr).induce
        {q : (Fin R × FV) ⊕ Fin mP | match q with | Sum.inl u => u.2 ∈ S u.1 | Sum.inr a => a ∈ SA}).Colorable (R * T - 1) := by
    intro w r_drop S g SA hbit_cls hact_srv
    have hserv : ∀ a ∈ SA, ∃ r : Fin R, ∃ col : Fin (if r = r_drop then T - 1 else T),
        ∀ v : FV, ∀ hv : v ∈ S r, (r, v) ∈ nbr a → g r ⟨v, hv⟩ ≠ col := by
      intro a ha
      by_cases hact : isActive (eP a) w
      · rcases hact_srv a ha hact with ⟨col, hcol⟩
        refine ⟨r₀, col, fun v hv hnbr heq => ?_⟩
        exact ((hnbrP_r₀ (eP a) v).mp hnbr) (hcol v hv heq)
      · simp only [isActive] at hact; push Not at hact
        rcases hact with ⟨gi, ii, bt, hfix, hwne⟩
        have hwb : w gi ii = !bt := by cases h1 : w gi ii <;> cases bt <;> simp [h1] at hwne ⊢
        rcases hbit_cls gi ii with ⟨col, hcol⟩
        refine ⟨bitCopy gi ii, col, fun v hv hnbr heq => ?_⟩
        have hv_bt : v ∈ hF.part bt := by simpa [hfix] using (hnbrP_bit (eP a) gi ii v).mp hnbr
        have hv_nb : v ∈ hF.part (!bt) := hwb ▸ hcol v hv heq
        exact hF.not_mem_other hv_bt hv_nb
    exact colorable_induce_of_subset (fun x hx => by cases x <;> exact hx)
      (prop41_assemble (F := F) hT2 nbr r_drop S g SA hserv)
  -- Default bit-copy coloring with a class in hF.part bt
  have hbit_cls_default : ∀ (bt : Bool), ∃ c : F.Coloring (Fin T), ∃ col : Fin T,
      ∀ v : FV, c v = col → v ∈ hF.part bt := fun bt => hF.exists_class_in bt
  let cBit : Bool → F.Coloring (Fin T) := fun bt => Classical.choose (hbit_cls_default bt)
  let colBit : Bool → Fin T := fun bt => Classical.choose (Classical.choose_spec (hbit_cls_default bt))
  have hcolBit : ∀ bt v, cBit bt v = colBit bt → v ∈ hF.part bt :=
    fun bt => Classical.choose_spec (Classical.choose_spec (hbit_cls_default bt))
  -- Build ExtOf (joinPow R F) (R * T)
  let ext : ExtOf (joinPow R F) (R * T) := {
    m := mP
    hm := hmP_pos
    nbr := nbr
    nbr_ne := fun a => by
      rcases hreqP_prop (eP a).2.1.1 with ⟨y, hy⟩
      exact ⟨(r₀, y), (hnbrP_r₀ (eP a) y).mpr hy⟩
    no_T_col := by
      intro hcol; rcases hcol with ⟨f⟩
      let g : (joinPow R F).Coloring (Fin (R * T)) :=
        ⟨fun q => f (Sum.inl q), fun {q1 q2} h => f.valid h⟩
      have ⟨hcard, _, hcov⟩ := joinPow_palette_decomp hF.crit g
      let P : Fin R → Finset (Fin (R * T)) := fun r => Finset.univ.image (fun v : FV => g (r, v))
      have hblk_bit : ∀ gi ii, ∃ bt : Bool, ∀ col ∈ P (bitCopy gi ii), ∃ v ∈ hF.part bt, g (bitCopy gi ii, v) = col := by
        intro gi ii
        let r := bitCopy gi ii
        let er := (P r).equivFin
        have hc : (P r).card = T := hcard r
        let cr : F.Coloring (Fin T) := {
          toFun := fun v => Fin.cast hc (er ⟨g (r, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
          map_rel' := fun {u v} huv heq =>
            g.valid (v := (r, u)) (w := (r, v)) (Or.inr huv)
              (congrArg Subtype.val (er.injective (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq))))
        }
        rcases hF.blocks_some cr with ⟨bt, hbt⟩
        refine ⟨bt, fun col hcol => ?_⟩
        rcases hbt (Fin.cast hc (er ⟨col, hcol⟩)) with ⟨v, hv, hcv⟩
        exact ⟨v, hv, congrArg Subtype.val (er.injective (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj hcv)))⟩
      choose w hw using hblk_bit
      let er0 := (P r₀).equivFin
      have hc0 : (P r₀).card = T := hcard r₀
      let cr0 : F.Coloring (Fin T) := {
        toFun := fun v => Fin.cast hc0 (er0 ⟨g (r₀, v), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
        map_rel' := fun {u v} huv heq =>
          g.valid (v := (r₀, u)) (w := (r₀, v)) (Or.inr huv)
            (congrArg Subtype.val (er0.injective (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq))))
      }
      rcases hobsP cr0 with ⟨gb, hgb⟩
      rcases hactive_exists w gb with ⟨p, hp_act, hp_mem⟩
      let a := eP.symm p
      have hea : eP a = p := eP.apply_symm_apply p
      rcases hcov (f (Sum.inr a)) with ⟨r, hr⟩
      by_cases hrr : r = r₀
      · subst r
        rcases hgb p.2.1.1 hp_mem (Fin.cast hc0 (er0 ⟨f (Sum.inr a), hr⟩)) with ⟨v, hv, hcv⟩
        have hgv : g (r₀, v) = f (Sum.inr a) :=
          congrArg Subtype.val (er0.injective (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj hcv)))
        exact f.valid (v := Sum.inl (r₀, v)) (w := Sum.inr a)
          (show (r₀, v) ∈ nbr a by rw [show nbr a = nbrP (eP a) from rfl, hea, hnbrP_r₀]; exact hv) hgv
      · by_cases hbi : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = r
        · rcases hbi with ⟨⟨gi, ii⟩, hreq⟩
          subst hreq
          rcases hw gi ii (f (Sum.inr a)) hr with ⟨v, hv, hgv⟩
          have hmem : (bitCopy gi ii, v) ∈ nbr a := by
            rw [show nbr a = nbrP (eP a) from rfl, hea, hnbrP_bit]
            cases hf : fixBit p gi ii with
            | none => trivial
            | some bt => rw [← hp_act gi ii bt hf]; exact hv
          exact f.valid (v := Sum.inl (bitCopy gi ii, v)) (w := Sum.inr a) hmem hgv
        · rcases Finset.mem_image.mp hr with ⟨v, _, hv⟩
          exact f.valid (v := Sum.inl (r, v)) (w := Sum.inr a)
            (show (r, v) ∈ nbr a by rw [show nbr a = nbrP (eP a) from rfl, hea]; exact hnbrP_free p r v hrr hbi) hv
    del_edge := by
      intro a z hz
      set p := eP a with hp_def
      have hp_eq : eP a = p := rfl
      by_cases hzr : z.1 = r₀
      · -- z is in factor r₀
        have hzn : z.2 ∉ reqP p.2.1.1 := by
          have : (r₀, z.2) ∈ nbrP p := by
            have := hz; rwa [show nbr a = nbrP p from rfl, show z = (r₀, z.2) from Prod.ext hzr rfl] at this
          exact (hnbrP_r₀ p z.2).mp this
        rcases hincP p.2.1.1 z.2 hzn with ⟨D, hLD, hDB, d, hd⟩
        let gz0 : Fin b := ⟨0, hb⟩
        let iz0 : Fin (kg gz0) := ⟨0, hkg_pos gz0⟩
        let vz0 : Bool := (fixBit p gz0 iz0).getD false
        have hperm0 : fixBit p gz0 iz0 = none ∨ fixBit p gz0 iz0 = some vz0 := by
          cases h : fixBit p gz0 iz0 <;> simp [vz0, h]
        rcases hisolate p D hLD hDB gz0 iz0 vz0 hperm0 with ⟨w, _, _, hw_inD, hw_uniq⟩
        let S : Fin R → Set FV := fun r => if r = r₀ then {z.2}ᶜ else Set.univ
        let SA : Set (Fin mP) := {a}ᶜ
        let g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = r₀ then T - 1 else T)) := fun r =>
          if hr : r = r₀ then
            { toFun := fun v => Fin.cast (by simp [hr]) (d ⟨v.1, by simpa [S, hr] using v.2⟩)
              map_rel' := fun {u v} huv heq =>
                d.valid (v := ⟨u.1, by simpa [S, hr] using u.2⟩) (w := ⟨v.1, by simpa [S, hr] using v.2⟩)
                  huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
          else if hbi : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = r then
            let bi := Classical.choose hbi
            { toFun := fun v => Fin.cast (by simp [hr]) (cBit (w bi.1 bi.2) v.1)
              map_rel' := fun {u v} huv heq =>
                (cBit (w bi.1 bi.2)).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
          else
            { toFun := fun v => Fin.cast (by simp [hr]) (Classical.choice hF.crit.col v.1)
              map_rel' := fun {u v} huv heq =>
                (Classical.choice hF.crit.col).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
        have hcol := hword_col w r₀ S g SA
          (fun gi ii => by
            have hne := hbitCopy_ne_r₀ gi ii
            have hex : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = bitCopy gi ii := ⟨⟨gi, ii⟩, rfl⟩
            have hch : Classical.choose hex = ⟨gi, ii⟩ := hbitCopy_inj _ _ _ _ (Classical.choose_spec hex)
            refine ⟨Fin.cast (by simp [hne]) (colBit (w gi ii)), fun v hv heq => ?_⟩
            have hval : (cBit (w (Classical.choose hex).1 (Classical.choose hex).2) v).1 = (colBit (w gi ii)).1 := by
              simp only [g, dif_neg hne, dif_pos hex] at heq; exact Fin.mk.inj heq
            have hce : (cBit (w (Classical.choose hex).1 (Classical.choose hex).2) v).1 = (cBit (w gi ii) v).1 := by
              generalize Classical.choose hex = bi at hch ⊢; subst hch; rfl
            exact hcolBit (w gi ii) v (Fin.ext (hce.symm.trans hval)))
          (fun a' ha' hact' => by
            have hne_p : eP a' ≠ p := fun h => ha' (eP.injective h)
            have hL_ne : (eP a').2.1.1 ≠ p.2.1.1 := fun h => hne_p (hw_uniq (eP a') hact' h)
            rcases hd (eP a').2.1.1 (hw_inD (eP a') hact') hL_ne with ⟨col, hcol⟩
            refine ⟨Fin.cast (by simp) col, fun v hv heq => ?_⟩
            simp only [g, dif_pos rfl] at heq
            exact hcol ⟨v, by simpa [S] using hv⟩ (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)))
        refine colorable_induce_of_subset ?_ hcol
        rintro (q | a') h
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
          simp only [Set.mem_ofPred_eq, S]
          by_cases hq : q.1 = r₀
          · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact fun hv => h.1 (by congr 1; exact Prod.ext (hq.trans hzr.symm) hv)
          · simp [hq]
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
          exact fun heq => h.2 (by rw [Set.mem_singleton_iff.mp heq])
      · -- z is NOT in factor r₀: apply incidence at any y ∉ reqP p.L and restore y
        rcases hreqP_prop p.2.1.1 with ⟨y, hy⟩
        rcases hincP p.2.1.1 y hy with ⟨D, hLD, hDB, d, hd⟩
        let c₀ : F.Coloring (Fin T) := {
          toFun := fun v =>
            if hv : v = y then ⟨T - 1, by omega⟩
            else ⟨(d ⟨v, hv⟩).1, by have := (d ⟨v, hv⟩).2; omega⟩
          map_rel' := fun {u v} huv => by
            by_cases hu : u = y <;> by_cases hv : v = y
            · subst hu; subst hv; exact (F.loopless.irrefl _ huv).elim
            · simp only [dif_pos hu, dif_neg hv]; intro h
              have h1 := (d ⟨v, hv⟩).2; have h2 : T - 1 = (d ⟨v, hv⟩).1 := congrArg Fin.val h; omega
            · simp only [dif_neg hu, dif_pos hv]; intro h
              have h1 := (d ⟨u, hu⟩).2; have h2 : (d ⟨u, hu⟩).1 = T - 1 := congrArg Fin.val h; omega
            · simp only [dif_neg hu, dif_neg hv]; intro h
              exact d.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
                (Fin.ext (show (d ⟨u, hu⟩).1 = (d ⟨v, hv⟩).1 from Fin.mk.inj h))
        }
        have hc₀_srv : ∀ L' ∈ D, L' ≠ p.2.1.1 → ∃ col : Fin T, ∀ v : FV, c₀ v = col → v ∈ reqP L' := by
          intro L' hL' hne
          rcases hd L' hL' hne with ⟨col, hcol⟩
          refine ⟨⟨col.1, by omega⟩, fun v hv => ?_⟩
          have hce : c₀ v = if hv' : v = y then ⟨T - 1, by omega⟩ else ⟨(d ⟨v, hv'⟩).1, by have := (d ⟨v, hv'⟩).2; omega⟩ := rfl
          rw [hce] at hv
          by_cases hvy : v = y
          · rw [dif_pos hvy] at hv
            have h1 := col.2; have h2 : T - 1 = col.1 := congrArg Fin.val hv; omega
          · rw [dif_neg hvy] at hv
            exact hcol ⟨v, hvy⟩ (Fin.ext (show (d ⟨v, hvy⟩).1 = col.1 from Fin.mk.inj hv))
        by_cases hbi_z : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = z.1
        · rcases hbi_z with ⟨⟨gz, iz⟩, hz_eq⟩
          have hbit_mem : match fixBit p gz iz with | some bt => z.2 ∈ hF.part bt | none => True :=
            (hnbrP_bit p gz iz z.2).mp (by
              have := hz; rwa [show nbr a = nbrP p from rfl, show z = (bitCopy gz iz, z.2) from Prod.ext hz_eq.symm rfl] at this)
          have hbz : ∃ bz : Bool, (fixBit p gz iz = none ∨ fixBit p gz iz = some bz) ∧ z.2 ∈ hF.part bz := by
            cases hf : fixBit p gz iz with
            | some bt => exact ⟨bt, Or.inr rfl, by simpa [hf] using hbit_mem⟩
            | none =>
              have hun : z.2 ∈ hF.part false ∪ hF.part true := by rw [hF.cover]; trivial
              rcases hun with h | h
              · exact ⟨false, Or.inl rfl, h⟩
              · exact ⟨true, Or.inl rfl, h⟩
          rcases hbz with ⟨bz, hperm_z, hz_in⟩
          rcases hisolate p D hLD hDB gz iz bz hperm_z with ⟨w, hw_z, _, hw_inD, hw_uniq⟩
          rcases hF.del_class bz z.2 hz_in with ⟨dz, col_z, hcol_z⟩
          let S : Fin R → Set FV := fun r => if r = z.1 then {z.2}ᶜ else Set.univ
          let SA : Set (Fin mP) := {a}ᶜ
          let g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = z.1 then T - 1 else T)) := fun r =>
            if hr : r = z.1 then
              { toFun := fun v => Fin.cast (by simp [hr]) (dz ⟨v.1, by simpa [S, hr] using v.2⟩)
                map_rel' := fun {u v} huv heq =>
                  dz.valid (v := ⟨u.1, by simpa [S, hr] using u.2⟩) (w := ⟨v.1, by simpa [S, hr] using v.2⟩)
                    huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
            else if hr0 : r = r₀ then
              { toFun := fun v => Fin.cast (by simp [hr]) (c₀ v.1)
                map_rel' := fun {u v} huv heq =>
                  c₀.valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
            else if hbi : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = r then
              let bi := Classical.choose hbi
              { toFun := fun v => Fin.cast (by simp [hr]) (cBit (w bi.1 bi.2) v.1)
                map_rel' := fun {u v} huv heq =>
                  (cBit (w bi.1 bi.2)).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
            else
              { toFun := fun v => Fin.cast (by simp [hr]) (Classical.choice hF.crit.col v.1)
                map_rel' := fun {u v} huv heq =>
                  (Classical.choice hF.crit.col).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
          have hcol := hword_col w z.1 S g SA
            (fun gi ii => by
              by_cases hz_gi : bitCopy gi ii = z.1
              · have heq_bi : (⟨gi, ii⟩ : BitIdx) = ⟨gz, iz⟩ := hbitCopy_inj _ _ _ _ (hz_gi.trans hz_eq.symm)
                cases heq_bi
                refine ⟨Fin.cast (by simp [hz_gi]) col_z, fun v hv heq => ?_⟩
                simp only [g, dif_pos hz_gi] at heq
                rw [hw_z]
                exact hcol_z ⟨v, by simpa [S, hz_gi] using hv⟩ (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq))
              · have hne0 := hbitCopy_ne_r₀ gi ii
                have hex : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = bitCopy gi ii := ⟨⟨gi, ii⟩, rfl⟩
                have hch : Classical.choose hex = ⟨gi, ii⟩ := hbitCopy_inj _ _ _ _ (Classical.choose_spec hex)
                refine ⟨Fin.cast (by simp [hz_gi]) (colBit (w gi ii)), fun v hv heq => ?_⟩
                simp only [g, dif_neg hz_gi, dif_neg hne0, dif_pos hex] at heq
                have hc_eq : T = (if bitCopy gi ii = z.1 then T - 1 else T) := by simp [hz_gi]
                have hgen : ∀ (bi : BitIdx), bi = ⟨gi, ii⟩ →
                    Fin.cast hc_eq (cBit (w bi.1 bi.2) v) =
                    Fin.cast hc_eq (colBit (w gi ii)) → v ∈ hF.part (w gi ii) := by
                  rintro bi rfl hbi
                  exact hcolBit (w gi ii) v (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj hbi))
                exact hgen (Classical.choose hex) hch heq)
            (fun a' ha' hact' => by
              have hne_p : eP a' ≠ p := fun h => ha' (eP.injective h)
              have hL_ne : (eP a').2.1.1 ≠ p.2.1.1 := fun h => hne_p (hw_uniq (eP a') hact' h)
              rcases hc₀_srv (eP a').2.1.1 (hw_inD (eP a') hact') hL_ne with ⟨col, hcol⟩
              refine ⟨Fin.cast (by simp [Ne.symm hzr]) col, fun v hv heq => ?_⟩
              simp only [g, dif_neg (Ne.symm hzr), dif_pos rfl] at heq
              exact hcol v (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)))
          refine colorable_induce_of_subset ?_ hcol
          rintro (q | a') h
          · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
            simp only [Set.mem_ofPred_eq, S]
            by_cases hq : q.1 = z.1
            · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
              exact fun hv => h.1 (by congr 1; exact Prod.ext hq hv)
            · simp [hq]
          · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
            exact fun heq => h.2 (by rw [Set.mem_singleton_iff.mp heq])
        · -- z is in a surplus factor
          let gz0 : Fin b := ⟨0, hb⟩
          let iz0 : Fin (kg gz0) := ⟨0, hkg_pos gz0⟩
          let vz0 : Bool := (fixBit p gz0 iz0).getD false
          have hperm0 : fixBit p gz0 iz0 = none ∨ fixBit p gz0 iz0 = some vz0 := by
            cases h : fixBit p gz0 iz0 <;> simp [vz0, h]
          rcases hisolate p D hLD hDB gz0 iz0 vz0 hperm0 with ⟨w, _, _, hw_inD, hw_uniq⟩
          rcases hF.crit.del_vtx z.2 with ⟨dz⟩
          let S : Fin R → Set FV := fun r => if r = z.1 then {z.2}ᶜ else Set.univ
          let SA : Set (Fin mP) := {a}ᶜ
          let g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = z.1 then T - 1 else T)) := fun r =>
            if hr : r = z.1 then
              { toFun := fun v => Fin.cast (by simp [hr]) (dz ⟨v.1, by simpa [S, hr] using v.2⟩)
                map_rel' := fun {u v} huv heq =>
                  dz.valid (v := ⟨u.1, by simpa [S, hr] using u.2⟩) (w := ⟨v.1, by simpa [S, hr] using v.2⟩)
                    huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
            else if hr0 : r = r₀ then
              { toFun := fun v => Fin.cast (by simp [hr]) (c₀ v.1)
                map_rel' := fun {u v} huv heq =>
                  c₀.valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
            else if hbi : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = r then
              let bi := Classical.choose hbi
              { toFun := fun v => Fin.cast (by simp [hr]) (cBit (w bi.1 bi.2) v.1)
                map_rel' := fun {u v} huv heq =>
                  (cBit (w bi.1 bi.2)).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
            else
              { toFun := fun v => Fin.cast (by simp [hr]) (Classical.choice hF.crit.col v.1)
                map_rel' := fun {u v} huv heq =>
                  (Classical.choice hF.crit.col).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
          have hcol := hword_col w z.1 S g SA
            (fun gi ii => by
              have hz_gi : bitCopy gi ii ≠ z.1 := fun h => hbi_z ⟨⟨gi, ii⟩, h⟩
              have hne0 := hbitCopy_ne_r₀ gi ii
              have hex : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = bitCopy gi ii := ⟨⟨gi, ii⟩, rfl⟩
              have hch : Classical.choose hex = ⟨gi, ii⟩ := hbitCopy_inj _ _ _ _ (Classical.choose_spec hex)
              refine ⟨Fin.cast (by simp [hz_gi]) (colBit (w gi ii)), fun v hv heq => ?_⟩
              have hval : (cBit (w (Classical.choose hex).1 (Classical.choose hex).2) v).1 = (colBit (w gi ii)).1 := by
                simp only [g, dif_neg hz_gi, dif_neg hne0, dif_pos hex] at heq; exact Fin.mk.inj heq
              have hce : (cBit (w (Classical.choose hex).1 (Classical.choose hex).2) v).1 = (cBit (w gi ii) v).1 := by
                generalize Classical.choose hex = bi at hch ⊢; subst hch; rfl
              exact hcolBit (w gi ii) v (Fin.ext (hce.symm.trans hval)))
            (fun a' ha' hact' => by
              have hne_p : eP a' ≠ p := fun h => ha' (eP.injective h)
              have hL_ne : (eP a').2.1.1 ≠ p.2.1.1 := fun h => hne_p (hw_uniq (eP a') hact' h)
              rcases hc₀_srv (eP a').2.1.1 (hw_inD (eP a') hact') hL_ne with ⟨col, hcol⟩
              refine ⟨Fin.cast (by simp [Ne.symm hzr]) col, fun v hv heq => ?_⟩
              simp only [g, dif_neg (Ne.symm hzr), dif_pos rfl] at heq
              exact hcol v (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)))
          refine colorable_induce_of_subset ?_ hcol
          rintro (q | a') h
          · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
            simp only [Set.mem_ofPred_eq, S]
            by_cases hq : q.1 = z.1
            · simp only [hq, ite_true, Set.mem_compl_iff, Set.mem_singleton_iff]
              exact fun hv => h.1 (by congr 1; exact Prod.ext hq hv)
            · simp [hq]
          · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
            exact fun heq => h.2 (by rw [Set.mem_singleton_iff.mp heq])
  }
  -- Target coloring: ((addStable (joinPow R F) nbr) - (r₀ '' X)) is (R * T - 1)-colorable!
  refine ⟨ext, ?_⟩
  rcases htgtP with ⟨D, hDB, d, hd⟩
  rcases hword_transversal D hDB with ⟨w, hw_D⟩
  let S : Fin R → Set FV := fun r => if r = r₀ then (X : Set FV)ᶜ else Set.univ
  let SA : Set (Fin mP) := Set.univ
  let g : ∀ r : Fin R, (F.induce (S r)).Coloring (Fin (if r = r₀ then T - 1 else T)) := fun r =>
    if hr : r = r₀ then
      { toFun := fun v => Fin.cast (by simp [hr]) (d ⟨v.1, by simpa [S, hr] using v.2⟩)
        map_rel' := fun {u v} huv heq =>
          d.valid (v := ⟨u.1, by simpa [S, hr] using u.2⟩) (w := ⟨v.1, by simpa [S, hr] using v.2⟩)
            huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
    else if hbi : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = r then
      let bi := Classical.choose hbi
      { toFun := fun v => Fin.cast (by simp [hr]) (cBit (w bi.1 bi.2) v.1)
        map_rel' := fun {u v} huv heq =>
          (cBit (w bi.1 bi.2)).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
    else
      { toFun := fun v => Fin.cast (by simp [hr]) (Classical.choice hF.crit.col v.1)
        map_rel' := fun {u v} huv heq =>
          (Classical.choice hF.crit.col).valid huv (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)) }
  have hcol := hword_col w r₀ S g SA
    (fun gi ii => by
      have hne := hbitCopy_ne_r₀ gi ii
      have hex : ∃ bi : BitIdx, bitCopy bi.1 bi.2 = bitCopy gi ii := ⟨⟨gi, ii⟩, rfl⟩
      have hch : Classical.choose hex = ⟨gi, ii⟩ := hbitCopy_inj _ _ _ _ (Classical.choose_spec hex)
      refine ⟨Fin.cast (by simp [hne]) (colBit (w gi ii)), fun v hv heq => ?_⟩
      simp only [g, dif_neg hne, dif_pos hex] at heq
      have hc_eq : T = (if bitCopy gi ii = r₀ then T - 1 else T) := by simp [hne]
      have hgen : ∀ (bi : BitIdx), bi = ⟨gi, ii⟩ →
          Fin.cast hc_eq (cBit (w bi.1 bi.2) v) =
          Fin.cast hc_eq (colBit (w gi ii)) → v ∈ hF.part (w gi ii) := by
        rintro bi rfl hbi
        exact hcolBit (w gi ii) v (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj hbi))
      exact hgen (Classical.choose hex) hch heq)
    (fun a' _ hact' => by
      rcases hd (eP a').2.1.1 (hw_D (eP a') hact') with ⟨col, hcol⟩
      refine ⟨Fin.cast (by simp) col, fun v hv heq => ?_⟩
      simp only [g, dif_pos rfl] at heq
      exact hcol ⟨v, by simpa [S] using hv⟩ (Fin.ext (by simpa [Fin.val_cast] using Fin.mk.inj heq)))
  refine colorable_induce_of_subset ?_ hcol
  rintro (q | a') h
  · change q.2 ∈ (if q.1 = r₀ then (X : Set FV)ᶜ else Set.univ)
    by_cases hq : q.1 = r₀
    · rw [if_pos hq]; intro hv; apply h; exact ⟨(r₀, q.2), ⟨q.2, hv, rfl⟩, congrArg Sum.inl (Prod.ext hq.symm rfl)⟩
    · rw [if_neg hq]; trivial
  · trivial

end Mod_Ext

section Mod_Special

open SimpleGraph Finset

/-- Section 5 parameters for unmarked case. -/
def specP (d : ℕ) : ℕ := 3 ^ (d - 1)
def specS (d : ℕ) : ℕ := 9 * specP d
def specT (d : ℕ) : ℕ := 10 * specP d
def specF (d : ℕ) : ℕ := 6 * d + 3
def specQ (d : ℕ) : ℕ := 5 * d

abbrev BlockV (d : ℕ) := Fin d → ZMod 3

/-- The `2d + 1` linear forms on `𝔽_3^d`: `x_i`, `x_i + x_{i+1}`, `∑ x_i`. -/
abbrev FormIdx (d : ℕ) := (Fin d ⊕ Fin d) ⊕ Unit
abbrev SpecIdx (d : ℕ) := FormIdx d × ZMod 3

def formLin (d : ℕ) (hd : 0 < d) : FormIdx d → (BlockV d →ₗ[ZMod 3] ZMod 3)
  | Sum.inl (Sum.inl i) => LinearMap.proj i
  | Sum.inl (Sum.inr i) =>
    { toFun := fun x => x i + x ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | Sum.inr () => ∑ i : Fin d, LinearMap.proj i

lemma formLin_apply_single (d : ℕ) (hd : 0 < d) (φ : FormIdx d) (j : Fin d) (c : ZMod 3) :
    formLin d hd φ (Pi.single j c) =
      match φ with
      | Sum.inl (Sum.inl i) => if j = i then c else 0
      | Sum.inl (Sum.inr i) =>
        (if j = i then c else 0) + (if j = ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩ then c else 0)
      | Sum.inr () => c := by
  cases φ with
  | inl s =>
    cases s with
    | inl i => simp [formLin, LinearMap.proj_apply, Pi.single_apply, eq_comm]
    | inr i => simp [formLin, Pi.single_apply, eq_comm]
  | inr u =>
    cases u
    simp only [formLin, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, Pi.single_apply]
    simp

lemma card_specIdx (d : ℕ) : Fintype.card (SpecIdx d) = specF d := by
  simp only [SpecIdx, FormIdx, specF, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, ZMod.card]
  ring

lemma card_blockV (d : ℕ) (hd : 1 ≤ d) : Fintype.card (BlockV d) = 3 * specP d := by
  simp only [BlockV, specP, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have : d = (d - 1) + 1 := by omega
  conv_lhs => rw [this, pow_succ]
  ring

def specSet (d : ℕ) (hd : 0 < d) (σ : SpecIdx d) : Finset (BlockV d) :=
  Finset.univ.filter (fun x => formLin d hd σ.1 x = σ.2)

/-- Each linear form is surjective onto `ZMod 3`, so each special set has size `3^(d-1) = p`. -/
lemma specSet_card (d : ℕ) (hd : 2 ≤ d) (σ : SpecIdx d) :
    (specSet d (by omega) σ).card = specP d := by
  classical
  let f := formLin d (by omega) σ.1
  have hsurj : Function.Surjective f := by
    intro c
    cases hφ : σ.1 with
    | inl s =>
      cases s with
      | inl i => exact ⟨Pi.single i c, by simp [f, hφ, formLin_apply_single]⟩
      | inr i =>
        refine ⟨Pi.single i c, ?_⟩
        have hne : i ≠ ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
          intro h; have hval : i.1 = (i.1 + 1) % d := congrArg Fin.val h
          by_cases hlast : i.1 + 1 = d
          · rw [hlast, Nat.mod_self] at hval; have := i.2; omega
          · rw [Nat.mod_eq_of_lt (by have := i.2; omega)] at hval; omega
        simp [f, hφ, formLin_apply_single, hne]
    | inr u => cases u; exact ⟨Pi.single ⟨0, by omega⟩ c, by simp [f, hφ, formLin_apply_single]⟩
  have hker : Fintype.card (LinearMap.ker f) = specP d := by
    have hprod : Fintype.card (BlockV d) = Fintype.card (LinearMap.range f) * Fintype.card (LinearMap.ker f) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f),
          Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv, mul_comm]
    have hrng : Fintype.card (LinearMap.range f) = 3 := by
      have heq : Fintype.card (LinearMap.range f) = Fintype.card (⊤ : Submodule (ZMod 3) (ZMod 3)) :=
        Fintype.card_congr (LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.mpr hsurj)).toEquiv
      rw [heq]; simp [ZMod.card]
    rw [card_blockV d (by omega), hrng] at hprod; omega
  rcases hsurj σ.2 with ⟨x₀, hx₀⟩
  rw [show (specSet d (by omega) σ).card = Fintype.card (specSet d (by omega) σ) from (Fintype.card_coe _).symm, ← hker]
  let e : ↥(specSet d (by omega) σ) ≃ ↥(LinearMap.ker f) := {
    toFun := fun x => ⟨x.1 - x₀, LinearMap.mem_ker.mpr (by
      have hx := (Finset.mem_filter.mp x.2).2
      rw [map_sub, hx, hx₀, sub_self])⟩
    invFun := fun k => ⟨x₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      show f (x₀ + k.1) = σ.2; rw [map_add, hx₀, LinearMap.mem_ker.mp k.2, add_zero]⟩⟩
    left_inv := fun x => Subtype.ext (by ext j; dsimp; ring)
    right_inv := fun k => Subtype.ext (by ext j; dsimp; ring)
  }
  exact Fintype.card_congr e

/-- Clean pairwise linear independence for `d ≥ 4`: for `φ₁ ≠ φ₂`, `∃ u v, (φ₁ u, φ₂ u) = (1, 0)` and `(0, 1)`. -/
lemma formLin_indep (d : ℕ) (hd : 4 ≤ d) {φ₁ φ₂ : FormIdx d} (hne : φ₁ ≠ φ₂) :
    ∃ u v : BlockV d,
      formLin d (by omega) φ₁ u = 1 ∧ formLin d (by omega) φ₂ u = 0 ∧
      formLin d (by omega) φ₁ v = 0 ∧ formLin d (by omega) φ₂ v = 1 := by
  have hd0 : 0 < d := by omega
  let nxt : Fin d → Fin d := fun i => ⟨(i.1 + 1) % d, Nat.mod_lt _ hd0⟩
  have hnxt_ne : ∀ i : Fin d, nxt i ≠ i := by
    intro i h; have := congrArg Fin.val h
    dsimp [nxt] at this
    by_cases hl : i.1 + 1 = d
    · rw [hl, Nat.mod_self] at this; omega
    · rw [Nat.mod_eq_of_lt (by have := i.2; omega)] at this; omega
  have hnxt_inj : Function.Injective nxt := by
    intro i j h; have hv : (i.1 + 1) % d = (j.1 + 1) % d := congrArg Fin.val h
    apply Fin.ext
    by_cases hi : i.1 + 1 = d <;> by_cases hj : j.1 + 1 = d
    · omega
    · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by have := j.2; omega)] at hv; omega
    · rw [hj, Nat.mod_self, Nat.mod_eq_of_lt (by have := i.2; omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by have := i.2; omega), Nat.mod_eq_of_lt (by have := j.2; omega)] at hv; omega
  have hpick_outside : ∀ s : Finset (Fin d), s.card < d → ∃ k : Fin d, k ∉ s := by
    intro s hs; by_contra hall; push Not at hall
    have := Finset.card_le_card (show Finset.univ ⊆ s from fun x _ => hall x)
    simp at this; omega
  -- Helper: symmetric case
  suffices h : ∀ a b : FormIdx d, a ≠ b →
      (∃ u : BlockV d, formLin d hd0 a u = 1 ∧ formLin d hd0 b u = 0) by
    rcases h φ₁ φ₂ hne with ⟨u, h1, h2⟩
    rcases h φ₂ φ₁ hne.symm with ⟨v, h3, h4⟩
    -- Adjust u by subtracting (φ₂ u) already 0, wait: we want (1, 0) and (0, 1) directly — already got both!
    exact ⟨u, v, h1, h2, h4, h3⟩
  intro a b hab
  cases a with
  | inl sa =>
    cases sa with
    | inl i =>
      cases b with
      | inl sb =>
        cases sb with
        | inl j =>
          have hij : i ≠ j := fun h => hab (by rw [h])
          exact ⟨Pi.single i 1, by simp [formLin_apply_single, hij]⟩
        | inr j =>
          by_cases h1 : i = j
          · subst h1
            refine ⟨Pi.single i 1 - Pi.single (nxt i) 1, ?_, ?_⟩
            · simp [map_sub, formLin_apply_single, hnxt_ne i]
            · simp [map_sub, formLin_apply_single, nxt, hnxt_ne i, (hnxt_ne i).symm]
          · by_cases h2 : i = nxt j
            · subst h2
              refine ⟨Pi.single (nxt j) 1 - Pi.single j 1, ?_, ?_⟩
              · simp [map_sub, formLin_apply_single, hnxt_ne j, (hnxt_ne j).symm]
              · simp [map_sub, formLin_apply_single, nxt, hnxt_ne j, (hnxt_ne j).symm]
            · exact ⟨Pi.single i 1, by simp [formLin_apply_single, nxt, h1, h2]⟩
      | inr ub =>
        cases ub
        exact ⟨Pi.single i 1 - Pi.single (nxt i) 1,
          by simp [map_sub, formLin_apply_single, hnxt_ne i, (hnxt_ne i).symm],
          by simp [map_sub, formLin_apply_single]⟩
    | inr i =>
      cases b with
      | inl sb =>
        cases sb with
        | inl j =>
          by_cases h1 : j = i
          · subst j; exact ⟨Pi.single (nxt i) 1,
              by simp [formLin_apply_single, nxt, hnxt_ne i],
              by simp [formLin_apply_single, hnxt_ne i]⟩
          · exact ⟨Pi.single i 1,
              by simp [formLin_apply_single, show i ≠ ⟨(i.1 + 1) % d, Nat.mod_lt _ hd0⟩ from (hnxt_ne i).symm],
              by simp [formLin_apply_single, Ne.symm h1]⟩
        | inr j =>
          have hij : i ≠ j := fun h => hab (by rw [h])
          by_cases h1 : i = nxt j
          · refine ⟨Pi.single (nxt i) 1, ?_, ?_⟩
            · simp [formLin_apply_single, nxt, hnxt_ne i]
            · have hne1 : nxt i ≠ j := by
                intro heq
                have hv1 : i.1 = (j.1 + 1) % d := congrArg Fin.val h1
                have hv2 : (i.1 + 1) % d = j.1 := congrArg Fin.val heq
                have hi2 := i.2; have hj2 := j.2
                by_cases hj1 : j.1 + 1 = d
                · rw [hj1, Nat.mod_self] at hv1
                  rw [hv1, Nat.mod_eq_of_lt (by omega)] at hv2; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at hv1
                  by_cases hi1 : i.1 + 1 = d
                  · rw [hi1, Nat.mod_self] at hv2; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
              have hne2 : nxt i ≠ nxt j := fun h => hij (hnxt_inj h)
              simp [formLin_apply_single, nxt, hne1, hne2]
          · refine ⟨Pi.single i 1, ?_, ?_⟩
            · simp [formLin_apply_single, nxt, show i ≠ ⟨(i.1 + 1) % d, Nat.mod_lt _ hd0⟩ from (hnxt_ne i).symm]
            · simp [formLin_apply_single, nxt, hij, h1, show i ≠ j from hij]
      | inr ub =>
        cases ub
        rcases hpick_outside {i, nxt i} (by have := Finset.card_le_two (a := i) (b := nxt i); omega) with ⟨k, hk⟩
        have hki : k ≠ i := fun h => hk (by simp [h])
        have hkn : k ≠ nxt i := fun h => hk (by simp [h])
        exact ⟨Pi.single i 1 - Pi.single k 1,
          by simp [map_sub, formLin_apply_single, nxt, hki, hkn, (hnxt_ne i).symm],
          by simp [map_sub, formLin_apply_single]⟩
  | inr ua =>
    cases ua
    cases b with
    | inl sb =>
      cases sb with
      | inl j => exact ⟨Pi.single (nxt j) 1,
          by simp [formLin_apply_single],
          by simp [formLin_apply_single, hnxt_ne j]⟩
      | inr j =>
        rcases hpick_outside {j, nxt j} (by have := Finset.card_le_two (a := j) (b := nxt j); omega) with ⟨k, hk⟩
        have hkj : k ≠ j := fun h => hk (by simp [h])
        have hkn : k ≠ nxt j := fun h => hk (by simp [h])
        exact ⟨Pi.single k 1,
          by simp [formLin_apply_single],
          by simp [formLin_apply_single, nxt, hkj, hkn]⟩
    | inr ub => cases ub; exact (hab rfl).elim

/-- Distinct special sets intersect in at most `p / 3` vertices (`3 * |S₁ ∩ S₂| ≤ p`). -/
lemma specSet_inter_le (d : ℕ) (hd : 4 ≤ d) {σ₁ σ₂ : SpecIdx d} (hne : σ₁ ≠ σ₂) :
    3 * (specSet d (by omega) σ₁ ∩ specSet d (by omega) σ₂).card ≤ specP d := by
  have hd0 : 0 < d := by omega
  by_cases hφ : σ₁.1 = σ₂.1
  · have hc : σ₁.2 ≠ σ₂.2 := fun h => hne (Prod.ext hφ h)
    have hemp : specSet d hd0 σ₁ ∩ specSet d hd0 σ₂ = ∅ := by
      ext x; simp only [specSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; rw [hφ] at h1; exact hc (h1.symm.trans h2)
    rw [hemp]; simp
  · rcases formLin_indep d hd hφ with ⟨u, v, hu1, hu2, hv1, hv2⟩
    classical
    let F : BlockV d →ₗ[ZMod 3] (ZMod 3 × ZMod 3) := (formLin d hd0 σ₁.1).prod (formLin d hd0 σ₂.1)
    have hsurj : Function.Surjective F := fun ⟨c1, c2⟩ =>
      ⟨c1 • u + c2 • v, by
        ext
        · simp [F, map_add, map_smul, hu1, hv1]
        · simp [F, map_add, map_smul, hu2, hv2]⟩
    have hker : 9 * Fintype.card (LinearMap.ker F) = 3 * specP d := by
      have hprod : Fintype.card (BlockV d) = Fintype.card (LinearMap.range F) * Fintype.card (LinearMap.ker F) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker F),
            Nat.card_congr (LinearMap.quotKerEquivRange F).toEquiv, mul_comm]
      have hrng : Fintype.card (LinearMap.range F) = 9 := by
        have heq : Fintype.card (LinearMap.range F) = Fintype.card (⊤ : Submodule (ZMod 3) (ZMod 3 × ZMod 3)) :=
          Fintype.card_congr (LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.mpr hsurj)).toEquiv
        rw [heq]; simp [ZMod.card]
      rw [card_blockV d (by omega), hrng] at hprod; omega
    rcases hsurj (σ₁.2, σ₂.2) with ⟨x₀, hx₀⟩
    have h10 : formLin d hd0 σ₁.1 x₀ = σ₁.2 := congrArg Prod.fst hx₀
    have h20 : formLin d hd0 σ₂.1 x₀ = σ₂.2 := congrArg Prod.snd hx₀
    have hcard : (specSet d hd0 σ₁ ∩ specSet d hd0 σ₂).card = Fintype.card (LinearMap.ker F) := by
      rw [show (specSet d hd0 σ₁ ∩ specSet d hd0 σ₂).card =
            Fintype.card ↥(specSet d hd0 σ₁ ∩ specSet d hd0 σ₂) from (Fintype.card_coe _).symm]
      refine Fintype.card_congr {
        toFun := fun x => ⟨x.1 - x₀, by
          have hx := Finset.mem_inter.mp x.2
          have h1 := (Finset.mem_filter.mp hx.1).2
          have h2 := (Finset.mem_filter.mp hx.2).2
          show F (x.1 - x₀) = 0
          ext <;> simp [F, map_sub, h1, h2, h10, h20]⟩
        invFun := fun k => ⟨x₀ + k.1, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hk : F k.1 = 0 := k.2
              show formLin d hd0 σ₁.1 (x₀ + k.1) = σ₁.2
              rw [map_add, h10, show formLin d hd0 σ₁.1 k.1 = 0 from congrArg Prod.fst hk, add_zero]⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hk : F k.1 = 0 := k.2
              show formLin d hd0 σ₂.1 (x₀ + k.1) = σ₂.2
              rw [map_add, h20, show formLin d hd0 σ₂.1 k.1 = 0 from congrArg Prod.snd hk, add_zero]⟩⟩⟩
        left_inv := fun x => Subtype.ext (by ext j; dsimp; ring)
        right_inv := fun k => Subtype.ext (by ext j; dsimp; ring)
      }
    rw [hcard]; omega

/-- Any two distinct vertices in a block are separated by at least `4` special sets. -/
lemma specSet_sep_four (d : ℕ) (hd : 4 ≤ d) {z w : BlockV d} (hzw : z ≠ w) :
    4 ≤ (Finset.univ.filter (fun σ : SpecIdx d => z ∈ specSet d (by omega) σ ∧ w ∉ specSet d (by omega) σ)).card := by
  have hd0 : 0 < d := by omega
  let Δ : BlockV d := z - w
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hzw
  let diffForms : Finset (FormIdx d) := Finset.univ.filter (fun φ => formLin d hd0 φ Δ ≠ 0)
  have hle : diffForms.card ≤
      (Finset.univ.filter (fun σ : SpecIdx d => z ∈ specSet d hd0 σ ∧ w ∉ specSet d hd0 σ)).card := by
    refine Finset.card_le_card_of_injOn (fun φ => (φ, formLin d hd0 φ z)) ?_ ?_
    · intro φ hφ
      have hne0 := (Finset.mem_filter.mp hφ).2
      simp only [Finset.mem_coe, specSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hw; apply hne0
      show formLin d hd0 φ (z - w) = 0; rw [map_sub, hw, sub_self]
    · intro _ _ _ _ h; exact congrArg Prod.fst h
  refine le_trans ?_ hle
  let nz : Finset (Fin d) := Finset.univ.filter (fun i => Δ i ≠ 0)
  have hnz_ne : nz.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hΔ; ext i
    by_contra hi; have : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [h] at this; exact Finset.notMem_empty _ this
  let nxt : Fin d → Fin d := fun i => ⟨(i.1 + 1) % d, Nat.mod_lt _ hd0⟩
  let prv : Fin d → Fin d := fun i => ⟨(i.1 + d - 1) % d, Nat.mod_lt _ hd0⟩
  have hnxt_prv : ∀ i : Fin d, nxt (prv i) = i := by
    intro i; apply Fin.ext; dsimp [nxt, prv]
    have := i.2
    by_cases h0 : i.1 = 0
    · simp [h0, show d - 1 + 1 = d by omega]
    · have : (i.1 + d - 1) % d = i.1 - 1 := by
        have h1 : i.1 + d - 1 = (i.1 - 1) + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hnxt_ne : ∀ i : Fin d, nxt i ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp [nxt] at this
    by_cases hl : i.1 + 1 = d
    · rw [hl, Nat.mod_self] at this; omega
    · rw [Nat.mod_eq_of_lt (by have := i.2; omega)] at this; omega
  by_cases h1 : nz.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
    have hi_mem : i ∈ nz := by rw [hi]; exact Finset.mem_singleton_self i
    have hΔi : Δ i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hΔo : ∀ j : Fin d, j ≠ i → Δ j = 0 := by
      intro j hj; by_contra hne0
      have : j ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩
      rw [hi, Finset.mem_singleton] at this; exact hj this
    have hpi_ne : prv i ≠ i := fun h => hnxt_ne i (by have := hnxt_prv i; rw [h] at this; exact this)
    let four : Finset (FormIdx d) :=
      {Sum.inl (Sum.inl i), Sum.inl (Sum.inr i), Sum.inl (Sum.inr (prv i)), Sum.inr ()}
    have hcard4 : four.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp [hpi_ne.symm]),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    rw [← hcard4]
    refine Finset.card_le_card fun φ hφ => ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · simpa [formLin] using hΔi
    · show Δ i + Δ (nxt i) ≠ 0; rw [hΔo (nxt i) (hnxt_ne i), add_zero]; exact hΔi
    · show Δ (prv i) + Δ (nxt (prv i)) ≠ 0; rw [hnxt_prv, hΔo (prv i) hpi_ne, zero_add]; exact hΔi
    · simp only [formLin, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => hΔo j hj) (fun h => (h (Finset.mem_univ _)).elim)]
      exact hΔi
  · by_cases h4 : 4 ≤ nz.card
    · refine h4.trans (Finset.card_le_card_of_injOn (fun i => Sum.inl (Sum.inl i)) ?_ ?_)
      · intro i hi
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [formLin] using (Finset.mem_filter.mp hi).2⟩)
      · intro _ _ _ _ h; exact Sum.inl.inj (Sum.inl.inj h)
    · -- 2 ≤ nz.card ≤ 3 < d, so there are at least 2 boundary edges (a ∈ nz, nxt a ∉ nz) and (b ∉ nz, nxt b ∈ nz)
      have hnz_lt : nz.card < d := by omega
      have hnz_ge2 : 2 ≤ nz.card := by have := Finset.card_pos.mpr hnz_ne; omega
      have hex_out : ∃ a ∈ nz, nxt a ∉ nz := by
        by_contra hall; push Not at hall
        rcases hnz_ne with ⟨i₀, hi₀⟩
        have hall_m : ∀ k : ℕ, (⟨(i₀.1 + k) % d, Nat.mod_lt _ hd0⟩ : Fin d) ∈ nz := by
          intro k; induction k with
          | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hi₀
          | succ k ih =>
            have : (⟨(i₀.1 + (k + 1)) % d, Nat.mod_lt _ hd0⟩ : Fin d) =
                nxt ⟨(i₀.1 + k) % d, Nat.mod_lt _ hd0⟩ := by
              apply Fin.ext; dsimp [nxt]; rw [Nat.mod_add_mod, add_assoc]
            rw [this]; exact hall _ ih
        have huniv : nz = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true]
          have hm := hall_m ((j.1 + d - i₀.1) % d)
          convert hm using 1; apply Fin.ext; dsimp
          rw [Nat.add_mod_mod]
          have h1 : i₀.1 + (j.1 + d - i₀.1) = j.1 + d := by have := i₀.2; have := j.2; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hnz_lt; omega
      have hex_in : ∃ b, b ∉ nz ∧ nxt b ∈ nz := by
        by_contra hall; push Not at hall
        rcases hnz_ne with ⟨i₀, hi₀⟩
        have hall_m : ∀ k : ℕ, (⟨(i₀.1 + k * (d - 1)) % d, Nat.mod_lt _ hd0⟩ : Fin d) ∈ nz := by
          intro k; induction k with
          | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hi₀
          | succ k ih =>
            set cur : Fin d := ⟨(i₀.1 + k * (d - 1)) % d, Nat.mod_lt _ hd0⟩
            by_contra hnot
            have hnxt : nxt cur = cur := by exfalso; exact hnot (by
              have : nxt (prv cur) = cur := hnxt_prv cur
              by_contra _; exact absurd ih (by
                intro ih'
                have hprv : prv cur = ⟨(i₀.1 + (k + 1) * (d - 1)) % d, Nat.mod_lt _ hd0⟩ := by
                  apply Fin.ext; dsimp [prv, cur]
                  have h1 : (i₀.1 + k * (d - 1)) % d + d - 1 = (i₀.1 + k * (d - 1)) % d + (d - 1) := by omega
                  rw [h1, Nat.mod_add_mod]; ring_nf
                exact absurd (this ▸ ih') (by rw [hprv]; exact fun h => hnot (by
                  by_contra h'; exact hall _ h' h))))
            exact hnxt_ne cur hnxt
        have huniv : nz = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true]
          have hm := hall_m ((i₀.1 + d - j.1) % d)
          convert hm using 1; apply Fin.ext; dsimp
          have := i₀.2; have := j.2
          have h1 : (i₀.1 + (i₀.1 + d - j.1) % d * (d - 1)) % d = j.1 := by
            have hmod := Nat.mod_eq_sub_mod (by omega : d ≤ i₀.1 + d)
            zify [show j.1 ≤ i₀.1 + d by omega, show 1 ≤ d by omega]
            have : ((i₀.1 : ℤ) + ((i₀.1 : ℤ) + d - j.1) % d * (d - 1)) % d = j.1 := by
              rw [Int.add_emod, Int.mul_emod, Int.emod_emod]
              have hd1 : ((d : ℤ) - 1) % d = -1 % d := by
                have : (d : ℤ) - 1 = -1 + d := by ring
                rw [this, Int.add_emod_right]
              rw [hd1, ← Int.mul_emod, ← Int.add_emod]
              have : (i₀.1 : ℤ) + ((i₀.1 : ℤ) + d - j.1) * (-1) = (j.1 : ℤ) - d := by ring
              rw [this, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          exact h1.symm
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hnz_lt; omega
      rcases hex_out with ⟨a, ha_in, ha_out⟩
      rcases hex_in with ⟨b, hb_out, hb_in⟩
      have hab : a ≠ b := fun h => hb_out (h ▸ ha_in)
      have ha_diff : Sum.inl (Sum.inr a) ∈ diffForms := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [formLin, LinearMap.coe_mk, AddHom.coe_mk]
        change Δ a + Δ (nxt a) ≠ 0
        have h0 : Δ (nxt a) = 0 := by by_contra h; exact ha_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [h0, add_zero]; exact (Finset.mem_filter.mp ha_in).2
      have hb_diff : Sum.inl (Sum.inr b) ∈ diffForms := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [formLin, LinearMap.coe_mk, AddHom.coe_mk]
        change Δ b + Δ (nxt b) ≠ 0
        have h0 : Δ b = 0 := by by_contra h; exact hb_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [h0, zero_add]; exact (Finset.mem_filter.mp hb_in).2
      let S1 : Finset (FormIdx d) := nz.image (fun i => Sum.inl (Sum.inl i))
      let S2 : Finset (FormIdx d) := {Sum.inl (Sum.inr a), Sum.inl (Sum.inr b)}
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
        simp [S2] at hx2
      have hsub : S1 ∪ S2 ⊆ diffForms := by
        intro x hx; rcases Finset.mem_union.mp hx with h1' | h2'
        · rcases Finset.mem_image.mp h1' with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [formLin] using (Finset.mem_filter.mp hi).2⟩
        · simp only [S2, Finset.mem_insert, Finset.mem_singleton] at h2'
          rcases h2' with rfl | rfl <;> assumption
      have hcard1 : S1.card = nz.card := Finset.card_image_of_injective _ fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
      have hcard2 : S2.card = 2 := Finset.card_pair fun h => hab (Sum.inr.inj (Sum.inl.inj h))
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at this
      omega

/-- The interface structure provided by Lemma 5.1 (proved in Section 6). -/
structure PhaseData (d m : ℕ) (hd : 4 ≤ d) where
  F : SimpleGraph (Fin m × BlockV d)
  typeOf : Fin m → Bool
  binOf : (Fin m × SpecIdx d) → Fin m × BlockV d → Option (Fin (specS d))
  wit : (Fin m × SpecIdx d) → Fin (specS d) → Finset (Fin m × BlockV d)
  -- Special sets of a phase
  bin_none_iff : ∀ π v, binOf π v = none ↔ v.1 = π.1 ∧ v.2 ∈ specSet d (by omega) π.2
  bin_inj_block : ∀ π u v c, binOf π u = some c → binOf π v = some c → u.1 = v.1 → u = v
  -- Adjacency: distinct vertices are adjacent iff they never share a bin
  adj_iff : ∀ u v, F.Adj u v ↔ u ≠ v ∧ ∀ π c, ¬ (binOf π u = some c ∧ binOf π v = some c)
  -- Witnesses
  wit_sub : ∀ π c, ∀ v ∈ wit π c, binOf π v = some c
  wit_card : ∀ π c, (wit π c).card = specQ d
  wit_types : ∀ π c (bt : Bool), 2 ≤ ((wit π c).filter (fun v => typeOf v.1 = bt)).card
  -- Bin intersection bound
  bin_inter_le : ∀ π₁ π₂ c₁ c₂, π₁ ≠ π₂ →
    (Finset.univ.filter (fun v => binOf π₁ v = some c₁ ∧ binOf π₂ v = some c₂)).card ≤ 32
  -- Chromatic number and optimal coloring rigidity
  crit : IsVtxCrit F (specT d)
  opt_phase : ∀ col : F.Coloring (Fin (specT d)),
    ∃ π : Fin m × SpecIdx d,
      ∃ binCol : Fin (specS d) → Fin (specT d),
        (∀ c v, col v = binCol c → binOf π v = some c) ∧
        (∀ c, ∀ v ∈ wit π c, col v = binCol c) ∧
        (∀ u v, u.1 = π.1 → u.2 ∈ specSet d (by omega) π.2 →
          v.1 = π.1 → v.2 ∈ specSet d (by omega) π.2 → u ≠ v → col u ≠ col v) ∧
        (∀ u c, u.1 = π.1 → u.2 ∈ specSet d (by omega) π.2 → col u ≠ binCol c)

private noncomputable def displaySpecEquiv (d : ℕ) (hd : 4 ≤ d) (σ : SpecIdx d) :
    {x : BlockV d // x ∈ specSet d (by omega) σ} ≃ Fin (specP d) :=
  (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin (by
    rw [Fintype.card_coe, specSet_card d (by omega) σ])))

private noncomputable def displayColFn {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd)
    (π : Fin m × SpecIdx d) (v : Fin m × BlockV d) : Fin (specT d) :=
  have hs_le : specS d ≤ specT d := by simp [specS, specT]; omega
  match h : pd.binOf π v with
  | some c => ⟨c.1, lt_of_lt_of_le c.2 hs_le⟩
  | none =>
    have hv := (pd.bin_none_iff π v).mp h
    ⟨specS d + (displaySpecEquiv d hd π.2 ⟨v.2, hv.2⟩).1, by
      have := (displaySpecEquiv d hd π.2 ⟨v.2, hv.2⟩).2; simp [specS, specT]; omega⟩

private lemma displayColFn_some {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd)
    (π : Fin m × SpecIdx d) (w : Fin m × BlockV d) (c : Fin (specS d)) (hw : pd.binOf π w = some c) :
    (displayColFn pd π w).1 = c.1 := by
  dsimp only [displayColFn]; split
  · rename_i c' h'; rw [hw] at h'; cases h'; rfl
  · rename_i h'; rw [hw] at h'; cases h'

private lemma displayColFn_none {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd)
    (π : Fin m × SpecIdx d) (w : Fin m × BlockV d) (hw : pd.binOf π w = none) :
    (displayColFn pd π w).1 =
      specS d + (displaySpecEquiv d hd π.2 ⟨w.2, ((pd.bin_none_iff π w).mp hw).2⟩).1 := by
  dsimp only [displayColFn]; split
  · rename_i c' h'; rw [hw] at h'; cases h'
  · rfl

/-- Display `t`-coloring of phase `π`. -/
noncomputable def PhaseData.displayCol {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd)
    (π : Fin m × SpecIdx d) : pd.F.Coloring (Fin (specT d)) :=
  ⟨displayColFn pd π, fun {u v} huv heq => by
    rcases (pd.adj_iff u v).mp huv with ⟨hne, hnobin⟩
    have hval : (displayColFn pd π u).1 = (displayColFn pd π v).1 := congrArg Fin.val heq
    cases hu : pd.binOf π u with
    | some c1 =>
      cases hv : pd.binOf π v with
      | some c2 =>
        rw [displayColFn_some pd π u c1 hu, displayColFn_some pd π v c2 hv] at hval
        exact hnobin π c1 ⟨hu, (Fin.ext hval : c1 = c2) ▸ hv⟩
      | none =>
        rw [displayColFn_some pd π u c1 hu, displayColFn_none pd π v hv] at hval
        have := c1.2; omega
    | none =>
      cases hv : pd.binOf π v with
      | some c2 =>
        rw [displayColFn_none pd π u hu, displayColFn_some pd π v c2 hv] at hval
        have := c2.2; omega
      | none =>
        have hu' := (pd.bin_none_iff π u).mp hu
        have hv' := (pd.bin_none_iff π v).mp hv
        rw [displayColFn_none pd π u hu, displayColFn_none pd π v hv] at hval
        have h2 : u.2 = v.2 :=
          congrArg Subtype.val ((displaySpecEquiv d hd π.2).injective (Fin.ext (Nat.add_left_cancel hval)))
        exact hne (Prod.ext (hu'.1.trans hv'.1.symm) h2)⟩

lemma PhaseData.displayCol_bin {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd)
    (π : Fin m × SpecIdx d) (c : Fin (specS d)) :
    ∃ col : Fin (specT d), ∀ v, pd.displayCol π v = col → pd.binOf π v = some c := by
  have hs_le : specS d ≤ specT d := by simp [specS, specT]; omega
  refine ⟨⟨c.1, lt_of_lt_of_le c.2 hs_le⟩, fun v hv => ?_⟩
  have hval : (displayColFn pd π v).1 = c.1 := congrArg Fin.val hv
  cases hb : pd.binOf π v with
  | some c' =>
    rw [displayColFn_some pd π v c' hb] at hval
    exact congrArg some (Fin.ext hval)
  | none =>
    rw [displayColFn_none pd π v hb] at hval
    have := c.2; omega

lemma PhaseData.displayCol_spec_singleton {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd)
    (π : Fin m × SpecIdx d) {u : Fin m × BlockV d}
    (hu : pd.binOf π u = none) :
    ∀ v, pd.displayCol π v = pd.displayCol π u → v = u := by
  intro v hv
  have hval : (displayColFn pd π v).1 = (displayColFn pd π u).1 := congrArg Fin.val hv
  cases hbv : pd.binOf π v with
  | some c =>
    rw [displayColFn_some pd π v c hbv, displayColFn_none pd π u hu] at hval
    have := c.2; omega
  | none =>
    have hu' := (pd.bin_none_iff π u).mp hu
    have hv' := (pd.bin_none_iff π v).mp hbv
    rw [displayColFn_none pd π v hbv, displayColFn_none pd π u hu] at hval
    have h2 : v.2 = u.2 :=
      congrArg Subtype.val ((displaySpecEquiv d hd π.2).injective (Fin.ext (Nat.add_left_cancel hval)))
    exact Prod.ext (hv'.1.trans hu'.1.symm) h2

private lemma del1_inj {a b c : ℕ} (ha : a ≠ c) (hb : b ≠ c)
    (h : (if a < c then a else a - 1) = (if b < c then b else b - 1)) : a = b := by
  split_ifs at h <;> omega

private lemma del2_inj {a b lo hi : ℕ} (hlh : lo < hi) (ha1 : a ≠ lo) (ha2 : a ≠ hi) (hb1 : b ≠ lo) (hb2 : b ≠ hi)
    (h : (if a < lo then a else if a < hi then a - 1 else a - 2) =
         (if b < lo then b else if b < hi then b - 1 else b - 2)) : a = b := by
  split_ifs at h <;> omega

/-- `F` has the bit property using `typeOf` on blocks (Section 5, paragraph after Lemma 5.1). -/
def PhaseData.hasBitProp {d m : ℕ} {hd : 4 ≤ d} (pd : PhaseData d m hd) (hm : 0 < m) :
    HasBitProp pd.F (specT d) where
  crit := pd.crit
  part := fun bt => {v | pd.typeOf v.1 = bt}
  V_ne := fun bt => by
    let π0 : Fin m × SpecIdx d := (⟨0, hm⟩, (Sum.inr (), 0))
    let c0 : Fin (specS d) := ⟨0, by simp [specS, specP]⟩
    have := pd.wit_types π0 c0 bt
    rcases Finset.card_pos.mp (by omega : 0 < ((pd.wit π0 c0).filter (fun v => pd.typeOf v.1 = bt)).card)
      with ⟨v, hv⟩
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  disj := Set.disjoint_left.mpr fun v h1 h2 => Bool.false_ne_true (h1.symm.trans h2)
  cover := by ext v; cases h : pd.typeOf v.1 <;> simp [h]
  blocks_some := fun col => by
    rcases pd.opt_phase col with ⟨π, binCol, hbin, hwit, hspec_ne, hspec_bin⟩
    refine ⟨pd.typeOf π.1, fun k => ?_⟩
    by_cases hk : ∃ c, binCol c = k
    · rcases hk with ⟨c, rfl⟩
      rcases Finset.card_pos.mp (by have := pd.wit_types π c (pd.typeOf π.1); omega :
          0 < ((pd.wit π c).filter (fun v => pd.typeOf v.1 = pd.typeOf π.1)).card) with ⟨v, hv⟩
      exact ⟨v, (Finset.mem_filter.mp hv).2, hwit c v (Finset.mem_filter.mp hv).1⟩
    · -- Must be a special vertex color!
      push Not at hk
      let S : Finset (Fin m × BlockV d) :=
        Finset.univ.filter (fun v => v.1 = π.1 ∧ v.2 ∈ specSet d (by omega) π.2)
      let binSet : Finset (Fin (specT d)) := Finset.univ.image binCol
      let specCols : Finset (Fin (specT d)) := S.image col
      have hbin_inj : Function.Injective binCol := by
        intro c1 c2 heq
        have hc1 := pd.wit_card π c1
        rcases Finset.card_pos.mp (by rw [hc1]; simp [specQ]; omega : 0 < (pd.wit π c1).card) with ⟨v, hv⟩
        have hb1 := pd.wit_sub π c1 v hv
        have hb2 := hbin c2 v ((hwit c1 v hv).trans heq)
        exact Option.some.inj (hb1.symm.trans hb2)
      have hspec_inj : Set.InjOn col S := fun u hu v hv heq => by
        by_contra hne
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        exact hspec_ne u v hu'.1 hu'.2 hv'.1 hv'.2 hne heq
      have hdisj_cs : Disjoint binSet specCols := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨c, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨u, hu, huq⟩
        have hu' := (Finset.mem_filter.mp hu).2
        exact hspec_bin u c hu'.1 hu'.2 huq
      have hScard : S.card = specP d := by
        rw [show S.card = (specSet d (by omega) π.2).card from by
          refine Finset.card_bij (fun v _ => v.2) ?_ ?_ ?_
          · intro v hv; exact (Finset.mem_filter.mp hv).2.2
          · intro u hu v hv heq
            exact Prod.ext ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm) heq
          · intro x hx; exact ⟨(π.1, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hx⟩, rfl⟩]
        exact specSet_card d (by omega) π.2
      have hunion_eq : binSet ∪ specCols = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj_cs,
            Finset.card_image_of_injective _ hbin_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injOn hspec_inj, hScard, Fintype.card_fin]
        simp [specS, specT]; ring
      have hkin : k ∈ specCols := by
        rcases Finset.mem_union.mp (show k ∈ binSet ∪ specCols by rw [hunion_eq]; exact Finset.mem_univ _)
          with hb | hs
        · rcases Finset.mem_image.mp hb with ⟨c, _, hc⟩; exact (hk c hc).elim
        · exact hs
      rcases Finset.mem_image.mp hkin with ⟨u, hu, rfl⟩
      exact ⟨u, by change pd.typeOf u.1 = pd.typeOf π.1; rw [(Finset.mem_filter.mp hu).2.1], rfl⟩
  del_class := fun bt z hz => by
    let φ : FormIdx d := Sum.inr ()
    let π : Fin m × SpecIdx d := (z.1, (φ, formLin d (by omega) φ z.2))
    have hz_none : pd.binOf π z = none :=
      (pd.bin_none_iff π z).mpr ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsp_card : (specSet d (by omega) π.2).card = specP d := specSet_card d (by omega) π.2
    have hge2 : 2 ≤ specP d := by
      have : 3 ^ 3 ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [specP]; omega
    rcases Finset.exists_mem_ne (by omega : 1 < (specSet d (by omega) π.2).card) z.2
      with ⟨u2, hu2, hne2⟩
    let u : Fin m × BlockV d := (z.1, u2)
    have hu_none : pd.binOf π u = none := (pd.bin_none_iff π u).mpr ⟨rfl, hu2⟩
    let cz := pd.displayCol π z
    let d0 : (pd.F.induce ({z}ᶜ : Set (Fin m × BlockV d))).Coloring (Fin (specT d - 1)) := {
      toFun := fun v =>
        let cv := pd.displayCol π v.1
        have hne : cv ≠ cz := fun h => v.2 (pd.displayCol_spec_singleton π hz_none v.1 h)
        ⟨if cv.1 < cz.1 then cv.1 else cv.1 - 1, by
          have := cv.2; have := cz.2
          have hvn : cv.1 ≠ cz.1 := fun h => hne (Fin.ext h)
          by_cases hlt : cv.1 < cz.1 <;> simp [hlt] <;> omega⟩
      map_rel' := fun {a b} hab heq => by
        have hna : pd.displayCol π a.1 ≠ cz := fun h => a.2 (pd.displayCol_spec_singleton π hz_none a.1 h)
        have hnb : pd.displayCol π b.1 ≠ cz := fun h => b.2 (pd.displayCol_spec_singleton π hz_none b.1 h)
        have h1 : (pd.displayCol π a.1).1 ≠ cz.1 := fun h => hna (Fin.ext h)
        have h2 : (pd.displayCol π b.1).1 ≠ cz.1 := fun h => hnb (Fin.ext h)
        exact (pd.displayCol π).valid hab (Fin.ext (del1_inj h1 h2 (congrArg Fin.val heq)))
    }
    refine ⟨d0, d0 ⟨u, fun h => hne2 (congrArg Prod.snd h)⟩, fun v hv => ?_⟩
    have hval : (d0 v).1 = (d0 ⟨u, fun h => hne2 (congrArg Prod.snd h)⟩).1 := congrArg Fin.val hv
    have hnv : pd.displayCol π v.1 ≠ cz := fun h => v.2 (pd.displayCol_spec_singleton π hz_none v.1 h)
    have hnu : pd.displayCol π u ≠ cz := fun h => hne2 (congrArg Prod.snd (pd.displayCol_spec_singleton π hz_none u h))
    have h1 : (pd.displayCol π v.1).1 ≠ cz.1 := fun h => hnv (Fin.ext h)
    have h2 : (pd.displayCol π u).1 ≠ cz.1 := fun h => hnu (Fin.ext h)
    have hce : pd.displayCol π v.1 = pd.displayCol π u := by
      apply Fin.ext; dsimp [d0] at hval
      by_cases hlt1 : (pd.displayCol π v.1).1 < cz.1 <;> by_cases hlt2 : (pd.displayCol π u).1 < cz.1 <;>
        simp [hlt1, hlt2] at hval <;> omega
    have hvu := pd.displayCol_spec_singleton π hu_none v.1 hce
    rw [hvu]; exact hz

/-- Lemma 5.2 (unmarked case, edge `x ~ y` of loss `1`): builds the Proposition 4.1 extension
    of `joinPow R F` for `{ (r₀, x), (r₀, y) }`. -/
theorem lemma52_edge_ext {d m j R : ℕ} {hd : 4 ≤ d} (hd7 : 7 ≤ d) (pd : PhaseData d m hd)
    (hm : 0 < m) (hj : 3 ≤ j) (hodd : Odd j)
    (hQ_lo : 3 * (m * (3 * specP d) + 1) * (2 * (m * specF d) + 3) ≤ 2 ^ j)
    (hR : 1 + 96 * (2 * (m * specF d)) * j ≤ R)
    (r₀ : Fin R) {x y : Fin m × BlockV d} (hxy : pd.F.Adj x y)
    (hloss1 : ¬ (pd.F.induce ({x, y}ᶜ : Set (Fin m × BlockV d))).Colorable (specT d - 2)) :
    ∃ e : ExtOf (joinPow R pd.F) (R * specT d),
      ((addStable (joinPow R pd.F) e.nbr).induce
        (Sum.inl '' (Prod.mk r₀ '' (({x, y} : Finset (Fin m × BlockV d)) : Set (Fin m × BlockV d))))ᶜ).Colorable
        (R * specT d - 1) := by
  classical
  have hd0 : 0 < d := by omega
  have hP_ge : 2 ≤ specP d := by
    have : 3 ^ 3 ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [specP]; omega
  have hp_inter : ∀ π₁ π₂ : Fin m × SpecIdx d, π₁ ≠ π₂ →
      3 * ((Finset.univ.filter (fun v : Fin m × BlockV d => v.1 = π₁.1 ∧ v.2 ∈ specSet d hd0 π₁.2)) ∩
           (Finset.univ.filter (fun v : Fin m × BlockV d => v.1 = π₂.1 ∧ v.2 ∈ specSet d hd0 π₂.2))).card ≤ specP d := by
    intro π₁ π₂ hne
    by_cases hb : π₁.1 = π₂.1
    · have hσ : π₁.2 ≠ π₂.2 := fun h => hne (Prod.ext hb h)
      have hle : ((Finset.univ.filter (fun v : Fin m × BlockV d => v.1 = π₁.1 ∧ v.2 ∈ specSet d hd0 π₁.2)) ∩
                  (Finset.univ.filter (fun v : Fin m × BlockV d => v.1 = π₂.1 ∧ v.2 ∈ specSet d hd0 π₂.2))).card ≤
                 (specSet d hd0 π₁.2 ∩ specSet d hd0 π₂.2).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro v hv
          rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2⟩
        · intro u hu v hv heq
          exact Prod.ext ((Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.1.trans
            (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2.1.symm) heq
      exact (Nat.mul_le_mul_left 3 hle).trans (specSet_inter_le d hd hσ)
    · have hemp : ((Finset.univ.filter (fun v : Fin m × BlockV d => v.1 = π₁.1 ∧ v.2 ∈ specSet d hd0 π₁.2)) ∩
                   (Finset.univ.filter (fun v : Fin m × BlockV d => v.1 = π₂.1 ∧ v.2 ∈ specSet d hd0 π₂.2))) = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2 _; exact hb (h1.1.symm.trans h2)
      rw [hemp]; simp
  let Sset : Fin m × SpecIdx d → Finset (Fin m × BlockV d) := fun π =>
    Finset.univ.filter (fun v => v.1 = π.1 ∧ v.2 ∈ specSet d hd0 π.2)
  have hSset_card : ∀ π, (Sset π).card = specP d := fun π => by
    rw [show (Sset π).card = (specSet d hd0 π.2).card from by
      refine Finset.card_bij (fun v _ => v.2) (fun v hv => (Finset.mem_filter.mp hv).2.2)
        (fun u hu v hv h => Prod.ext ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm) h)
        (fun w hw => ⟨(π.1, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hw⟩, rfl⟩)]
    exact specSet_card d (by omega) π.2
  -- Choose phase ρ with x ∈ S_ρ
  let ρ : Fin m × SpecIdx d := (x.1, (Sum.inr (), formLin d hd0 (Sum.inr ()) x.2))
  have hx_ρ : x ∈ Sset ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hy_not_ρ : y ∉ Sset ρ := by
    intro hy_ρ
    apply hloss1
    have hρ_x : pd.binOf ρ x = none := (pd.bin_none_iff ρ x).mpr (Finset.mem_filter.mp hx_ρ).2
    have hρ_y : pd.binOf ρ y = none := (pd.bin_none_iff ρ y).mpr (Finset.mem_filter.mp hy_ρ).2
    let cx := pd.displayCol ρ x
    let cy := pd.displayCol ρ y
    have hcxy : cx ≠ cy := (pd.displayCol ρ).valid hxy
    have hdel : ∀ v : Fin m × BlockV d, v ∉ ({x, y} : Set _) →
        pd.displayCol ρ v ≠ cx ∧ pd.displayCol ρ v ≠ cy := fun v hv =>
      ⟨fun h => hv (Or.inl (pd.displayCol_spec_singleton ρ hρ_x v h)),
       fun h => hv (Or.inr (pd.displayCol_spec_singleton ρ hρ_y v h))⟩
    let lo := min cx.1 cy.1
    let hi := max cx.1 cy.1
    have hlh : lo < hi := lt_of_le_of_ne (min_le_max) (by
      intro h; apply hcxy; apply Fin.ext
      have := min_eq_iff.mp (h.trans rfl); omega)
    let f2 : ↑({x, y}ᶜ : Set (Fin m × BlockV d)) → Fin (specT d - 2) := fun v =>
      ⟨if (pd.displayCol ρ v.1).1 < lo then (pd.displayCol ρ v.1).1
       else if (pd.displayCol ρ v.1).1 < hi then (pd.displayCol ρ v.1).1 - 1
       else (pd.displayCol ρ v.1).1 - 2, by
        have hcv := (pd.displayCol ρ v.1).2
        have hhi : hi < specT d := max_lt cx.2 cy.2
        have ⟨h1, h2⟩ := hdel v.1 v.2
        have hn1 : (pd.displayCol ρ v.1).1 ≠ lo := fun h => by
          rcases min_choice cx.1 cy.1 with hm | hm <;> [exact h1 (Fin.ext (h.trans hm)); exact h2 (Fin.ext (h.trans hm))]
        have hn2 : (pd.displayCol ρ v.1).1 ≠ hi := fun h => by
          rcases max_choice cx.1 cy.1 with hm | hm <;> [exact h1 (Fin.ext (h.trans hm)); exact h2 (Fin.ext (h.trans hm))]
        split_ifs <;> omega⟩
    refine ⟨⟨f2, fun {a b} hab heq => ?_⟩⟩
    have ⟨ha1, ha2⟩ := hdel a.1 a.2; have ⟨hb1, hb2⟩ := hdel b.1 b.2
    have han1 : (pd.displayCol ρ a.1).1 ≠ lo := fun h => by
      rcases min_choice cx.1 cy.1 with hm | hm <;> [exact ha1 (Fin.ext (h.trans hm)); exact ha2 (Fin.ext (h.trans hm))]
    have han2 : (pd.displayCol ρ a.1).1 ≠ hi := fun h => by
      rcases max_choice cx.1 cy.1 with hm | hm <;> [exact ha1 (Fin.ext (h.trans hm)); exact ha2 (Fin.ext (h.trans hm))]
    have hbn1 : (pd.displayCol ρ b.1).1 ≠ lo := fun h => by
      rcases min_choice cx.1 cy.1 with hm | hm <;> [exact hb1 (Fin.ext (h.trans hm)); exact hb2 (Fin.ext (h.trans hm))]
    have hbn2 : (pd.displayCol ρ b.1).1 ≠ hi := fun h => by
      rcases max_choice cx.1 cy.1 with hm | hm <;> [exact hb1 (Fin.ext (h.trans hm)); exact hb2 (Fin.ext (h.trans hm))]
    exact (pd.displayCol ρ).valid hab (Fin.ext (del2_inj hlh han1 han2 hbn1 hbn2 (congrArg Fin.val heq)))
  -- y lies in a unique bin c_y of phase ρ
  have hy_bin_ex : ∃ c_y : Fin (specS d), pd.binOf ρ y = some c_y := by
    cases h : pd.binOf ρ y with
    | some c => exact ⟨c, rfl⟩
    | none => exact (hy_not_ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pd.bin_none_iff ρ y).mp h⟩)).elim
  rcases hy_bin_ex with ⟨c_y, hc_y⟩
  let R₀ : Finset (Fin m × BlockV d) :=
    Finset.univ.filter (fun v => pd.binOf ρ v = some c_y ∧ v ≠ x ∧ v ≠ y)
  have hR₀_card : 32 < R₀.card := by
    have hsub : ((pd.wit ρ c_y).erase x).erase y ⊆ R₀ := fun v hv => by
      have hvy := Finset.mem_erase.mp hv
      have hvx := Finset.mem_erase.mp hvy.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pd.wit_sub ρ c_y v hvx.2, hvx.1, hvy.1⟩
    have hc : specQ d - 2 ≤ (((pd.wit ρ c_y).erase x).erase y).card := by
      have h1 : ((pd.wit ρ c_y).erase x).card - 1 ≤ (((pd.wit ρ c_y).erase x).erase y).card :=
        Finset.pred_card_le_card_erase
      have h2 : (pd.wit ρ c_y).card - 1 ≤ ((pd.wit ρ c_y).erase x).card :=
        Finset.pred_card_le_card_erase
      have h3 := pd.wit_card ρ c_y
      omega
    have := Finset.card_le_card hsub
    simp [specQ] at hc this; omega
  have hR₀_block : ∀ u ∈ R₀, ∀ v ∈ R₀, u.1 = v.1 → u = v := fun u hu v hv heq =>
    pd.bin_inj_block ρ u v c_y (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1 heq
  -- Label space: n = m * 3p singletons + 1 remainder R₀
  let nV := m * (3 * specP d)
  let s₀ := nV + 1
  have hcardFV : Fintype.card (Fin m × BlockV d) = nV := by
    rw [Fintype.card_prod, Fintype.card_fin, card_blockV d (by omega)]
  let eFV : Fin nV ≃ (Fin m × BlockV d) := (Equiv.cast (congrArg Fin hcardFV.symm)).trans (Fintype.equivFin _).symm
  let eFV' : Fin nV ≃ (Fin m × BlockV d) :=
    (Equiv.cast (congrArg Fin hcardFV.symm)).trans (Fintype.equivFin _).symm
  let remLbl : Fin s₀ := ⟨nV, by omega⟩
  let singLbl : Fin m × BlockV d → Fin s₀ := fun v => ⟨(eFV'.symm v).1, by have := (eFV'.symm v).2; omega⟩
  have hsing_inj : Function.Injective singLbl := fun u v h =>
    eFV'.symm.injective (Fin.ext (Fin.mk.inj h))
  let req : Fin s₀ → Set (Fin m × BlockV d) := fun L =>
    if h : L.1 < nV then {eFV' ⟨L.1, h⟩} else (R₀ : Set (Fin m × BlockV d))
  have hreq_sing : ∀ v, req (singLbl v) = {v} := fun v => by
    simp [req, singLbl, (eFV'.symm v).2]
  have hreq_rem : req remLbl = (R₀ : Set (Fin m × BlockV d)) := by simp [req, remLbl]
  have hreq_prop : ∀ L : Fin s₀, ∃ z : Fin m × BlockV d, z ∉ req L := fun L => by
    by_cases h : L.1 < nV
    · let v := eFV' ⟨L.1, h⟩
      refine ⟨(v.1, v.2 + Pi.single (M := fun _ : Fin d => ZMod 3) ⟨0, hd0⟩ (1 : ZMod 3)), ?_⟩
      simp only [req, dif_pos h, Set.mem_singleton_iff]
      intro heq
      have h0 : (v.2 + Pi.single (M := fun _ : Fin d => ZMod 3) ⟨0, hd0⟩ (1 : ZMod 3)) ⟨0, hd0⟩ = v.2 ⟨0, hd0⟩ :=
        congrArg (fun p : Fin m × BlockV d => p.2 ⟨0, hd0⟩) heq
      simp at h0
    · exact ⟨y, by simp [req, h, R₀]⟩
  -- Non-neighbors of y inside Sset ρ \ {x, y}: at most P = m * specF d
  let A_nn : Finset (Fin m × BlockV d) :=
    (Sset ρ).filter (fun v => v ≠ x ∧ v ≠ y ∧ ¬ pd.F.Adj v y)
  let P := m * specF d
  have hcardP : Fintype.card (Fin m × SpecIdx d) = P := by
    rw [Fintype.card_prod, Fintype.card_fin, card_specIdx]
  let eP : Fin P ≃ (Fin m × SpecIdx d) :=
    (Equiv.cast (congrArg Fin hcardP.symm)).trans (Fintype.equivFin _).symm
  have hAnn_le : A_nn.card ≤ P := by
    have hex_pi : ∀ v : Fin m × BlockV d, v ∈ A_nn →
        ∃ π : Fin m × SpecIdx d, ∃ c : Fin (specS d), pd.binOf π v = some c ∧ pd.binOf π y = some c := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨_, hvy, hnadj⟩
      have := mt (pd.adj_iff v y).mpr hnadj; push Not at this; exact this hvy
    let πOf : Fin m × BlockV d → Fin m × SpecIdx d := fun v =>
      if h : v ∈ A_nn then Classical.choose (hex_pi v h) else ρ
    have hinj : Set.InjOn πOf A_nn := by
      intro u hu v hv heq
      have hπu : πOf u = Classical.choose (hex_pi u hu) := dif_pos hu
      have hπv : πOf v = Classical.choose (hex_pi v hv) := dif_pos hv
      rw [hπu, hπv] at heq
      rcases Classical.choose_spec (hex_pi u hu) with ⟨cu, hu1, hyu⟩
      rcases Classical.choose_spec (hex_pi v hv) with ⟨cv, hv1, hyv⟩
      rw [heq] at hu1 hyu
      have hcu : cu = cv := Option.some.inj (hyu.symm.trans hyv)
      rw [hcu] at hu1
      have hblk : u.1 = v.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1.symm
      exact pd.bin_inj_block _ u v cv hu1 hv1 hblk
    calc A_nn.card = (A_nn.image πOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin m × SpecIdx d)).card := Finset.card_le_univ _
      _ = P := by rw [Finset.card_univ, hcardP]
  let Uset : Fin m × SpecIdx d → Finset (Fin s₀) := fun π =>
    (Finset.univ.filter (fun v => v ∉ Sset π)).image singLbl
  have hUset_mem : ∀ π v, v ∉ Sset π → singLbl v ∈ Uset π := fun π v hv =>
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hUset_ne : ∀ π, (Uset π).Nonempty := fun π => by
    have hlt : (Sset π).card < (Finset.univ : Finset (Fin m × BlockV d)).card := by
      rw [hSset_card, Finset.card_univ, hcardFV]
      have hp0 : 0 < specP d := by simp [specP]
      dsimp only [nV]
      have h1 : 1 * specP d ≤ m * specP d := Nat.mul_le_mul_right _ hm
      nlinarith
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨v, _, hv⟩
    exact ⟨singLbl v, hUset_mem π v hv⟩
  let incList : List (Fin m × BlockV d) := A_nn.toList
  have hinc_len : incList.length ≤ P := by simpa [incList] using hAnn_le
  let b := 2 * P
  have hb_pos : 0 < b := by
    have hf : 0 < specF d := by simp [specF]
    exact Nat.mul_pos (by decide) (Nat.mul_pos hm hf)
  let phaseOf : Fin b → Fin m × SpecIdx d := fun g =>
    if h : g.1 < P then eP ⟨g.1, h⟩ else ρ
  let B : Fin b → Finset (Fin s₀) := fun g =>
    if h : g.1 < P then
      let π := eP ⟨g.1, h⟩
      if π = ρ then insert remLbl (Uset ρ)
      else if R₀ ∩ Sset π = ∅ then insert remLbl (Uset π) else Uset π
    else
      if h2 : g.1 - P < incList.length then insert (singLbl (incList.get ⟨g.1 - P, h2⟩)) (Uset ρ)
      else insert remLbl (Uset ρ)
  have hB_sup : ∀ g : Fin b, Uset (phaseOf g) ⊆ B g := fun g => by
    simp only [B, phaseOf]
    by_cases h : g.1 < P
    · simp only [dif_pos h]
      by_cases hρ : eP ⟨g.1, h⟩ = ρ
      · simp [hρ]
      · simp only [if_neg hρ]
        by_cases he : R₀ ∩ Sset (eP ⟨g.1, h⟩) = ∅ <;> simp [he]
    · simp only [dif_neg h]
      by_cases h2 : g.1 - P < incList.length <;> simp [h2]
  have hB_ne : ∀ g : Fin b, (B g).Nonempty := fun g => (hUset_ne (phaseOf g)).mono (hB_sup g)
  have hdiff_erase : ∀ (π₁ π₂ : Fin m × SpecIdx d) (w : Fin m × BlockV d), π₁ ≠ π₂ →
      ∃ u ∈ (Sset π₁).erase w, u ∉ Sset π₂ := by
    intro π₁ π₂ w hne
    by_contra hall; push Not at hall
    have hsub : (Sset π₁).erase w ⊆ Sset π₁ ∩ Sset π₂ := fun u hu =>
      Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu).2, hall u hu⟩
    have hc1 : specP d - 1 ≤ ((Sset π₁).erase w).card := by
      have := Finset.pred_card_le_card_erase (s := Sset π₁) (a := w); rwa [hSset_card] at this
    have hc2 := hp_inter π₁ π₂ hne
    have hle := Finset.card_le_card hsub
    have hp3 : 3 ≤ specP d := by
      have : 3 ^ 3 ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [specP]; omega
    change 3 * (Sset π₁ ∩ Sset π₂).card ≤ specP d at hc2
    omega
  -- Helper: every color in an optimum following π is either binCol c or col u for some u ∈ Sset π
  have hcol_decomp : ∀ (col : pd.F.Coloring (Fin (specT d))) (π : Fin m × SpecIdx d)
      (binCol : Fin (specS d) → Fin (specT d)),
      (∀ c v, col v = binCol c → pd.binOf π v = some c) →
      (∀ c, ∀ v ∈ pd.wit π c, col v = binCol c) →
      (∀ u v, u.1 = π.1 → u.2 ∈ specSet d hd0 π.2 →
        v.1 = π.1 → v.2 ∈ specSet d hd0 π.2 → u ≠ v → col u ≠ col v) →
      (∀ u c, u.1 = π.1 → u.2 ∈ specSet d hd0 π.2 → col u ≠ binCol c) →
      ∀ k : Fin (specT d), (∃ c, binCol c = k) ∨ ∃ u ∈ Sset π, col u = k := by
    intro col π binCol hbin hwit hspec_ne hspec_bin k
    let binSet := Finset.univ.image binCol
    let specCols := (Sset π).image col
    have hbin_inj : Function.Injective binCol := fun c1 c2 heq => by
      rcases Finset.card_pos.mp (by rw [pd.wit_card]; simp [specQ]; omega : 0 < (pd.wit π c1).card) with ⟨w, hw⟩
      exact Option.some.inj ((pd.wit_sub π c1 w hw).symm.trans (hbin c2 w ((hwit c1 w hw).trans heq)))
    have hspec_inj : Set.InjOn col (Sset π) := fun u hu v hv heq => by
      by_contra hne
      have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
      exact hspec_ne u v hu'.1 hu'.2 hv'.1 hv'.2 hne heq
    have hdisj : Disjoint binSet specCols := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u, hu, huq⟩
      have hu' := (Finset.mem_filter.mp hu).2
      exact hspec_bin u c hu'.1 hu'.2 huq
    have hunion : binSet ∪ specCols = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hbin_inj,
          Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn hspec_inj,
          hSset_card, Fintype.card_fin]
      simp [specS, specT]; ring
    rcases Finset.mem_union.mp (show k ∈ binSet ∪ specCols by rw [hunion]; exact Finset.mem_univ _)
      with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩; exact Or.inl ⟨c, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩; exact Or.inr ⟨u, hu, rfl⟩
  -- Helper: in an optimum following π, no singleton request in Uset π is served
  have hU_fail : ∀ (col : pd.F.Coloring (Fin (specT d))) (π : Fin m × SpecIdx d)
      (binCol : Fin (specS d) → Fin (specT d)),
      (∀ c v, col v = binCol c → pd.binOf π v = some c) →
      (∀ c, ∀ v ∈ pd.wit π c, col v = binCol c) →
      (∀ u v, u.1 = π.1 → u.2 ∈ specSet d hd0 π.2 →
        v.1 = π.1 → v.2 ∈ specSet d hd0 π.2 → u ≠ v → col u ≠ col v) →
      (∀ u c, u.1 = π.1 → u.2 ∈ specSet d hd0 π.2 → col u ≠ binCol c) →
      ∀ L ∈ Uset π, ∀ k : Fin (specT d), ∃ w, w ∉ req L ∧ col w = k := by
    intro col π binCol hbin hwit hspec_ne hspec_bin L hL k
    rcases Finset.mem_image.mp hL with ⟨v, hv_f, rfl⟩
    have hv : v ∉ Sset π := (Finset.mem_filter.mp hv_f).2
    rw [hreq_sing]
    rcases hcol_decomp col π binCol hbin hwit hspec_ne hspec_bin k with ⟨c, hc⟩ | ⟨u, hu, huc⟩
    · have h2 : 1 < (pd.wit π c).card := by rw [pd.wit_card]; simp [specQ]; omega
      rcases Finset.exists_mem_ne h2 v with ⟨w, hw, hne⟩
      exact ⟨w, by simpa [Set.mem_singleton_iff] using hne, (hwit c w hw).trans hc⟩
    · exact ⟨u, by simpa [Set.mem_singleton_iff] using (fun h : u = v => hv (h ▸ hu)), huc⟩
  -- Build Proposition 4.1 extension
  refine prop41_extension (pd.hasBitProp hm) hb_pos hj hodd hQ_lo hR r₀ req hreq_prop B hB_ne {x, y} ?_ ?_ ?_
  -- 1. Obstruction
  · intro col
    rcases pd.opt_phase col with ⟨π, binCol, hbin, hwit, hspec_ne, hspec_bin⟩
    by_cases hπ : π = ρ
    · subst hπ
      -- Either R₀ fails, or some {u} with u ∈ A_nn fails!
      by_cases hR₀_srv : ∃ k : Fin (specT d), ∀ w, col w = k → w ∈ (R₀ : Set _)
      · rcases hR₀_srv with ⟨k, hk⟩
        have hk_eq : k = binCol c_y := by
          rcases hcol_decomp col ρ binCol hbin hwit hspec_ne hspec_bin k with ⟨c, rfl⟩ | ⟨u, hu, rfl⟩
          · rcases Finset.card_pos.mp (by rw [pd.wit_card]; simp [specQ]; omega : 0 < (pd.wit ρ c).card)
              with ⟨w, hw⟩
            have hwr : w ∈ R₀ := hk w (hwit c w hw)
            exact congrArg binCol (Option.some.inj ((pd.wit_sub ρ c w hw).symm.trans (Finset.mem_filter.mp hwr).2.1))
          · exfalso
            have hur : u ∈ R₀ := hk u rfl
            have hc := ((pd.bin_none_iff ρ u).mpr (Finset.mem_filter.mp hu).2).symm.trans (Finset.mem_filter.mp hur).2.1
            simp at hc
        have hcy_ne : col y ≠ binCol c_y := fun h =>
          (Finset.mem_filter.mp (hk y (hk_eq ▸ h))).2.2.2 rfl
        rcases hcol_decomp col ρ binCol hbin hwit hspec_ne hspec_bin (col y) with ⟨c, hc⟩ | ⟨u, hu, huc⟩
        · have : c = c_y := Option.some.inj ((hbin c y hc.symm).symm.trans hc_y)
          exact (hcy_ne (hc.symm.trans (congrArg binCol this))).elim
        · have hux : u ≠ x := fun h => col.valid (h ▸ hxy) huc
          have huy : u ≠ y := fun h => hy_not_ρ (h ▸ hu)
          have hnadj : ¬ pd.F.Adj u y := fun h => col.valid h huc
          have hu_nn : u ∈ A_nn := Finset.mem_filter.mpr ⟨hu, hux, huy, hnadj⟩
          rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hu_nn) with ⟨idx, hidx⟩
          have hidx_lt : idx.1 < incList.length := idx.2
          have hidx_le : idx.1 < P := lt_of_lt_of_le hidx_lt hinc_len
          refine ⟨⟨P + idx.1, by dsimp [b]; omega⟩, fun L hL k' => ?_⟩
          have hBg : B ⟨P + idx.1, by dsimp [b]; omega⟩ = insert (singLbl u) (Uset ρ) := by
            simp only [B, show ¬ P + idx.1 < P by omega, dite_false,
              show P + idx.1 - P = idx.1 by omega, hidx_lt, dite_true]
            congr 1; exact congrArg singLbl (by simpa [incList] using hidx)
          rw [hBg, Finset.mem_insert] at hL
          rcases hL with rfl | hU
          · rw [hreq_sing]
            by_cases hk' : col u = k'
            · exact ⟨y, by simpa [Set.mem_singleton_iff] using huy.symm, huc.symm.trans hk'⟩
            · rcases hcol_decomp col ρ binCol hbin hwit hspec_ne hspec_bin k' with ⟨c, hc⟩ | ⟨u', _, hu'c⟩
              · have h2 : 1 < (pd.wit ρ c).card := by rw [pd.wit_card]; simp [specQ]; omega
                rcases Finset.exists_mem_ne h2 u with ⟨w, hw, hne⟩
                exact ⟨w, by simpa [Set.mem_singleton_iff] using hne, (hwit c w hw).trans hc⟩
              · exact ⟨u', by simpa [Set.mem_singleton_iff] using (fun h : u' = u => hk' (h ▸ hu'c)), hu'c⟩
          · exact hU_fail col ρ binCol hbin hwit hspec_ne hspec_bin L hU k'
      · push Not at hR₀_srv
        let g : Fin b := ⟨(eP.symm ρ).1, by have := (eP.symm ρ).2; omega⟩
        refine ⟨g, fun L hL k => ?_⟩
        have hBg : B g = insert remLbl (Uset ρ) := by
          simp [B, g, (eP.symm ρ).2]
        rw [hBg, Finset.mem_insert] at hL
        rcases hL with rfl | hU
        · rw [hreq_rem]; rcases hR₀_srv k with ⟨w, h1, h2⟩; exact ⟨w, h2, h1⟩
        · exact hU_fail col ρ binCol hbin hwit hspec_ne hspec_bin L hU k
    · -- π ≠ ρ
      let g : Fin b := ⟨(eP.symm π).1, by have := (eP.symm π).2; omega⟩
      refine ⟨g, fun L hL k => ?_⟩
      have hge : eP ⟨g.1, (eP.symm π).2⟩ = π := eP.apply_symm_apply π
      simp only [B, g, (eP.symm π).2, dite_true, hge, if_neg hπ] at hL
      by_cases hdisj : R₀ ∩ Sset π = ∅
      · simp only [if_pos hdisj, Finset.mem_insert] at hL
        rcases hL with rfl | hU
        · rw [hreq_rem]
          rcases hcol_decomp col π binCol hbin hwit hspec_ne hspec_bin k with ⟨c, rfl⟩ | ⟨u, hu, rfl⟩
          · -- Cannot put all q > 32 witnesses of bin π c into R₀ ⊆ bin ρ c_y
            by_contra hall; push Not at hall
            have hsub : pd.wit π c ⊆ Finset.univ.filter (fun v => pd.binOf π v = some c ∧ pd.binOf ρ v = some c_y) :=
              fun w hw => by
                have hwR : w ∈ (R₀ : Set _) := by
                  by_contra hnr; exact hall w hnr (hwit c w hw)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pd.wit_sub π c w hw,
                  (Finset.mem_filter.mp (Finset.mem_coe.mp hwR)).2.1⟩
            have hle := (Finset.card_le_card hsub).trans (pd.bin_inter_le π ρ c c_y hπ)
            rw [pd.wit_card] at hle; simp [specQ] at hle; omega
          · exact ⟨u, fun hr => Finset.notMem_empty u (hdisj ▸ Finset.mem_inter.mpr ⟨hr, hu⟩), rfl⟩
        · exact hU_fail col π binCol hbin hwit hspec_ne hspec_bin L hU k
      · simp only [if_neg hdisj] at hL
        exact hU_fail col π binCol hbin hwit hspec_ne hspec_bin L hL k
  -- 2. Target: delete {x, y} in displayCol ρ
  · let D : Finset (Fin s₀) := insert remLbl (((Sset ρ).erase x).image singLbl)
    have hD_trans : ∀ g : Fin b, ∃ L ∈ B g, L ∈ D := fun g => by
      by_cases hπ : phaseOf g = ρ
      · simp only [B, phaseOf] at hπ ⊢
        by_cases h : g.1 < P
        · simp only [dif_pos h] at hπ ⊢
          simp only [if_pos hπ]
          exact ⟨remLbl, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        · simp only [dif_neg h]
          by_cases h2 : g.1 - P < incList.length
          · simp only [dif_pos h2]
            let u := incList.get ⟨g.1 - P, h2⟩
            have hu : u ∈ A_nn := Finset.mem_toList.mp (List.get_mem _ _)
            have hux : u ≠ x := (Finset.mem_filter.mp hu).2.1
            have huS : u ∈ Sset ρ := (Finset.mem_filter.mp hu).1
            exact ⟨singLbl u, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hux, huS⟩, rfl⟩)⟩
          · simp only [dif_neg h2]
            exact ⟨remLbl, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · rcases hdiff_erase ρ (phaseOf g) x (Ne.symm hπ) with ⟨u, hu_er, hu_not⟩
        exact ⟨singLbl u, hB_sup g (hUset_mem (phaseOf g) u hu_not),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu_er, rfl⟩)⟩
    have hx_none : pd.binOf ρ x = none := (pd.bin_none_iff ρ x).mpr (Finset.mem_filter.mp hx_ρ).2
    let cx := pd.displayCol ρ x
    let dCol : (pd.F.induce (({x, y} : Finset (Fin m × BlockV d)) : Set (Fin m × BlockV d))ᶜ).Coloring (Fin (specT d - 1)) := {
      toFun := fun v =>
        let cv := pd.displayCol ρ v.1
        have hne : cv ≠ cx := fun h => v.2 (by
          have := pd.displayCol_spec_singleton ρ hx_none v.1 h
          simp [this])
        ⟨if cv.1 < cx.1 then cv.1 else cv.1 - 1, by
          have := cv.2; have := cx.2
          have hvn : cv.1 ≠ cx.1 := fun h => hne (Fin.ext h)
          by_cases hlt : cv.1 < cx.1 <;> simp [hlt] <;> omega⟩
      map_rel' := fun {a b} hab heq => by
        have hna : pd.displayCol ρ a.1 ≠ cx := fun h => a.2 (by simp [pd.displayCol_spec_singleton ρ hx_none a.1 h])
        have hnb : pd.displayCol ρ b.1 ≠ cx := fun h => b.2 (by simp [pd.displayCol_spec_singleton ρ hx_none b.1 h])
        have h1 : (pd.displayCol ρ a.1).1 ≠ cx.1 := fun h => hna (Fin.ext h)
        have h2 : (pd.displayCol ρ b.1).1 ≠ cx.1 := fun h => hnb (Fin.ext h)
        exact (pd.displayCol ρ).valid hab (Fin.ext (del1_inj h1 h2 (congrArg Fin.val heq)))
    }
    refine ⟨D, hD_trans, dCol, fun L hL => ?_⟩
    rcases Finset.mem_insert.mp hL with rfl | himg
    · rw [hreq_rem]
      rcases pd.displayCol_bin ρ c_y with ⟨k_y, hk_y⟩
      have hne_cy : k_y ≠ cx := fun h => by
        have := pd.bin_none_iff ρ x |>.mp hx_none
        have := hk_y x h.symm
        have hc := hx_none.symm.trans this; simp at hc
      have hvn : k_y.1 ≠ cx.1 := fun h => hne_cy (Fin.ext h)
      refine ⟨⟨if k_y.1 < cx.1 then k_y.1 else k_y.1 - 1, by
        have := k_y.2; have := cx.2; by_cases hlt : k_y.1 < cx.1 <;> simp [hlt] <;> omega⟩, fun v hv => ?_⟩
      have hval := congrArg Fin.val hv; dsimp [dCol] at hval
      have hnv : (pd.displayCol ρ v.1).1 ≠ cx.1 := fun h =>
        v.2 (by simp [pd.displayCol_spec_singleton ρ hx_none v.1 (Fin.ext h)])
      have hce : pd.displayCol ρ v.1 = k_y := by
        apply Fin.ext
        by_cases ha : (pd.displayCol ρ v.1).1 < cx.1 <;> by_cases hb : k_y.1 < cx.1 <;>
          simp [ha, hb] at hval <;> omega
      have hbinv := hk_y v.1 hce
      have hvx : v.1 ≠ x := fun h => v.2 (by simp [h])
      have hvy : v.1 ≠ y := fun h => v.2 (by simp [h])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbinv, hvx, hvy⟩
    · rcases Finset.mem_image.mp himg with ⟨u, hu_er, rfl⟩
      rw [hreq_sing]
      have hux : u ≠ x := (Finset.mem_erase.mp hu_er).1
      have hu_none : pd.binOf ρ u = none := (pd.bin_none_iff ρ u).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hu_er).2).2
      have hne_u : pd.displayCol ρ u ≠ cx := fun h => hux (pd.displayCol_spec_singleton ρ hx_none u h)
      have hvn : (pd.displayCol ρ u).1 ≠ cx.1 := fun h => hne_u (Fin.ext h)
      refine ⟨⟨if (pd.displayCol ρ u).1 < cx.1 then (pd.displayCol ρ u).1 else (pd.displayCol ρ u).1 - 1, by
        have := (pd.displayCol ρ u).2; have := cx.2
        by_cases hlt : (pd.displayCol ρ u).1 < cx.1 <;> simp [hlt] <;> omega⟩, fun v hv => ?_⟩
      have hval := congrArg Fin.val hv; dsimp [dCol] at hval
      have hnv : (pd.displayCol ρ v.1).1 ≠ cx.1 := fun h =>
        v.2 (by simp [pd.displayCol_spec_singleton ρ hx_none v.1 (Fin.ext h)])
      have hce : pd.displayCol ρ v.1 = pd.displayCol ρ u := by
        apply Fin.ext
        by_cases ha : (pd.displayCol ρ v.1).1 < cx.1 <;> by_cases hb : (pd.displayCol ρ u).1 < cx.1 <;>
          simp [ha, hb] at hval <;> omega
      exact pd.displayCol_spec_singleton ρ hu_none v.1 hce
  -- 3. Incidences: for any L and z ∉ req L, pick π ≠ ρ rooted at z.1 with z ∈ Sset π and Sset π ∩ req L = ∅
  · intro L z hz
    have hblk_uniq : ∀ u ∈ req L, ∀ v ∈ req L, u.1 = v.1 → u = v := by
      intro u hu v hv heq
      by_cases hL : L.1 < nV
      · simp only [req, dif_pos hL, Set.mem_singleton_iff] at hu hv; exact hu.trans hv.symm
      · simp only [req, dif_neg hL] at hu hv; exact hR₀_block u hu v hv heq
    have hex_pi : ∃ π : Fin m × SpecIdx d, π ≠ ρ ∧ z ∈ Sset π ∧ ∀ w ∈ req L, w ∉ Sset π := by
      by_cases hw : ∃ w ∈ req L, w.1 = z.1
      · rcases hw with ⟨w, hwL, hwb⟩
        have hne : z.2 ≠ w.2 := fun h => hz (by
          have : z = w := Prod.ext hwb.symm h
          rw [this]; exact hwL)
        have h4 := specSet_sep_four d hd hne
        let good := (Finset.univ.filter (fun σ : SpecIdx d => z.2 ∈ specSet d hd0 σ ∧ w.2 ∉ specSet d hd0 σ)).erase ρ.2
        have hpos : 0 < good.card := by
          have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun σ : SpecIdx d => z.2 ∈ specSet d hd0 σ ∧ w.2 ∉ specSet d hd0 σ)) (a := ρ.2)
          change _ - 1 ≤ good.card at this; omega
        rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
        have hσ_ne : σ ≠ ρ.2 := (Finset.mem_erase.mp hσ).1
        have hσ_p := (Finset.mem_filter.mp (Finset.mem_erase.mp hσ).2).2
        refine ⟨(z.1, σ), fun h => hσ_ne (congrArg Prod.snd h),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hσ_p.1⟩, fun w' hw'L hw'S => ?_⟩
        have h1 : w'.1 = z.1 := (Finset.mem_filter.mp hw'S).2.1
        have heq : w' = w := hblk_uniq w' hw'L w hwL (h1.trans hwb.symm)
        rw [heq] at hw'S
        exact hσ_p.2 (Finset.mem_filter.mp hw'S).2.2
      · push Not at hw
        let cand : Finset (SpecIdx d) := (Finset.univ : Finset (FormIdx d)).image (fun φ => (φ, formLin d hd0 φ z.2))
        have hcard_c : 2 ≤ cand.card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ]
          simp [FormIdx]; omega
        rcases Finset.exists_mem_ne (by omega : 1 < cand.card) ρ.2 with ⟨σ, hσ, hσ_ne⟩
        rcases Finset.mem_image.mp hσ with ⟨φ, _, rfl⟩
        refine ⟨(z.1, (φ, formLin d hd0 φ z.2)), fun h => hσ_ne (congrArg Prod.snd h),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
          fun w' hw'L hw'S => hw w' hw'L (Finset.mem_filter.mp hw'S).2.1⟩
    rcases hex_pi with ⟨π, hπ_ne, hz_π, hdisj_π⟩
    let D : Finset (Fin s₀) := insert L (((Sset π).erase z).image singLbl)
    have hD_trans : ∀ g : Fin b, ∃ L' ∈ B g, L' ∈ D := fun g => by
      by_cases hg : phaseOf g = π
      · have hg_lt : g.1 < P := by
          by_contra hge; simp only [phaseOf, dif_neg hge] at hg; exact hπ_ne hg.symm
        have hge : eP ⟨g.1, hg_lt⟩ = π := by simpa [phaseOf, dif_pos hg_lt] using hg
        by_cases hL_lt : L.1 < nV
        · let v := eFV' ⟨L.1, hL_lt⟩
          have hL_eq : L = singLbl v := by ext; simp [singLbl, v]
          have hv_not : v ∉ Sset π := hdisj_π v (by simp [req, dif_pos hL_lt, v])
          exact ⟨L, hB_sup g (by rw [hg, hL_eq]; exact hUset_mem π v hv_not), Finset.mem_insert_self _ _⟩
        · have hL_eq : L = remLbl := Fin.ext (by have := L.2; dsimp [remLbl]; omega)
          have hR_disj : R₀ ∩ Sset π = ∅ := by
            ext w; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hwR hwS
            exact hdisj_π w (by simp [req, dif_neg hL_lt, hwR]) hwS
          refine ⟨L, ?_, Finset.mem_insert_self _ _⟩
          simp only [B, dif_pos hg_lt, hge, if_neg hπ_ne, if_pos hR_disj, hL_eq]
          exact Finset.mem_insert_self _ _
      · rcases hdiff_erase π (phaseOf g) z (Ne.symm hg) with ⟨u, hu_er, hu_not⟩
        exact ⟨singLbl u, hB_sup g (hUset_mem (phaseOf g) u hu_not),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu_er, rfl⟩)⟩
    have hz_none : pd.binOf π z = none := (pd.bin_none_iff π z).mpr (Finset.mem_filter.mp hz_π).2
    let cz := pd.displayCol π z
    let dCol : (pd.F.induce ({z}ᶜ : Set (Fin m × BlockV d))).Coloring (Fin (specT d - 1)) := {
      toFun := fun v =>
        let cv := pd.displayCol π v.1
        have hne : cv ≠ cz := fun h => v.2 (pd.displayCol_spec_singleton π hz_none v.1 h)
        ⟨if cv.1 < cz.1 then cv.1 else cv.1 - 1, by
          have := cv.2; have := cz.2; have hvn : cv.1 ≠ cz.1 := fun h => hne (Fin.ext h)
          by_cases hlt : cv.1 < cz.1 <;> simp [hlt] <;> omega⟩
      map_rel' := fun {a b} hab heq => by
        have hna : pd.displayCol π a.1 ≠ cz := fun h => a.2 (pd.displayCol_spec_singleton π hz_none a.1 h)
        have hnb : pd.displayCol π b.1 ≠ cz := fun h => b.2 (pd.displayCol_spec_singleton π hz_none b.1 h)
        have h1 : (pd.displayCol π a.1).1 ≠ cz.1 := fun h => hna (Fin.ext h)
        have h2 : (pd.displayCol π b.1).1 ≠ cz.1 := fun h => hnb (Fin.ext h)
        exact (pd.displayCol π).valid hab (Fin.ext (del1_inj h1 h2 (congrArg Fin.val heq)))
    }
    refine ⟨D, Finset.mem_insert_self _ _, hD_trans, dCol, fun L' hL' hne => ?_⟩
    rcases Finset.mem_insert.mp hL' with rfl | himg
    · exact (hne rfl).elim
    · rcases Finset.mem_image.mp himg with ⟨u, hu_er, rfl⟩
      rw [hreq_sing]
      have huz : u ≠ z := (Finset.mem_erase.mp hu_er).1
      have hu_none : pd.binOf π u = none := (pd.bin_none_iff π u).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hu_er).2).2
      have hne_u : pd.displayCol π u ≠ cz := fun h => huz (pd.displayCol_spec_singleton π hz_none u h)
      have hvn : (pd.displayCol π u).1 ≠ cz.1 := fun h => hne_u (Fin.ext h)
      refine ⟨⟨if (pd.displayCol π u).1 < cz.1 then (pd.displayCol π u).1 else (pd.displayCol π u).1 - 1, by
        have := (pd.displayCol π u).2; have := cz.2
        by_cases hlt : (pd.displayCol π u).1 < cz.1 <;> simp [hlt] <;> omega⟩, fun v hv => ?_⟩
      have hval := congrArg Fin.val hv; dsimp [dCol] at hval
      have hnv : (pd.displayCol π v.1).1 ≠ cz.1 := fun h =>
        v.2 (pd.displayCol_spec_singleton π hz_none v.1 (Fin.ext h))
      have hce : pd.displayCol π v.1 = pd.displayCol π u := by
        apply Fin.ext
        by_cases ha : (pd.displayCol π v.1).1 < cz.1 <;> by_cases hb : (pd.displayCol π u).1 < cz.1 <;>
          simp [ha, hb] at hval <;> omega
      exact pd.displayCol_spec_singleton π hu_none v.1 hce

end Mod_Special

section Mod_ProbA

open SimpleGraph Finset

/-- Explicit unmarked parameters from Appendix A (`d = 96`). -/
abbrev d0 : ℕ := 96
abbrev D0 : ℕ := 2 ^ 21
abbrev M0 : ℕ := 4096 * d0
abbrev m0 : ℕ := 2 * D0 ^ 2 * M0
abbrev P0 : ℕ := m0 * specF d0
abbrev n0 : ℕ := m0 * (3 * specP d0)
abbrev j0 : ℕ := 299
abbrev R0 : ℕ := 2 ^ 90
abbrev w0 : ℕ := 1024

lemma d0_ge4 : 4 ≤ d0 := by decide

lemma param_bounds :
    2 ^ 150 < specP d0 ∧ specP d0 < 2 ^ 151 ∧
    specS d0 < 2 ^ 155 ∧ specT d0 < 2 ^ 155 ∧
    m0 < 2 ^ 62 ∧ P0 < 2 ^ 72 ∧ n0 < 2 ^ 215 ∧
    3 * specQ d0 * specF d0 ≤ D0 / 2 ∧
    3 * (n0 + 1) * (2 * P0 + 3) ≤ 2 ^ j0 ∧
    1 + 96 * (2 * P0) * j0 ≤ R0 ∧
    2 * w0 * (R0 * n0 ^ 2) < 2 ^ (w0 - 1) := by
  have h3_5 : (3 : ℕ) ^ 5 ≤ 2 ^ 8 := by norm_num
  have hP_lo : 2 ^ 150 < specP d0 := by
    change 2 ^ 150 < 3 ^ 95
    have h1 : (2 : ℕ) ^ 19 < 3 ^ 12 := by norm_num
    have h2 : (2 : ℕ) ^ 133 < (3 ^ 12) ^ 7 := by
      rw [show (2 : ℕ) ^ 133 = (2 ^ 19) ^ 7 by ring]
      exact Nat.pow_lt_pow_left h1 (by decide)
    have h3 : (2 : ℕ) ^ 17 < 3 ^ 11 := by norm_num
    calc (2 : ℕ) ^ 150 = 2 ^ 133 * 2 ^ 17 := by ring
      _ < (3 ^ 12) ^ 7 * 3 ^ 11 := Nat.mul_lt_mul_of_lt_of_lt h2 h3
      _ = 3 ^ 95 := by ring
  have hP_hi : specP d0 < 2 ^ 151 := by
    change 3 ^ 95 < 2 ^ 151
    have h1 : (3 : ℕ) ^ 41 < 2 ^ 65 := by norm_num
    have h2 : (3 : ℕ) ^ 13 < 2 ^ 21 := by norm_num
    have hsq : ((3 : ℕ) ^ 41) ^ 2 < (2 ^ 65) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
    calc (3 : ℕ) ^ 95 = (3 ^ 41) ^ 2 * 3 ^ 13 := by rw [← pow_mul, ← pow_add]
      _ < (2 ^ 65) ^ 2 * 2 ^ 21 := Nat.mul_lt_mul_of_lt_of_lt hsq h2
      _ = 2 ^ 151 := by rw [← pow_mul, ← pow_add]
  have hS_hi : specS d0 < 2 ^ 155 := by
    change 9 * specP d0 < 2 ^ 155
    have : 9 * specP d0 < 16 * 2 ^ 151 := by omega
    calc 9 * specP d0 < 16 * 2 ^ 151 := this
      _ = 2 ^ 155 := by ring
  have hT_hi : specT d0 < 2 ^ 155 := by
    change 10 * specP d0 < 2 ^ 155
    have : 10 * specP d0 < 16 * 2 ^ 151 := by omega
    calc 10 * specP d0 < 16 * 2 ^ 151 := this
      _ = 2 ^ 155 := by ring
  have hm_hi : m0 < 2 ^ 62 := by
    simp only [m0, D0, M0, d0]; norm_num
  have hP0_hi : P0 < 2 ^ 72 := by
    simp only [P0, m0, D0, M0, d0, specF]; norm_num
  have hn_hi : n0 < 2 ^ 215 := by
    have h3p : 3 * specP d0 < 2 ^ 153 := by
      have : 3 * specP d0 < 4 * 2 ^ 151 := by omega
      calc 3 * specP d0 < 4 * 2 ^ 151 := this
        _ = 2 ^ 153 := by ring
    calc n0 = m0 * (3 * specP d0) := rfl
      _ < 2 ^ 62 * 2 ^ 153 := Nat.mul_lt_mul_of_lt_of_lt hm_hi h3p
      _ = 2 ^ 215 := by ring
  have hfit : 3 * specQ d0 * specF d0 ≤ D0 / 2 := by
    simp only [d0, D0, specQ, specF]; norm_num
  have hQ_lo : 3 * (n0 + 1) * (2 * P0 + 3) ≤ 2 ^ j0 := by
    have h1 : 3 * (n0 + 1) ≤ 2 ^ 217 := by
      have : 3 * (n0 + 1) ≤ 4 * 2 ^ 215 := by omega
      calc 3 * (n0 + 1) ≤ 4 * 2 ^ 215 := this
        _ = 2 ^ 217 := by ring
    have h2 : 2 * P0 + 3 ≤ 2 ^ 74 := by
      have : 2 * P0 + 3 ≤ 4 * 2 ^ 72 := by omega
      calc 2 * P0 + 3 ≤ 4 * 2 ^ 72 := this
        _ = 2 ^ 74 := by ring
    calc 3 * (n0 + 1) * (2 * P0 + 3) ≤ 2 ^ 217 * 2 ^ 74 := Nat.mul_le_mul h1 h2
      _ = 2 ^ 291 := by rw [← pow_add]
      _ ≤ 2 ^ j0 := Nat.pow_le_pow_right (by decide) (by decide)
  have hR_lo : 1 + 96 * (2 * P0) * j0 ≤ R0 := by
    simp only [P0, m0, D0, M0, d0, specF, j0, R0]; norm_num
  have hw_lo : 2 * w0 * (R0 * n0 ^ 2) < 2 ^ (w0 - 1) := by
    have hn2 : n0 ^ 2 < (2 ^ 215) ^ 2 := Nat.pow_lt_pow_left hn_hi (by decide)
    calc 2 * w0 * (R0 * n0 ^ 2)
        < 2 ^ 11 * (2 ^ 90 * (2 ^ 215) ^ 2) := by
          have : 2 * w0 = 2 ^ 11 := by decide
          rw [this]
          exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hn2 (by positivity)) (by positivity)
      _ = 2 ^ 531 := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (w0 - 1) := Nat.pow_le_pow_right (by decide) (by decide)
  exact ⟨hP_lo, hP_hi, hS_hi, hT_hi, hm_hi, hP0_hi, hn_hi, hfit, hQ_lo, hR_lo, hw_lo⟩

/-- Field of order `D0 = 2^21`. -/
abbrev AffK := GaloisField 2 21

lemma card_AffK : Nat.card AffK = D0 := by
  simpa [AffK, D0] using GaloisField.card 2 (n := 21) (by decide)

noncomputable instance instFintypeAffK : Fintype AffK := Fintype.ofFinite AffK

/-- Bipartite incidence graph of the affine plane over `GF(2^21)`. -/
abbrev AffV := (AffK × AffK) ⊕ (AffK × AffK)

def affAdj : AffV → AffV → Prop
  | Sum.inl p, Sum.inr l => p.2 = l.1 * p.1 + l.2
  | Sum.inr l, Sum.inl p => p.2 = l.1 * p.1 + l.2
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

def affSide : AffV → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

lemma affAdj_symm {u v : AffV} (h : affAdj u v) : affAdj v u := by
  cases u <;> cases v <;> exact h

lemma affAdj_side {u v : AffV} (h : affAdj u v) : affSide u ≠ affSide v := by
  cases u <;> cases v <;> simp [affAdj, affSide] at h ⊢

lemma affAdj_no_c4 {u₁ u₂ v₁ v₂ : AffV}
    (h11 : affAdj u₁ v₁) (h12 : affAdj u₁ v₂)
    (h21 : affAdj u₂ v₁) (h22 : affAdj u₂ v₂) : u₁ = u₂ ∨ v₁ = v₂ := by
  have hcore : ∀ (p₁ p₂ l₁ l₂ : AffK × AffK),
      p₁.2 = l₁.1 * p₁.1 + l₁.2 → p₁.2 = l₂.1 * p₁.1 + l₂.2 →
      p₂.2 = l₁.1 * p₂.1 + l₁.2 → p₂.2 = l₂.1 * p₂.1 + l₂.2 →
      p₁ = p₂ ∨ l₁ = l₂ := by
    intro p₁ p₂ l₁ l₂ e11 e12 e21 e22
    by_cases hx : p₁.1 = p₂.1
    · left; ext; exact hx; rw [e11, hx, ← e21]
    · right
      have h1 : (l₁.1 - l₂.1) * p₁.1 + (l₁.2 - l₂.2) = 0 := by
        linear_combination sub_eq_zero.mpr (e11.symm.trans e12)
      have h2 : (l₁.1 - l₂.1) * p₂.1 + (l₁.2 - l₂.2) = 0 := by
        linear_combination sub_eq_zero.mpr (e21.symm.trans e22)
      have h3 : (l₁.1 - l₂.1) * (p₁.1 - p₂.1) = 0 := by linear_combination h1 - h2
      have ha : l₁.1 = l₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hx))
      have hb : l₁.2 = l₂.2 := by rw [ha, sub_self, zero_mul, zero_add] at h1; exact sub_eq_zero.mp h1
      exact Prod.ext ha hb
  cases u₁ with
  | inl p₁ =>
    cases v₁ with
    | inl _ => exact h11.elim
    | inr l₁ =>
      cases u₂ with
      | inl p₂ =>
        cases v₂ with
        | inl _ => exact h12.elim
        | inr l₂ =>
          exact (hcore p₁ p₂ l₁ l₂ h11 h12 h21 h22).imp (congrArg Sum.inl) (congrArg Sum.inr)
      | inr _ => exact h21.elim
  | inr l₁ =>
    cases v₁ with
    | inr _ => exact h11.elim
    | inl p₁ =>
      cases u₂ with
      | inr l₂ =>
        cases v₂ with
        | inr _ => exact h12.elim
        | inl p₂ =>
          exact (hcore p₁ p₂ l₁ l₂ h11 h21 h12 h22).symm.imp (congrArg Sum.inr) (congrArg Sum.inl)
      | inl _ => exact h21.elim

/-- Explicit `D0/2`-regular orientation and 9-group palette assignment with `q0` witnesses per group. -/
theorem exists_aff_oriented_palettes :
    ∃ (dir : AffV → AffV → Prop)
      (assign : AffV → SpecIdx d0 → Finset AffV)
      (pal : AffV → SpecIdx d0 → AffV → Finset (Fin 9))
      (witGrp : AffV → SpecIdx d0 → AffV → Option (Fin 3)),
      (∀ u v, dir u v → affAdj u v) ∧
      (∀ u v, dir u v → ¬ dir v u) ∧
      (∀ u v, affAdj u v → dir u v ∨ dir v u) ∧
      (∀ v σ, (assign v σ).card = 3 * specQ d0) ∧
      (∀ v σ u, u ∈ assign v σ → dir v u) ∧
      (∀ v σ₁ σ₂, σ₁ ≠ σ₂ → Disjoint (assign v σ₁) (assign v σ₂)) ∧
      (∀ v σ, pal v σ v = {0, 1}) ∧
      (∀ v σ u, u ≠ v → (pal v σ u).card = 3) ∧
      (∀ v σ u w, affAdj u w →
        ¬ ((u = v ∧ w ∈ assign v σ) ∨ (w = v ∧ u ∈ assign v σ)) →
        Disjoint (pal v σ u) (pal v σ w)) ∧
      (∀ v σ u, u ∈ assign v σ → ∃ b : Fin 3, witGrp v σ u = some b) ∧
      (∀ v σ u, u ∉ assign v σ → witGrp v σ u = none) ∧
      (∀ v σ u (g : Fin 9), witGrp v σ u = some ⟨g.1 / 3, by omega⟩ → g ∈ pal v σ u) ∧
      (∀ v σ (b : Fin 3),
        (Finset.univ.filter (fun u => witGrp v σ u = some b)).card = specQ d0) := by
  classical
  have hcardK : Fintype.card AffK = D0 := by rw [← Nat.card_eq_fintype_card]; exact card_AffK
  let eK : Fin D0 ≃ AffK := (Equiv.cast (congrArg Fin hcardK.symm)).trans (Fintype.equivFin AffK).symm
  let S : Finset AffK := Finset.univ.filter (fun k => (eK.symm k).1 < D0 / 2)
  have hScard : S.card = D0 / 2 := by
    let eS : {k : AffK // (eK.symm k).1 < D0 / 2} ≃ Fin (D0 / 2) := {
      toFun := fun x => ⟨(eK.symm x.1).1, x.2⟩
      invFun := fun i => ⟨eK ⟨i.1, by omega⟩, by simp⟩
      left_inv := fun ⟨k, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨i, _⟩ => Fin.ext (by simp)
    }
    rw [show S.card = Fintype.card {k : AffK // (eK.symm k).1 < D0 / 2} from by rw [Fintype.card_subtype],
        Fintype.card_congr eS, Fintype.card_fin]
  have hScompl : (Finset.univ \ S).card = D0 / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardK, hScard]; simp [D0]
  let dir : AffV → AffV → Prop := fun u v =>
    match u, v with
    | Sum.inl p, Sum.inr l => p.2 = l.1 * p.1 + l.2 ∧ l.1 + p.1 ∈ S
    | Sum.inr l, Sum.inl p => p.2 = l.1 * p.1 + l.2 ∧ l.1 + p.1 ∉ S
    | _, _ => False
  have hout_card : ∀ v : AffV, (Finset.univ.filter (dir v)).card = D0 / 2 := fun v => by
    cases v with
    | inl p =>
      rw [← hScard]
      refine Finset.card_bij (fun u _ => match u with | Sum.inr l => l.1 + p.1 | Sum.inl _ => 0) ?_ ?_ ?_
      · intro u hu; cases u with
        | inl _ => simp [dir] at hu
        | inr l => exact (Finset.mem_filter.mp hu).2.2
      · intro u₁ hu₁ u₂ hu₂ heq
        cases u₁ with | inl _ => simp [dir] at hu₁ | inr l₁ =>
        cases u₂ with | inl _ => simp [dir] at hu₂ | inr l₂ =>
        dsimp at heq
        have ha : l₁.1 = l₂.1 := add_right_cancel heq
        have h1 := (Finset.mem_filter.mp hu₁).2.1; have h2 := (Finset.mem_filter.mp hu₂).2.1
        rw [ha] at h1
        exact congrArg Sum.inr (Prod.ext ha (add_left_cancel (h1.symm.trans h2)))
      · intro k hk
        exact ⟨Sum.inr (k - p.1, p.2 - (k - p.1) * p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by ring, by simpa using hk⟩⟩, by simp⟩
    | inr l =>
      rw [← hScompl]
      refine Finset.card_bij (fun u _ => match u with | Sum.inl p => l.1 + p.1 | Sum.inr _ => 0) ?_ ?_ ?_
      · intro u hu; cases u with
        | inr _ => simp [dir] at hu
        | inl p => exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        cases u₁ with | inr _ => simp [dir] at hu₁ | inl p₁ =>
        cases u₂ with | inr _ => simp [dir] at hu₂ | inl p₂ =>
        dsimp at heq
        have hx : p₁.1 = p₂.1 := add_left_cancel heq
        have h1 := (Finset.mem_filter.mp hu₁).2.1; have h2 := (Finset.mem_filter.mp hu₂).2.1
        exact congrArg Sum.inl (Prod.ext hx (by rw [h1, h2, hx]))
      · intro k hk
        exact ⟨Sum.inl (k - l.1, l.1 * (k - l.1) + l.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, by simpa using (Finset.mem_sdiff.mp hk).2⟩⟩, by simp⟩
  have hfit : 3 * specQ d0 * specF d0 ≤ D0 / 2 := param_bounds.2.2.2.2.2.2.2.1
  let eσ : Fin (specF d0) ≃ SpecIdx d0 :=
    (Equiv.cast (congrArg Fin (card_specIdx d0).symm)).trans (Fintype.equivFin _).symm
  let outEquiv : ∀ v : AffV, Fin (D0 / 2) ≃ {u : AffV // dir v u} := fun v =>
    (Equiv.cast (congrArg Fin (by rw [← hout_card v, Fintype.card_subtype]))).trans (Fintype.equivFin _).symm
  let slotEmb : Fin (specF d0) → Fin (3 * specQ d0) → Fin (D0 / 2) := fun i k =>
    ⟨i.1 * (3 * specQ d0) + k.1, by have hi : i.1 + 1 ≤ specF d0 := i.2; have hk := k.2; nlinarith⟩
  have hslot_inj : ∀ i₁ k₁ i₂ k₂, slotEmb i₁ k₁ = slotEmb i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂ := by
    intro i₁ k₁ i₂ k₂ heq
    have hv : i₁.1 * (3 * specQ d0) + k₁.1 = i₂.1 * (3 * specQ d0) + k₂.1 := congrArg Fin.val heq
    have h1 := k₁.2; have h2 := k₂.2
    have hi : i₁.1 = i₂.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_right (3 * specQ d0) (show i₁.1 + 1 ≤ i₂.1 by omega); nlinarith
      · have := Nat.mul_le_mul_right (3 * specQ d0) (show i₂.1 + 1 ≤ i₁.1 by omega); nlinarith
    exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv; exact Nat.add_left_cancel hv)⟩
  let assign : AffV → SpecIdx d0 → Finset AffV := fun v σ =>
    Finset.univ.image (fun k : Fin (3 * specQ d0) => (outEquiv v (slotEmb (eσ.symm σ) k)).1)
  let witGrp : AffV → SpecIdx d0 → AffV → Option (Fin 3) := fun v σ u =>
    if h : ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u then
      some ⟨(Classical.choose h).1 / specQ d0, by
        have hq : 0 < specQ d0 := by simp [specQ, d0]
        have hk := (Classical.choose h).2
        exact (Nat.div_lt_iff_lt_mul hq).mpr (by linarith)⟩
    else none
  let tripleOf : Fin 3 → Finset (Fin 9)
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {3, 4, 5}
    | ⟨2, _⟩ => {6, 7, 8}
  have htriple_card : ∀ b : Fin 3, (tripleOf b).card = 3 := fun b => by fin_cases b <;> decide
  have htriple_mem : ∀ (g : Fin 9), g ∈ tripleOf ⟨g.1 / 3, by omega⟩ := by
    intro g; fin_cases g <;> dsimp [tripleOf] <;> decide
  let palDist1 : AffV → SpecIdx d0 → AffV → Finset (Fin 9) := fun v σ u =>
    match witGrp v σ u with
    | some b => tripleOf b
    | none => {2, 3, 4}
  have hpal1_card : ∀ v σ u, (palDist1 v σ u).card = 3 := fun v σ u => by
    simp only [palDist1]; cases witGrp v σ u with
    | some b => exact htriple_card b
    | none => decide
  let defSide : Bool → Finset (Fin 9)
    | false => {0, 1, 2}
    | true => {3, 4, 5}
  have hdef_card : ∀ s : Bool, (defSide s).card = 3 := fun s => by cases s <;> decide
  have hdef_disj : ∀ s₁ s₂ : Bool, s₁ ≠ s₂ → Disjoint (defSide s₁) (defSide s₂) := by
    intro s₁ s₂ h; cases s₁ <;> cases s₂ <;> first | exact (h rfl).elim | decide
  let pick3 : Finset (Fin 9) → Finset (Fin 9) := fun avoid =>
    ((Finset.univ \ avoid).toList.take 3).toFinset
  have hpick3_sub : ∀ avoid : Finset (Fin 9), pick3 avoid ⊆ Finset.univ \ avoid := by
    intro avoid x hx
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hpick3_card : ∀ avoid : Finset (Fin 9), avoid.card ≤ 6 → (pick3 avoid).card = 3 := by
    intro avoid ha
    have hlen : 3 ≤ (Finset.univ \ avoid).toList.length := by
      rw [Finset.length_toList, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hnd : ((Finset.univ \ avoid).toList.take 3).Nodup := (Finset.nodup_toList _).take
    dsimp only [pick3]; rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left hlen]
  let pal : AffV → SpecIdx d0 → AffV → Finset (Fin 9) := fun v σ u =>
    if u = v then {0, 1}
    else if affAdj v u then palDist1 v σ u
    else if h2 : ∃ w : AffV, affAdj v w ∧ affAdj w u then
      pick3 (palDist1 v σ (Classical.choose h2) ∪ defSide (!affSide u))
    else defSide (affSide u)
  have hpal_disj1 : ∀ v σ u, u ≠ v → affAdj v u → u ∉ assign v σ → Disjoint {0, 1} (pal v σ u) := by
    intro v σ u huv hadj hna
    have hn : witGrp v σ u = none := by
      have : ¬ ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u :=
        fun ⟨k, hk⟩ => hna (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      simp [witGrp, dif_neg this]
    simp only [pal, if_neg huv, if_pos hadj, palDist1, hn]
    decide
  have hpal_d2_avoid : ∀ v σ u w, u ≠ v → ¬ affAdj v u → affAdj v w → affAdj w u →
      Disjoint (pal v σ u) (palDist1 v σ w) ∧ Disjoint (pal v σ u) (defSide (!affSide u)) := by
    intro v σ u w huv hnadj hvw hwu
    have h2 : ∃ x : AffV, affAdj v x ∧ affAdj x u := ⟨w, hvw, hwu⟩
    have hch : Classical.choose h2 = w := by
      have hs := Classical.choose_spec h2
      rcases affAdj_no_c4 hs.1 hvw (affAdj_symm hs.2) (affAdj_symm hwu) with h | h
      · exact (huv h.symm).elim
      · exact h
    have hsub : pal v σ u ⊆ Finset.univ \ (palDist1 v σ w ∪ defSide (!affSide u)) := by
      simp only [pal, if_neg huv, if_neg hnadj, dif_pos h2, hch]; exact hpick3_sub _
    have hd := Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint
    exact Finset.disjoint_union_right.mp hd
  refine ⟨dir, assign, pal, witGrp,
    by rintro (p | l) (p' | l') h <;> simp only [dir] at h <;> first | exact h.elim | exact h.1,
    by rintro (p | l) (p' | l') h1 h2 <;> simp only [dir] at h1 h2 <;> first | exact h1.elim | exact h2.2 h1.2 | exact h1.2 h2.2,
    by rintro (p | l) (p' | l') h
       · exact h.elim
       · by_cases hs : l'.1 + p.1 ∈ S
         · exact Or.inl ⟨h, hs⟩
         · exact Or.inr ⟨h, hs⟩
       · by_cases hs : l.1 + p'.1 ∈ S
         · exact Or.inr ⟨h, hs⟩
         · exact Or.inl ⟨h, hs⟩
       · exact h.elim,
    fun v σ => by
      rw [Finset.card_image_of_injective _ (fun k₁ k₂ h =>
        (hslot_inj _ _ _ _ ((outEquiv v).injective (Subtype.ext h))).2),
        Finset.card_univ, Fintype.card_fin],
    fun v σ u hu => by rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩; exact (outEquiv v _).2,
    fun v σ₁ σ₂ hne => Finset.disjoint_left.mpr fun u h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hk⟩
      exact hne (eσ.symm.injective (hslot_inj _ _ _ _ ((outEquiv v).injective (Subtype.ext hk))).1.symm),
    fun v σ => by simp [pal],
    fun v σ u huv => by
      simp only [pal, if_neg huv]
      by_cases h1 : affAdj v u
      · rw [if_pos h1]; exact hpal1_card v σ u
      · rw [if_neg h1]
        by_cases h2 : ∃ w, affAdj v w ∧ affAdj w u
        · rw [dif_pos h2]
          exact hpick3_card _ ((Finset.card_union_le _ _).trans (by rw [hpal1_card, hdef_card]))
        · rw [dif_neg h2]; exact hdef_card _
    ,
    -- Edge disjointness
    fun v σ u w huw hna => by
      have hside : affSide u ≠ affSide w := affAdj_side huw
      by_cases huv : u = v
      · subst huv
        have hwna : w ∉ assign u σ := fun h => hna (Or.inl ⟨rfl, h⟩)
        simp only [pal, if_pos rfl]
        exact hpal_disj1 u σ w (fun h => hside (congrArg affSide h.symm)) huw hwna
      · by_cases hwv : w = v
        · subst hwv
          have huna : u ∉ assign w σ := fun h => hna (Or.inr ⟨rfl, h⟩)
          simp only [pal, if_pos rfl]
          exact (hpal_disj1 w σ u huv (affAdj_symm huw) huna).symm
        · by_cases h1u : affAdj v u
          · have h1w : ¬ affAdj v w := fun hw =>
              hside ((Bool.eq_iff_iff.mpr (by
                have a1 := affAdj_side h1u; have a2 := affAdj_side hw
                cases hv : affSide v <;> cases hu : affSide u <;> cases hw : affSide w <;> simp [hv, hu, hw] at a1 a2 ⊢)))
            simp only [pal, if_neg huv, if_pos h1u]
            exact (hpal_d2_avoid v σ w u hwv h1w h1u huw).1.symm
          · by_cases h1w : affAdj v w
            · simp only [pal, if_neg hwv, if_pos h1w]
              exact (hpal_d2_avoid v σ u w huv h1u h1w (affAdj_symm huw)).1
            · by_cases h2u : ∃ x, affAdj v x ∧ affAdj x u
              · have h2w : ¬ ∃ x, affAdj v x ∧ affAdj x w := fun ⟨y, hy1, hy2⟩ => by
                  rcases h2u with ⟨x, hx1, hx2⟩
                  have sx := affAdj_side hx1; have su := affAdj_side hx2
                  have sy := affAdj_side hy1; have sw := affAdj_side hy2
                  cases hv' : affSide v <;> cases hx' : affSide x <;> cases hy' : affSide y <;>
                    cases hu' : affSide u <;> cases hw' : affSide w <;>
                    simp [hv', hx', hy', hu', hw'] at sx su sy sw hside
                have hs : affSide w = !affSide u := by
                  cases hsu : affSide u <;> cases hsw : affSide w <;> simp [hsu, hsw] at hside ⊢
                have hw_def : pal v σ w = defSide (!affSide u) := by
                  simp only [pal, if_neg hwv, if_neg h1w, dif_neg h2w, hs]
                rw [hw_def]
                rcases h2u with ⟨x, hx1, hx2⟩
                exact (hpal_d2_avoid v σ u x huv h1u hx1 hx2).2
              · by_cases h2w : ∃ x, affAdj v x ∧ affAdj x w
                · have hs : affSide u = !affSide w := by
                    cases hsu : affSide u <;> cases hsw : affSide w <;> simp [hsu, hsw] at hside ⊢
                  have hu_def : pal v σ u = defSide (!affSide w) := by
                    simp only [pal, if_neg huv, if_neg h1u, dif_neg h2u, hs]
                  rw [hu_def]
                  rcases h2w with ⟨x, hx1, hx2⟩
                  exact (hpal_d2_avoid v σ w x hwv h1w hx1 hx2).2.symm
                · simp only [pal, if_neg huv, if_neg h1u, dif_neg h2u, if_neg hwv, if_neg h1w, dif_neg h2w]
                  exact hdef_disj _ _ hside,
    -- witGrp properties
    fun v σ u hu => by
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      have h : ∃ k' : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k')).1 =
          (outEquiv v (slotEmb (eσ.symm σ) k)).1 := ⟨k, rfl⟩
      have hq : 0 < specQ d0 := by simp [specQ, d0]
      refine ⟨⟨(Classical.choose h).1 / specQ d0, (Nat.div_lt_iff_lt_mul hq).mpr (by have := (Classical.choose h).2; linarith)⟩, ?_⟩
      simp [witGrp, dif_pos h],
    fun v σ u hu => by
      have h : ¬ ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u :=
        fun ⟨k, hk⟩ => hu (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      simp [witGrp, dif_neg h],
    fun v σ u g hwg => by
      have h : ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u := by
        by_contra hno; simp [witGrp, dif_neg hno] at hwg
      have hdir := (Classical.choose_spec h) ▸ (outEquiv v _).2
      have hadj : affAdj v u := by cases v <;> cases u <;> simp only [dir] at hdir <;> first | exact hdir.elim | exact hdir.1
      have hne : u ≠ v := fun heq => by
        subst heq; exact affAdj_side hadj rfl
      simp only [pal, if_neg hne, if_pos hadj, palDist1, hwg]
      exact htriple_mem g,
    fun v σ b => by
      have hq : 0 < specQ d0 := by simp [specQ, d0]
      have hbij1 : (Finset.univ.filter (fun u => witGrp v σ u = some b)).card =
          (Finset.univ.filter (fun k : Fin (3 * specQ d0) => k.1 / specQ d0 = b.1)).card := by
        refine Finset.card_bij (fun u hu => Classical.choose (show ∃ k : Fin (3 * specQ d0),
            (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u by
          by_contra hno; have := (Finset.mem_filter.mp hu).2; simp [witGrp, dif_neg hno] at this)) ?_ ?_ ?_
        · intro u hu
          have h : ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u := by
            by_contra hno; have := (Finset.mem_filter.mp hu).2; simp [witGrp, dif_neg hno] at this
          have hg := (Finset.mem_filter.mp hu).2
          simp only [witGrp, dif_pos h, Option.some.injEq] at hg
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hg⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 : ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u₁ := by
            by_contra hno; have := (Finset.mem_filter.mp hu₁).2; simp [witGrp, dif_neg hno] at this
          have h2 : ∃ k : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k)).1 = u₂ := by
            by_contra hno; have := (Finset.mem_filter.mp hu₂).2; simp [witGrp, dif_neg hno] at this
          rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq]
        · intro k hk
          let u := (outEquiv v (slotEmb (eσ.symm σ) k)).1
          have h : ∃ k' : Fin (3 * specQ d0), (outEquiv v (slotEmb (eσ.symm σ) k')).1 = u := ⟨k, rfl⟩
          have hch : Classical.choose h = k :=
            (hslot_inj _ _ _ _ ((outEquiv v).injective (Subtype.ext (Classical.choose_spec h)))).2
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [witGrp, dif_pos h, hch, Option.some.injEq]
            exact Fin.ext (Finset.mem_filter.mp hk).2⟩, hch⟩
      rw [hbij1]
      have hbij2 : (Finset.univ.filter (fun k : Fin (3 * specQ d0) => k.1 / specQ d0 = b.1)).card =
          (Finset.univ : Finset (Fin (specQ d0))).card := by
        refine Finset.card_bij (fun k _ => ⟨k.1 % specQ d0, Nat.mod_lt _ hq⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ heq
          have d1 := (Finset.mem_filter.mp hk₁).2; have d2 := (Finset.mem_filter.mp hk₂).2
          have m1 : k₁.1 % specQ d0 = k₂.1 % specQ d0 := congrArg Fin.val heq
          apply Fin.ext
          have h1 := Nat.div_add_mod k₁.1 (specQ d0)
          have h2 := Nat.div_add_mod k₂.1 (specQ d0)
          rw [d1, m1] at h1; rw [d2] at h2; omega
        · intro r _
          refine ⟨⟨b.1 * specQ d0 + r.1, by have hb : b.1 + 1 ≤ 3 := b.2; have := r.2; nlinarith⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt r.2, zero_add]⟩,
            Fin.ext (by dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2])⟩
      rw [hbij2, Finset.card_univ, Fintype.card_fin]⟩

section FiniteProb

/-- Fraction of a finite nonempty type satisfying a predicate (pure `Finset` counting). -/
noncomputable def badFrac {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  by classical exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

lemma badFrac_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ badFrac P := by
  classical
  simp only [badFrac]; positivity

lemma badFrac_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    badFrac P ≤ badFrac Q := by
  classical
  simp only [badFrac]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩

lemma badFrac_union_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (P : ι → Ω → Prop) :
    badFrac (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, badFrac (P i) := by
  classical
  simp only [badFrac, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun ω => ∃ i ∈ I, P i ω) ⊆
      I.biUnion (fun i => Finset.univ.filter (P i)) := fun ω hω => by
    rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi, hp⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hle : (Finset.univ.filter (fun ω => ∃ i ∈ I, P i ω)).card ≤
      ∑ i ∈ I, (Finset.univ.filter (P i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : ((Finset.univ.filter (fun ω => ∃ i ∈ I, P i ω)).card : ℝ) ≤
      ((∑ i ∈ I, (Finset.univ.filter (P i)).card : ℕ) : ℝ) := Nat.cast_le.mpr hle
  rw [Nat.cast_sum] at hreal
  refine le_trans (le_of_eq (congrArg Nat.cast (congrArg Finset.card (by ext ω; simp)))) hreal

lemma badFrac_prod_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    (P : Ω₁ → Ω₂ → Prop) {r : ℝ} (h : ∀ ω₁ : Ω₁, badFrac (P ω₁) ≤ r) :
    badFrac (fun p : Ω₁ × Ω₂ => P p.1 p.2) ≤ r := by
  classical
  have hpos1 : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by positivity
  simp only [badFrac, Fintype.card_prod, Nat.cast_mul]
  have hsum : ((Finset.univ.filter (fun p : Ω₁ × Ω₂ => P p.1 p.2)).card : ℝ) =
      ∑ ω₁ : Ω₁, ((Finset.univ.filter (P ω₁)).card : ℝ) := by
    have hn : (Finset.univ.filter (fun p : Ω₁ × Ω₂ => P p.1 p.2)).card =
        ∑ ω₁ : Ω₁, (Finset.univ.filter (P ω₁)).card := by
      have hbi : Finset.univ.filter (fun p : Ω₁ × Ω₂ => P p.1 p.2) =
          (Finset.univ : Finset Ω₁).biUnion (fun ω₁ => (Finset.univ.filter (P ω₁)).map
            ⟨fun ω₂ => (ω₁, ω₂), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨a, b, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun ω₁ _ => Finset.card_map _
      · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨_, _, h⟩
        exact hab (Prod.mk.inj h).1.symm
    exact_mod_cast hn
  rw [hsum]
  by_cases h2 : Fintype.card Ω₂ = 0
  · simp [h2]; exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (h (Classical.arbitrary Ω₁))
  · have hpos2 : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := by positivity
    rw [div_le_iff₀ (mul_pos hpos1 hpos2)]
    calc ∑ ω₁ : Ω₁, ((Finset.univ.filter (P ω₁)).card : ℝ)
        ≤ ∑ _ω₁ : Ω₁, r * (Fintype.card Ω₂ : ℝ) := Finset.sum_le_sum fun ω₁ _ =>
            (div_le_iff₀ hpos2).mp (by simpa [badFrac] using h ω₁)
      _ = r * ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) := by simp; ring

lemma badFrac_pi_indep_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (P : ∀ i, α i → Prop) {r : ι → ℝ}
    (hr : ∀ i ∈ S, 0 ≤ r i) (hP : ∀ i ∈ S, badFrac (P i) ≤ r i) :
    badFrac (fun f : ∀ i, α i => ∀ i ∈ S, P i (f i)) ≤ ∏ i ∈ S, r i := by
  classical
  have hcard : (Finset.univ.filter (fun f : ∀ i, α i => ∀ i ∈ S, P i (f i))).card =
      ∏ i : ι, (if i ∈ S then (Finset.univ.filter (P i)).card else Fintype.card (α i)) := by
    let T : ∀ i, Finset (α i) := fun i => if i ∈ S then Finset.univ.filter (P i) else Finset.univ
    have heq : Finset.univ.filter (fun f : ∀ i, α i => ∀ i ∈ S, P i (f i)) = Fintype.piFinset T := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
      constructor
      · intro hf i; by_cases hi : i ∈ S <;> simp [hi, hf i]
      · intro hf i hi; simpa [hi] using hf i
    rw [heq, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [T, hi]
  have hcast : ((Finset.univ.filter (fun f : ∀ i, α i => ∀ i ∈ S, P i (f i))).card : ℝ) =
      ∏ i : ι, ((if i ∈ S then (Finset.univ.filter (P i)).card else Fintype.card (α i) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  simp only [badFrac, Fintype.card_pi, Nat.cast_prod]
  refine le_trans (le_of_eq (congrArg (· / ∏ i : ι, (Fintype.card (α i) : ℝ))
    ((congrArg Nat.cast (congrArg Finset.card (by ext f; simp))).trans hcast))) ?_
  calc (∏ i : ι, ((if i ∈ S then (Finset.univ.filter (P i)).card else Fintype.card (α i) : ℕ) : ℝ)) / ∏ i : ι, (Fintype.card (α i) : ℝ)
    _ = ∏ i : ι, ((if i ∈ S then (Finset.univ.filter (P i)).card else Fintype.card (α i) : ℕ) : ℝ) / (Fintype.card (α i) : ℝ) := by
        rw [← Finset.prod_div_distrib]
    _ ≤ ∏ i ∈ S, r i := by
      calc ∏ i : ι, ((if i ∈ S then (Finset.univ.filter (P i)).card else Fintype.card (α i) : ℕ) : ℝ) / (Fintype.card (α i) : ℝ)
          ≤ ∏ i : ι, (if i ∈ S then r i else 1) := by
            refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
            by_cases hi : i ∈ S
            · simp only [if_pos hi]; simpa [badFrac] using hP i hi
            · simp only [if_neg hi]
              by_cases hc : Fintype.card (α i) = 0
              · simp [hc]
              · rw [div_self (by positivity)]
        _ = ∏ i ∈ S, r i := by simp [Finset.prod_ite_mem]

lemma exists_good_of_sum_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {E₁ E₂ E₃ E₄ E₅ : Ω → Prop}
    (hlt : badFrac E₁ + badFrac E₂ + badFrac E₃ + badFrac E₄ + badFrac E₅ < 1) :
    ∃ ω : Ω, ¬ E₁ ω ∧ ¬ E₂ ω ∧ ¬ E₃ ω ∧ ¬ E₄ ω ∧ ¬ E₅ ω := by
  classical
  by_contra hall; push Not at hall
  have hcov : Finset.univ =
      (Finset.univ.filter E₁) ∪ (Finset.univ.filter E₂) ∪ (Finset.univ.filter E₃) ∪
      (Finset.univ.filter E₄) ∪ (Finset.univ.filter E₅) := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_contra hno; push Not at hno
    exact hno.2 (hall ω hno.1.1.1.1 hno.1.1.1.2 hno.1.1.2 hno.1.2)
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  have hle : (Fintype.card Ω : ℝ) ≤
      (Finset.univ.filter E₁).card + (Finset.univ.filter E₂).card +
      (Finset.univ.filter E₃).card + (Finset.univ.filter E₄).card +
      (Finset.univ.filter E₅).card := by
    have hn : Fintype.card Ω ≤ (Finset.univ.filter E₁).card + (Finset.univ.filter E₂).card +
        (Finset.univ.filter E₃).card + (Finset.univ.filter E₄).card + (Finset.univ.filter E₅).card := by
      calc Fintype.card Ω = (Finset.univ : Finset Ω).card := rfl
        _ = _ := by rw [hcov]
        _ ≤ _ := by
          linarith [Finset.card_union_le ((Finset.univ.filter E₁) ∪ (Finset.univ.filter E₂) ∪ (Finset.univ.filter E₃) ∪ (Finset.univ.filter E₄)) (Finset.univ.filter E₅),
                    Finset.card_union_le ((Finset.univ.filter E₁) ∪ (Finset.univ.filter E₂) ∪ (Finset.univ.filter E₃)) (Finset.univ.filter E₄),
                    Finset.card_union_le ((Finset.univ.filter E₁) ∪ (Finset.univ.filter E₂)) (Finset.univ.filter E₃),
                    Finset.card_union_le (Finset.univ.filter E₁) (Finset.univ.filter E₂)]
    exact_mod_cast hn
  simp only [badFrac] at hlt
  have : 1 ≤ ((Finset.univ.filter E₁).card : ℝ) / Fintype.card Ω +
      (Finset.univ.filter E₂).card / Fintype.card Ω +
      (Finset.univ.filter E₃).card / Fintype.card Ω +
      (Finset.univ.filter E₄).card / Fintype.card Ω +
      (Finset.univ.filter E₅).card / Fintype.card Ω := by
    rw [← add_div, ← add_div, ← add_div, ← add_div, le_div_iff₀ hpos, one_mul]; exact hle
  linarith

/-- Binomial mode lower bound: `C(s, a) * (a/s)^a * (1 - a/s)^(s - a) ≥ 1 / (s + 1)`. -/
lemma binomial_mode_ge {s a : ℕ} (hs : 0 < s) (ha : a ≤ s) :
    1 / ((s + 1 : ℕ) : ℝ) ≤
      (Nat.choose s a : ℝ) * ((a : ℝ) / s) ^ a * (1 - (a : ℝ) / s) ^ (s - a) := by
  have hsR : (0 : ℝ) < s := by positivity
  let p : ℕ → ℝ := fun k => (Nat.choose s k : ℝ) * ((a : ℝ) / s) ^ k * (1 - (a : ℝ) / s) ^ (s - k)
  have hp_sum : ∑ k ∈ Finset.range (s + 1), p k = 1 := by
    have := add_pow ((a : ℝ) / s) (1 - (a : ℝ) / s) s
    rw [show (a : ℝ) / s + (1 - (a : ℝ) / s) = 1 by ring, one_pow] at this
    refine (Finset.sum_congr rfl fun k _ => ?_).trans this.symm
    simp only [p]; ring
  have hp_le : ∀ k ∈ Finset.range (s + 1), p k ≤ p a := by
    intro k hk; have hks : k ≤ s := by have := Finset.mem_range.mp hk; omega
    by_cases ha0 : a = 0
    · subst a; by_cases hk0 : k = 0
      · subst k; rfl
      · simp [p, hk0]
    · by_cases has : a = s
      · subst a; by_cases hks' : k = s
        · subst k; rfl
        · have : 1 - (s : ℝ) / s = 0 := by field_simp; ring
          simp [p, this, zero_pow (show s - k ≠ 0 by omega)]; positivity
      · have hq0 : (0 : ℝ) < (a : ℝ) / s := by positivity
        have hq1 : (0 : ℝ) < 1 - (a : ℝ) / s := by
          have : (a : ℝ) < s := by exact_mod_cast (show a < s by omega)
          rw [sub_pos, div_lt_one hsR]; exact this
        have hup : ∀ m : ℕ, m < a → p m ≤ p (m + 1) := fun m hm => by
          have hm1 : (m + 1 : ℕ) ≤ s := by omega
          have hch : (Nat.choose s (m + 1) : ℝ) * (m + 1 : ℝ) = (Nat.choose s m : ℝ) * (s - m : ℝ) := by
            have hnat : (Nat.choose s (m + 1) * (m + 1) : ℕ) = Nat.choose s m * (s - m) :=
              Nat.choose_succ_right_eq s m
            have hcast : ((Nat.choose s (m + 1) * (m + 1) : ℕ) : ℝ) = ((Nat.choose s m * (s - m) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
            exact hcast
          have hpow1 : ((a : ℝ) / s) ^ (m + 1) = ((a : ℝ) / s) ^ m * ((a : ℝ) / s) := pow_succ _ _
          have hpow2 : (1 - (a : ℝ) / s) ^ (s - m) = (1 - (a : ℝ) / s) ^ (s - (m + 1)) * (1 - (a : ℝ) / s) := by
            rw [show s - m = (s - (m + 1)) + 1 by omega, pow_succ]
          have hrat : (m + 1 : ℝ) * (1 - (a : ℝ) / s) ≤ (s - m : ℝ) * ((a : ℝ) / s) := by
            rw [show (1 - (a : ℝ) / s) = ((s : ℝ) - a) / s by field_simp]
            rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hsR]
            have : (m : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hm
            nlinarith
          have hnn : 0 ≤ (Nat.choose s m : ℝ) * ((a : ℝ) / s) ^ m * (1 - (a : ℝ) / s) ^ (s - (m + 1)) := by positivity
          have hmul : p m * (m + 1 : ℝ) ≤ p (m + 1) * (m + 1 : ℝ) := by
            calc p m * (m + 1 : ℝ)
                = ((Nat.choose s m : ℝ) * ((a : ℝ) / s) ^ m * (1 - (a : ℝ) / s) ^ (s - (m + 1))) *
                    ((m + 1 : ℝ) * (1 - (a : ℝ) / s)) := by simp only [p, hpow2]; ring
              _ ≤ ((Nat.choose s m : ℝ) * ((a : ℝ) / s) ^ m * (1 - (a : ℝ) / s) ^ (s - (m + 1))) *
                    ((s - m : ℝ) * ((a : ℝ) / s)) := mul_le_mul_of_nonneg_left hrat hnn
              _ = ((Nat.choose s m : ℝ) * (s - m : ℝ)) * ((a : ℝ) / s) ^ (m + 1) * (1 - (a : ℝ) / s) ^ (s - (m + 1)) := by
                  rw [hpow1]; ring
              _ = p (m + 1) * (m + 1 : ℝ) := by rw [← hch]; simp only [p]; ring
          exact le_of_mul_le_mul_right hmul (by positivity)
        have hdn : ∀ m : ℕ, a ≤ m → m < s → p (m + 1) ≤ p m := fun m hm hms => by
          have hch : (Nat.choose s (m + 1) : ℝ) * (m + 1 : ℝ) = (Nat.choose s m : ℝ) * (s - m : ℝ) := by
            have hnat : (Nat.choose s (m + 1) * (m + 1) : ℕ) = Nat.choose s m * (s - m) :=
              Nat.choose_succ_right_eq s m
            have hcast : ((Nat.choose s (m + 1) * (m + 1) : ℕ) : ℝ) = ((Nat.choose s m * (s - m) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
            exact hcast
          have hpow1 : ((a : ℝ) / s) ^ (m + 1) = ((a : ℝ) / s) ^ m * ((a : ℝ) / s) := pow_succ _ _
          have hpow2 : (1 - (a : ℝ) / s) ^ (s - m) = (1 - (a : ℝ) / s) ^ (s - (m + 1)) * (1 - (a : ℝ) / s) := by
            rw [show s - m = (s - (m + 1)) + 1 by omega, pow_succ]
          have hrat : (s - m : ℝ) * ((a : ℝ) / s) ≤ (m + 1 : ℝ) * (1 - (a : ℝ) / s) := by
            rw [show (1 - (a : ℝ) / s) = ((s : ℝ) - a) / s by field_simp]
            rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hsR]
            have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have : (a : ℝ) ≤ (s : ℝ) := by exact_mod_cast ha
            nlinarith
          have hnn : 0 ≤ (Nat.choose s m : ℝ) * ((a : ℝ) / s) ^ m * (1 - (a : ℝ) / s) ^ (s - (m + 1)) := by positivity
          have hmul : p (m + 1) * (m + 1 : ℝ) ≤ p m * (m + 1 : ℝ) := by
            calc p (m + 1) * (m + 1 : ℝ)
                = ((Nat.choose s m : ℝ) * (s - m : ℝ)) * ((a : ℝ) / s) ^ (m + 1) * (1 - (a : ℝ) / s) ^ (s - (m + 1)) := by
                  simp only [p]; rw [← hch]; ring
              _ = ((Nat.choose s m : ℝ) * ((a : ℝ) / s) ^ m * (1 - (a : ℝ) / s) ^ (s - (m + 1))) *
                    ((s - m : ℝ) * ((a : ℝ) / s)) := by rw [hpow1]; ring
              _ ≤ ((Nat.choose s m : ℝ) * ((a : ℝ) / s) ^ m * (1 - (a : ℝ) / s) ^ (s - (m + 1))) *
                    ((m + 1 : ℝ) * (1 - (a : ℝ) / s)) := mul_le_mul_of_nonneg_left hrat hnn
              _ = p m * (m + 1 : ℝ) := by simp only [p, hpow2]; ring
          exact le_of_mul_le_mul_right hmul (by positivity)
        rcases le_or_gt k a with hle | hgt
        · have hwalk : ∀ m : ℕ, m ≤ a → p m ≤ p a := by
            intro m hm
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm
            induction t generalizing m with
            | zero => simp at ht; subst ht; rfl
            | succ t ih =>
              exact (hup m (by omega)).trans (ih (m + 1) (by omega) (by omega))
          exact hwalk k hle
        · have hwalk : ∀ m : ℕ, a ≤ m → m ≤ s → p m ≤ p a := by
            intro m h1 h2
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h1
            induction t generalizing m with
            | zero => simp at ht; subst ht; rfl
            | succ t ih =>
              have hm_pos : 1 ≤ m := by omega
              rw [show m = (m - 1) + 1 by omega]
              exact (hdn (m - 1) (by omega) (by omega)).trans (ih (m - 1) (by omega) (by omega) (by omega))
          exact hwalk k (le_of_lt hgt) hks
  have h1 : 1 ≤ ((s + 1 : ℕ) : ℝ) * p a := by
    calc (1 : ℝ) = ∑ k ∈ Finset.range (s + 1), p k := hp_sum.symm
      _ ≤ ∑ _k ∈ Finset.range (s + 1), p a := Finset.sum_le_sum hp_le
      _ = ((s + 1 : ℕ) : ℝ) * p a := by simp
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (s + 1 : ℕ))]
  linarith

/-- Coverage product lower bound `∏ (1 - x_i) ≥ 1 / 100` when `x_i ∈ [0, 35/36]` and `∑ x_i ≤ 10/9`. -/
lemma prod_one_sub_ge_hundredth {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (hnn : ∀ i ∈ I, 0 ≤ x i) (hhi : ∀ i ∈ I, x i ≤ 35 / 36)
    (hsum : ∑ i ∈ I, x i ≤ 10 / 9) :
    (1 : ℝ) / 100 ≤ ∏ i ∈ I, (1 - x i) := by
  have hbernoulli : ∀ (J : Finset ι), (∀ i ∈ J, 0 ≤ x i) → (∀ i ∈ J, x i ≤ 1) →
      1 - ∑ i ∈ J, x i ≤ ∏ i ∈ J, (1 - x i) := by
    intro J; classical
    induction J using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a J ha ih =>
      intro h0 h1
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := h0 a (Finset.mem_insert_self _ _)
      have ha1 : x a ≤ 1 := h1 a (Finset.mem_insert_self _ _)
      have hsub := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have hsum_nn : 0 ≤ ∑ i ∈ J, x i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      nlinarith
  by_cases hbig : ∃ i₀ ∈ I, (1 : ℝ) / 2 < x i₀
  · classical
    rcases hbig with ⟨i₀, hi₀, hx0⟩
    rw [← Finset.mul_prod_erase I (fun i => 1 - x i) hi₀]
    have hrem_sum : ∑ i ∈ I.erase i₀, x i ≤ 11 / 18 := by
      have := Finset.add_sum_erase I x hi₀; linarith
    have hrem : (7 : ℝ) / 18 ≤ ∏ i ∈ I.erase i₀, (1 - x i) := by
      have hb := hbernoulli (I.erase i₀)
        (fun i hi => hnn i (Finset.mem_of_mem_erase hi))
        (fun i hi => (hhi i (Finset.mem_of_mem_erase hi)).trans (by norm_num))
      linarith
    have h0 : (1 : ℝ) / 36 ≤ 1 - x i₀ := by linarith [hhi i₀ hi₀]
    nlinarith
  · push Not at hbig
    have hhalf : ∀ i ∈ I, Real.exp (-2 * x i) ≤ 1 - x i := fun i hi => by
      have hx0 := hnn i hi; have hx1 := hbig i hi
      -- 1 - x ≥ (1 + 2x)⁻¹? Better: exp(-2x) = 1 / exp(2x), and for 0 ≤ y ≤ 1, exp(y) ≤ 1 + y + y^2 ≤ ...
      -- Even simpler: exp(2x) * (1 - x) ≥ 1! Since exp(2x) ≥ 1 + 2x + 2x^2 (by Real.sum_le_exp_of_nonneg!),
      -- check (1 + 2x + 2x^2) * (1 - x) = 1 + x - 2x^3 ≥ 1 on [0, 1/2]!
      have he := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * x i by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at he
      have hpoly : 1 ≤ (1 + 2 * x i + (2 * x i) ^ 2 / 2) * (1 - x i) := by nlinarith
      have hmul : 1 ≤ Real.exp (2 * x i) * (1 - x i) :=
        hpoly.trans (mul_le_mul_of_nonneg_right he (by linarith))
      rw [show -2 * x i = -(2 * x i) by ring, Real.exp_neg, inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    calc (1 : ℝ) / 100 ≤ Real.exp (-20 / 9) := by
          have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h2 : Real.exp 3 ≤ 27 := by
            calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
              _ = 27 := by norm_num
          have h3 : Real.exp (20 / 9) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
          rw [show (-20 / 9 : ℝ) = -(20 / 9) by ring, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          linarith
      _ ≤ Real.exp (-2 * ∑ i ∈ I, x i) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ i ∈ I, Real.exp (-2 * x i) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ i ∈ I, (1 - x i) := Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) hhalf

/-- Hypergeometric upper bound: `C(u, j) * N^j ≤ u^j * C(N, j)` for `u ≤ N`. -/
lemma choose_mul_pow_le {u N j : ℕ} (huN : u ≤ N) :
    Nat.choose u j * N ^ j ≤ u ^ j * Nat.choose N j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_right_eq u j
    have h2 := Nat.choose_succ_right_eq N j
    have hsub : (u - j) * N ≤ u * (N - j) := by
      by_cases hj : j ≤ u
      · zify [hj, show j ≤ N by omega]; nlinarith
      · simp [Nat.sub_eq_zero_of_le (by omega : u ≤ j)]
    have hmul : (Nat.choose u (j + 1) * N ^ (j + 1)) * (j + 1) ≤
        (u ^ (j + 1) * Nat.choose N (j + 1)) * (j + 1) := by
      calc (Nat.choose u (j + 1) * N ^ (j + 1)) * (j + 1)
          = (Nat.choose u (j + 1) * (j + 1)) * N ^ (j + 1) := by ring
        _ = (Nat.choose u j * (u - j)) * (N ^ j * N) := by rw [h1, pow_succ]
        _ = (Nat.choose u j * N ^ j) * ((u - j) * N) := by ring
        _ ≤ (u ^ j * Nat.choose N j) * (u * (N - j)) := Nat.mul_le_mul ih hsub
        _ = u ^ (j + 1) * (Nat.choose N j * (N - j)) := by rw [pow_succ]; ring
        _ = u ^ (j + 1) * (Nat.choose N (j + 1) * (j + 1)) := by rw [h2]
        _ = (u ^ (j + 1) * Nat.choose N (j + 1)) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

end FiniteProb

end Mod_ProbA

section Mod_ProbB

open SimpleGraph Finset

section PermProb

/-- Fiber cardinality of `{σ : Equiv.Perm (Fin N) | σ i = t}` is independent of `t`,
    so `Pr(σ i ∈ T) = |T| / N`. -/
lemma badFrac_perm_mem {N : ℕ} (i : Fin N) (T : Finset (Fin N)) :
    badFrac (fun σ : Equiv.Perm (Fin N) => σ i ∈ T) = (T.card : ℝ) / (N : ℝ) := by
  classical
  by_cases hN : N = 0
  · subst hN; exact (Fin.elim0 i)
  have hfib_eq : ∀ t₁ t₂ : Fin N,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i = t₁)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i = t₂)).card := by
    intro t₁ t₂
    refine Finset.card_bij (fun σ _ => Equiv.swap t₁ t₂ * σ) ?_ ?_ ?_
    · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2]⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro τ hτ; refine ⟨Equiv.swap t₁ t₂ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hτ).2]⟩, by simp [← mul_assoc]⟩
  let t0 : Fin N := ⟨0, by omega⟩
  set c := (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i = t0)).card
  have hsum : ∀ U : Finset (Fin N),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i ∈ U)).card = U.card * c := by
    intro U
    have hbi : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i ∈ U) =
        U.biUnion (fun t => Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i = t)) := by
      ext σ; simp
    rw [hbi, Finset.card_biUnion]
    · calc ∑ t ∈ U, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i = t)).card
          = ∑ _t ∈ U, c := Finset.sum_congr rfl fun t _ => hfib_eq t t0
        _ = U.card * c := by simp
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro σ h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have htot : Fintype.card (Equiv.Perm (Fin N)) = N * c := by
    have := hsum Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at this
    exact this
  simp only [badFrac, htot, Nat.cast_mul]
  have hnum : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i ∈ T)).card : ℝ) = (T.card : ℝ) * c := by
    have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i ∈ T)).card = T.card * c := by
      convert hsum T using 2
    exact_mod_cast h1
  have hc_pos : (0 : ℝ) < c := by
    have : 0 < N * c := by rw [← htot]; exact Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
    exact_mod_cast Nat.pos_of_mul_pos_left this
  refine (congrArg (· / ((N : ℝ) * c)) ?_).trans (mul_div_mul_right _ _ (ne_of_gt hc_pos))
  exact (congrArg Nat.cast (congrArg Finset.card (by ext σ; simp))).trans hnum

/-- Exact sampling-without-replacement upper bound: `Pr(∀ i ∈ S, σ i ∈ T) ≤ (|T| / N)^|S|`. -/
lemma badFrac_perm_subset_le {N : ℕ} (S T : Finset (Fin N)) :
    badFrac (fun σ : Equiv.Perm (Fin N) => ∀ i ∈ S, σ i ∈ T) ≤ ((T.card : ℝ) / (N : ℝ)) ^ S.card := by
  classical
  induction hSc : S.card generalizing N S T with
  | zero =>
    rw [Finset.card_eq_zero.mp hSc]; simp [badFrac]
  | succ k ih =>
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i₀, hi₀⟩
    have hN : 1 ≤ N := by have := i₀.2; omega
    let S' := S.erase i₀
    have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hi₀, hSc]; omega
    by_cases hT : T.card = 0
    · rw [Finset.card_eq_zero.mp hT]
      have hemp : Finset.univ.filter (fun _ : Equiv.Perm (Fin N) => ∀ i : Fin N, i ∉ S) = ∅ := by
        ext _; simp [show ¬ ∀ i : Fin N, i ∉ S from fun h => h i₀ hi₀]
      simp only [badFrac, Finset.notMem_empty, imp_false, hemp, Finset.card_empty,
        Nat.cast_zero, zero_div, zero_pow (Nat.succ_ne_zero k), le_refl]
    · have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT
      by_cases hN1 : N = 1
      · subst hN1
        have hSc1 : S.card = 1 := by
          have h1 : S.card ≤ 1 := by simpa using Finset.card_le_univ S
          have h2 : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
          omega
        rcases Finset.card_eq_one.mp hSc1 with ⟨a, ha⟩
        have hia : i₀ = a := by rw [ha, Finset.mem_singleton] at hi₀; exact hi₀
        subst hia
        have hk0 : k = 0 := by omega
        rw [ha, hk0, zero_add, pow_one]
        simpa using (badFrac_perm_mem i₀ T).le
      · have hN2 : 2 ≤ N := by omega
        have hpart : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ i ∈ S, σ i ∈ T)).card =
            ∑ t ∈ T, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)).card := by
          have hbi : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ i ∈ S, σ i ∈ T) =
              T.biUnion (fun t => Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
                σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)) := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro h; refine ⟨σ i₀, h i₀ hi₀, rfl, fun i hi => Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp hi).1 (σ.injective heq), h i (Finset.mem_erase.mp hi).2⟩⟩
            · rintro ⟨t, ht, h0, hrest⟩ i hi
              by_cases h : i = i₀
              · subst h; rw [h0]; exact ht
              · exact (Finset.mem_erase.mp (hrest i (Finset.mem_erase.mpr ⟨h, hi⟩))).2
          rw [hbi, Finset.card_biUnion]
          intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro σ h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        -- For each t ∈ T, bijection between {σ : Perm (Fin N) | σ i₀ = t} and Perm (Fin (N - 1))
        let eDom : Fin (N - 1) ≃ {x : Fin N // x ≠ i₀} :=
          (Equiv.cast (congrArg Fin (by rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp))).trans
            (Fintype.equivFin _).symm
        have hstep : ∀ t ∈ T,
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
              σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)).card : ℝ) ≤
            (Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ) * (((T.card - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ k := by
          intro t ht
          let eCod : {y : Fin N // y ≠ t} ≃ Fin (N - 1) :=
            (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin (by
              rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp)))
          let S1 : Finset (Fin (N - 1)) := Finset.univ.filter (fun j => (eDom j).1 ∈ S')
          let T1 : Finset (Fin (N - 1)) := Finset.univ.filter (fun j => (eCod.symm j).1 ∈ T.erase t)
          have hS1_card : S1.card = k := by
            rw [← hS'card]
            refine Finset.card_bij (fun j _ => (eDom j).1) (fun _ hj => (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => eDom.injective (Subtype.ext h))
              (fun i hi => ⟨eDom.symm ⟨i, (Finset.mem_erase.mp hi).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩, by simp⟩)
          have hT1_card : T1.card = T.card - 1 := by
            rw [show T.card - 1 = (T.erase t).card from (Finset.card_erase_of_mem ht).symm]
            refine Finset.card_bij (fun j _ => (eCod.symm j).1) (fun _ hj => (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => eCod.symm.injective (Subtype.ext h))
              (fun y hy => ⟨eCod ⟨y, (Finset.mem_erase.mp hy).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩, by simp⟩)
          let mkPerm : {σ : Equiv.Perm (Fin N) // σ i₀ = t} → Equiv.Perm (Fin (N - 1)) := fun σ => {
            toFun := fun j => eCod ⟨σ.1 (eDom j).1, fun h => (eDom j).2 (σ.1.injective (h.trans σ.2.symm))⟩
            invFun := fun j => eDom.symm ⟨σ.1.symm (eCod.symm j).1, fun h =>
              (eCod.symm j).2 (by have h' := congrArg σ.1 h; rw [Equiv.apply_symm_apply, σ.2] at h'; exact h')⟩
            left_inv := fun j => by simp
            right_inv := fun j => by simp
          }
          have hmk_inj : Function.Injective mkPerm := fun σ₁ σ₂ heq => by
            apply Subtype.ext; apply Equiv.ext; intro x
            by_cases hx : x = i₀
            · subst hx; exact σ₁.2.trans σ₂.2.symm
            · have h := congrArg (fun τ => (eCod.symm (τ (eDom.symm ⟨x, hx⟩))).1) heq
              simpa [mkPerm] using h
          have hcard_le : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
              σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)).card ≤
              (Finset.univ.filter (fun τ : Equiv.Perm (Fin (N - 1)) => ∀ j ∈ S1, τ j ∈ T1)).card := by
            refine Finset.card_le_card_of_injOn
              (fun σ => if h : σ i₀ = t then mkPerm ⟨σ, h⟩ else Equiv.refl _) ?_ ?_
            · intro σ hσ
              rcases (Finset.mem_filter.mp hσ).2 with ⟨h0, hrest⟩
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos h0]
              intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [mkPerm] using hrest (eDom j).1 (Finset.mem_filter.mp hj).2⟩
            · intro σ₁ h1 σ₂ h2 heq
              have h01 := (Finset.mem_filter.mp h1).2.1
              have h02 := (Finset.mem_filter.mp h2).2.1
              simp only [dif_pos h01, dif_pos h02] at heq
              exact congrArg Subtype.val (hmk_inj heq)
          have hih := ih S1 T1 hS1_card
          rw [hT1_card, badFrac] at hih
          have hPpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (N - 1))) := by
            exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
          calc ((Finset.univ.filter _).card : ℝ)
              ≤ ((Finset.univ.filter (fun τ : Equiv.Perm (Fin (N - 1)) => ∀ j ∈ S1, τ j ∈ T1)).card : ℝ) := by
                exact_mod_cast hcard_le
            _ ≤ _ := by
                rw [div_le_iff₀ hPpos] at hih
                have hfc : ((Finset.univ.filter (fun τ : Equiv.Perm (Fin (N - 1)) => ∀ j ∈ S1, τ j ∈ T1)).card : ℝ) =
                    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (N - 1)) => ∀ i ∈ S1, σ i ∈ T1)).card : ℝ) :=
                  congrArg Nat.cast (congrArg Finset.card (by ext τ; simp))
                have hih' : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (N - 1)) => ∀ i ∈ S1, σ i ∈ T1)).card : ℝ) ≤
                    (Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ) * (((T.card - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ k := by
                  rw [mul_comm]; exact (congrArg Nat.cast (congrArg Finset.card (by ext σ; simp))).trans_le hih
                exact hfc.trans_le hih'
        have hrat : ((T.card - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ (T.card : ℝ) / (N : ℝ) := by
          have hTle : T.card ≤ N := by simpa using Finset.card_le_univ T
          have hN1pos : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (show 0 < N - 1 by omega)
          have hNpos : (0 : ℝ) < N := by positivity
          rw [div_le_div_iff₀ hN1pos hNpos]
          have h1 : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          rw [h1, h2]
          have : (T.card : ℝ) ≤ N := by exact_mod_cast hTle
          nlinarith
        have hfact : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
            (N : ℝ) * (Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ) := by
          simp only [Fintype.card_perm, Fintype.card_fin]
          have : N.factorial = N * (N - 1).factorial := by
            cases N with | zero => omega | succ m => simp [Nat.factorial_succ]
          exact_mod_cast this
        have hpart_r : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ i ∈ S, σ i ∈ T)).card : ℝ) =
            ∑ t ∈ T, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)).card : ℝ) := by
          have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ i ∈ S, σ i ∈ T)).card =
              ∑ t ∈ T, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)).card := by
            convert hpart using 1
          exact_mod_cast h1
        rw [badFrac, hfact]
        refine (congrArg (· / ((N : ℝ) * Fintype.card (Equiv.Perm (Fin (N - 1)))))
          ((congrArg Nat.cast (congrArg Finset.card (by ext σ; simp))).trans hpart_r)).trans_le ?_
        have hPpos : (0 : ℝ) < (N : ℝ) * Fintype.card (Equiv.Perm (Fin (N - 1))) := by
          have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (N - 1))) := by
            exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
          positivity
        rw [div_le_iff₀ hPpos]
        calc ∑ t ∈ T, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
                σ i₀ = t ∧ ∀ i ∈ S', σ i ∈ T.erase t)).card : ℝ)
            ≤ ∑ _t ∈ T, (Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ) *
                (((T.card - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ k := Finset.sum_le_sum hstep
          _ ≤ ∑ _t ∈ T, (Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ) *
                ((T.card : ℝ) / (N : ℝ)) ^ k := Finset.sum_le_sum fun _ _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat k) (Nat.cast_nonneg _)
          _ = (T.card : ℝ) * ((Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ) *
                ((T.card : ℝ) / (N : ℝ)) ^ k) := by simp
          _ = ((T.card : ℝ) / (N : ℝ)) ^ (k + 1) *
                ((N : ℝ) * (Fintype.card (Equiv.Perm (Fin (N - 1))) : ℝ)) := by
              have hN0 : (N : ℝ) ≠ 0 := by positivity
              rw [pow_succ]; field_simp

/-- Uniform `a`-subset generated by `σ⁻¹ '' A` has the exact same average as uniform `U : {U // |U| = a}`. -/
lemma perm_preimage_avg_eq {s : ℕ} (A : Finset (Fin s)) (f : Finset (Fin s) → ℝ) :
    (∑ σ : Equiv.Perm (Fin s), f (Finset.univ.filter (fun i => σ i ∈ A))) / (Fintype.card (Equiv.Perm (Fin s)) : ℝ) =
    (∑ U ∈ Finset.univ.powersetCard A.card, f U) / (Nat.choose s A.card : ℝ) := by
  classical
  let a := A.card
  let pre : Equiv.Perm (Fin s) → Finset (Fin s) := fun σ => Finset.univ.filter (fun i => σ i ∈ A)
  have hpre_card : ∀ σ, (pre σ).card = a := fun σ => by
    refine Finset.card_bij (fun i _ => σ i) (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => σ.injective h)
      (fun y hy => ⟨σ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩)
  have hfib_eq : ∀ U₁ U₂ : Finset (Fin s), U₁.card = a → U₂.card = a →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => pre σ = U₁)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => pre σ = U₂)).card := by
    intro U₁ U₂ h1 h2
    have he1 : U₁ ≃ U₂ := Fintype.equivOfCardEq (by simp [h1, h2])
    have he2 : ({x : Fin s // x ∉ U₁}) ≃ ({x : Fin s // x ∉ U₂}) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, h1, h2])
    let τ : Equiv.Perm (Fin s) := {
      toFun := fun x => if h : x ∈ U₁ then (he1 ⟨x, h⟩).1 else (he2 ⟨x, h⟩).1
      invFun := fun y => if h : y ∈ U₂ then (he1.symm ⟨y, h⟩).1 else (he2.symm ⟨y, h⟩).1
      left_inv := fun x => by
        by_cases h : x ∈ U₁
        · simp [h, (he1 ⟨x, h⟩).2]
        · simp [h, (he2 ⟨x, h⟩).2]
      right_inv := fun y => by
        by_cases h : y ∈ U₂
        · simp [h, (he1.symm ⟨y, h⟩).2]
        · simp [h, (he2.symm ⟨y, h⟩).2]
    }
    have hτ_mem : ∀ x, τ x ∈ U₂ ↔ x ∈ U₁ := fun x => by
      by_cases h : x ∈ U₁
      · simp [τ, h, (he1 ⟨x, h⟩).2]
      · simp [τ, h, (he2 ⟨x, h⟩).2]
    have hmem_pre : ∀ (ρ : Equiv.Perm (Fin s)) (z : Fin s), z ∈ pre ρ ↔ ρ z ∈ A := fun ρ z => by
      simp [pre]
    refine Finset.card_bij (fun σ _ => σ * τ.symm) ?_ ?_ ?_
    · intro σ hσ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      have h := (Finset.mem_filter.mp hσ).2
      rw [hmem_pre, Equiv.Perm.mul_apply]
      have h1' : σ (τ.symm y) ∈ A ↔ τ.symm y ∈ U₁ := by
        have := congrArg (τ.symm y ∈ ·) h; simpa [hmem_pre] using this
      rw [h1', ← hτ_mem (τ.symm y), Equiv.apply_symm_apply]
    · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
    · intro ρ hρ; refine ⟨ρ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp⟩
      ext x
      have h := (Finset.mem_filter.mp hρ).2
      rw [hmem_pre, Equiv.Perm.mul_apply]
      have h1' : ρ (τ x) ∈ A ↔ τ x ∈ U₂ := by
        have := congrArg (τ x ∈ ·) h; simpa [hmem_pre] using this
      rw [h1', hτ_mem x]
  have hA_mem : A ∈ Finset.univ.powersetCard a := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  set c := (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => pre σ = A)).card
  have hsum_f : ∑ σ : Equiv.Perm (Fin s), f (pre σ) = (c : ℝ) * ∑ U ∈ Finset.univ.powersetCard a, f U := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.powersetCard a) (g := pre)
      (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpre_card σ⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hconst : ∑ σ ∈ Finset.univ.filter (fun σ => pre σ = U), f (pre σ) =
        ∑ _σ ∈ Finset.univ.filter (fun σ => pre σ = U), f U :=
      Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
        hfib_eq U A (Finset.mem_powersetCard.mp hU).2 rfl]
  have htot : (Fintype.card (Equiv.Perm (Fin s)) : ℝ) = (c : ℝ) * (Nat.choose s a : ℝ) := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.powersetCard a) (g := pre)
      (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpre_card σ⟩) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    rw [← this]
    have h2 : ∑ U ∈ Finset.univ.powersetCard a, ((Finset.univ.filter (fun σ => pre σ = U)).card : ℝ) =
        ∑ _U ∈ Finset.univ.powersetCard a, (c : ℝ) :=
      Finset.sum_congr rfl fun U hU => by exact_mod_cast hfib_eq U A (Finset.mem_powersetCard.mp hU).2 rfl
    rw [h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hc_pos : (0 : ℝ) < c := by
    have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin s)) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
    rw [htot] at this; exact pos_of_mul_pos_left this (Nat.cast_nonneg _)
  change (∑ σ, f (pre σ)) / _ = _
  rw [hsum_f, htot, mul_div_mul_left _ _ (ne_of_gt hc_pos)]

/-- Binomial coupling upper bound for independent `a_i`-subsets across `ι`:
    `E_{uniform} [1_E] ≤ (∏ (s + 1)) * E_{Ber(a_i/s)} [1_E]`. -/
lemma coverage_coupling_le {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} (hs : 0 < s)
    (a : ι → ℕ) (ha : ∀ i, a i ≤ s) (E : (ι → Finset (Fin s)) → Prop) [DecidablePred E] :
    (∑ U ∈ Fintype.piFinset (fun i : ι => Finset.univ.powersetCard (a i)),
        (if E U then (1 : ℝ) else 0)) / (∏ i : ι, (Nat.choose s (a i) : ℝ)) ≤
    (((s + 1 : ℕ) : ℝ) ^ Fintype.card ι) *
      ∑ U : ι → Finset (Fin s),
        (∏ i : ι, ((a i : ℝ) / s) ^ (U i).card * (1 - (a i : ℝ) / s) ^ (s - (U i).card)) *
        (if E U then (1 : ℝ) else 0) := by
  let w : ∀ i : ι, Finset (Fin s) → ℝ := fun i U =>
    ((a i : ℝ) / s) ^ U.card * (1 - (a i : ℝ) / s) ^ (s - U.card)
  have hw_nn : ∀ i U, 0 ≤ w i U := fun i U => by
    simp only [w]
    have h1 : (a i : ℝ) ≤ s := by exact_mod_cast ha i
    have h2 : 0 ≤ 1 - (a i : ℝ) / s := by rw [sub_nonneg, div_le_one (by positivity)]; exact h1
    exact mul_nonneg (by positivity) (pow_nonneg h2 _)
  have hmode : ∀ i : ι, 1 / ((s + 1 : ℕ) : ℝ) ≤
      (Nat.choose s (a i) : ℝ) * (((a i : ℝ) / s) ^ (a i) * (1 - (a i : ℝ) / s) ^ (s - a i)) :=
    fun i => by simpa [mul_assoc] using binomial_mode_ge hs (ha i)
  let Pset : Finset (ι → Finset (Fin s)) := Fintype.piFinset (fun i : ι => Finset.univ.powersetCard (a i))
  have hconst : ∀ U ∈ Pset, ∏ i : ι, w i (U i) =
      ∏ i : ι, (((a i : ℝ) / s) ^ (a i) * (1 - (a i : ℝ) / s) ^ (s - a i)) := fun U hU =>
    Finset.prod_congr rfl fun i _ => by
      have hi : (U i).card = a i := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).2
      simp only [w, hi]
  have hprod_ge : (1 / ((s + 1 : ℕ) : ℝ)) ^ Fintype.card ι ≤
      (∏ i : ι, (Nat.choose s (a i) : ℝ)) *
      (∏ i : ι, (((a i : ℝ) / s) ^ (a i) * (1 - (a i : ℝ) / s) ^ (s - a i))) := by
    rw [← Finset.prod_mul_distrib]
    calc (1 / ((s + 1 : ℕ) : ℝ)) ^ Fintype.card ι
        = ∏ _i : ι, (1 / ((s + 1 : ℕ) : ℝ)) := by simp
      _ ≤ ∏ i : ι, (Nat.choose s (a i) : ℝ) * (((a i : ℝ) / s) ^ (a i) * (1 - (a i : ℝ) / s) ^ (s - a i)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hmode i
  have hsub_sum : ∑ U ∈ Pset, (∏ i : ι, w i (U i)) * (if E U then (1 : ℝ) else 0) ≤
      ∑ U : ι → Finset (Fin s), (∏ i : ι, w i (U i)) * (if E U then (1 : ℝ) else 0) :=
    Finset.sum_le_univ_sum_of_nonneg fun U =>
      mul_nonneg (Finset.prod_nonneg fun i _ => hw_nn i (U i)) (by split_ifs <;> norm_num)
  have hLHS : ∑ U ∈ Pset, (∏ i : ι, w i (U i)) * (if E U then (1 : ℝ) else 0) =
      (∏ i : ι, (((a i : ℝ) / s) ^ (a i) * (1 - (a i : ℝ) / s) ^ (s - a i))) *
      ∑ U ∈ Pset, (if E U then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U hU => by rw [hconst U hU]
  have hCpos : (0 : ℝ) < ∏ i : ι, (Nat.choose s (a i) : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.choose_pos (ha i)
  have hSpos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) ^ Fintype.card ι := by positivity
  rw [div_le_iff₀ hCpos]
  calc ∑ U ∈ Pset, (if E U then (1 : ℝ) else 0)
      = ((s + 1 : ℕ) : ℝ) ^ Fintype.card ι *
          ((1 / ((s + 1 : ℕ) : ℝ)) ^ Fintype.card ι * ∑ U ∈ Pset, (if E U then (1 : ℝ) else 0)) := by
          rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by positivity : ((s + 1 : ℕ) : ℝ) ≠ 0), one_pow, one_mul]
    _ ≤ ((s + 1 : ℕ) : ℝ) ^ Fintype.card ι *
          (((∏ i : ι, (Nat.choose s (a i) : ℝ)) *
            (∏ i : ι, (((a i : ℝ) / s) ^ (a i) * (1 - (a i : ℝ) / s) ^ (s - a i)))) *
          ∑ U ∈ Pset, (if E U then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprod_ge (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)) hSpos.le
    _ = ((s + 1 : ℕ) : ℝ) ^ Fintype.card ι *
          (∑ U ∈ Pset, (∏ i : ι, w i (U i)) * (if E U then (1 : ℝ) else 0)) *
          (∏ i : ι, (Nat.choose s (a i) : ℝ)) := by rw [hLHS]; ring
    _ ≤ ((s + 1 : ℕ) : ℝ) ^ Fintype.card ι *
          (∑ U : ι → Finset (Fin s), (∏ i : ι, w i (U i)) * (if E U then (1 : ℝ) else 0)) *
          (∏ i : ι, (Nat.choose s (a i) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_sum hSpos.le) hCpos.le

/-- Bernoulli generating function identity for `exp(-Y)` where `Y` counts positions `(c, u)`
    uncovered by any phase `π`. -/
lemma bernoulli_uncovered_mgf {M P s k : ℕ} (hs : 0 < s) (hk : k ≤ s)
    (a : Fin P → ℕ) (ha : ∀ π, a π ≤ s) :
    let w : Fin P → Finset (Fin s) → ℝ := fun π U =>
      ((a π : ℝ) / s) ^ U.card * (1 - (a π : ℝ) / s) ^ (s - U.card)
    let θ : ℝ := ∏ π : Fin P, (1 - (a π : ℝ) / s)
    ∑ U : (Fin P × Fin M) → Finset (Fin s),
      (∏ q : Fin P × Fin M, w q.1 (U q)) *
      Real.exp (- ((Finset.univ.filter (fun cu : Fin M × Fin k =>
        ∀ π : Fin P, (⟨cu.2.1, by omega⟩ : Fin s) ∉ U (π, cu.1))).card : ℝ)) =
    (1 - (1 - Real.exp (-1)) * θ) ^ (M * k) := by
  classical
  intro w θ
  -- Step 1: 1D identity for a single copy c ∈ Fin M
  have h1D : ∑ U : Fin P → Finset (Fin s),
      (∏ π : Fin P, w π (U π)) *
      Real.exp (- ((Finset.univ.filter (fun u : Fin k =>
        ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ U π)).card : ℝ)) =
      (1 - (1 - Real.exp (-1)) * θ) ^ k := by
    -- Express Finset (Fin s) as Fin s → Bool so coordinates factor!
    let eBool : Finset (Fin s) ≃ (Fin s → Bool) := {
      toFun := fun U i => decide (i ∈ U)
      invFun := fun f => Finset.univ.filter (fun i => f i = true)
      left_inv := fun U => by ext i; simp
      right_inv := fun f => by ext i; simp
    }
    have hw_prod : ∀ (π : Fin P) (U : Finset (Fin s)),
        w π U = ∏ j : Fin s, (if j ∈ U then (a π : ℝ) / s else 1 - (a π : ℝ) / s) := by
      intro π U
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter (· ∈ U)).card = U.card := by
        congr 1; ext j; simp
      have hc2 : (Finset.univ.filter (· ∉ U)).card = s - U.card := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ U))
        simp [hc1] at this; omega
      simp [w, hc1, hc2]
    let eAll : (Fin P → Finset (Fin s)) ≃ (Fin s → Fin P → Bool) := {
      toFun := fun U j π => decide (j ∈ U π)
      invFun := fun g π => Finset.univ.filter (fun j => g j π = true)
      left_inv := fun U => by funext π; ext j; simp
      right_inv := fun g => by funext j π; simp
    }
    rw [← Equiv.sum_comp eAll.symm]
    have hterm : ∀ g : Fin s → Fin P → Bool,
        (∏ π : Fin P, w π (eAll.symm g π)) *
        Real.exp (- ((Finset.univ.filter (fun u : Fin k =>
          ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ eAll.symm g π)).card : ℝ)) =
        ∏ j : Fin s, ((∏ π : Fin P, if g j π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) *
          (if j.1 < k ∧ ∀ π : Fin P, g j π = false then Real.exp (-1) else 1)) := by
      intro g
      have h1 : ∏ π : Fin P, w π (eAll.symm g π) =
          ∏ j : Fin s, ∏ π : Fin P, (if g j π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) := by
        calc ∏ π : Fin P, w π (eAll.symm g π)
            = ∏ π : Fin P, ∏ j : Fin s, (if j ∈ eAll.symm g π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) :=
              Finset.prod_congr rfl fun π _ => hw_prod π _
          _ = ∏ j : Fin s, ∏ π : Fin P, (if g j π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) := by
              rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun j _ =>
                Finset.prod_congr rfl fun π _ => by simp [eAll]
      have h2 : Real.exp (- ((Finset.univ.filter (fun u : Fin k =>
            ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ eAll.symm g π)).card : ℝ)) =
          ∏ j : Fin s, (if j.1 < k ∧ ∀ π : Fin P, g j π = false then Real.exp (-1) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
        congr 1; ring_nf
        have hc : (Finset.univ.filter (fun u : Fin k =>
              ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ eAll.symm g π)).card =
            (Finset.univ.filter (fun j : Fin s => j.1 < k ∧ ∀ π : Fin P, g j π = false)).card := by
          refine Finset.card_bij (fun u _ => ⟨u.1, by omega⟩) ?_
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)) ?_
          · intro u hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, fun π => ?_⟩
            have := (Finset.mem_filter.mp hu).2 π; simpa [eAll] using this
          · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨hjk, hall⟩
            exact ⟨⟨j.1, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun π => by
              simp [eAll, hall π]⟩, Fin.ext rfl⟩
        rw [hc]
      rw [h1, h2, Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j : Fin s) (h : Fin P → Bool) => (∏ π : Fin P, if h π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) * (if j.1 < k ∧ ∀ π : Fin P, h π = false then Real.exp (-1) else 1))]
    have hcoord : ∀ j : Fin s,
        ∑ h : Fin P → Bool, (∏ π : Fin P, if h π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) *
          (if j.1 < k ∧ ∀ π : Fin P, h π = false then Real.exp (-1) else 1) =
        if j.1 < k then 1 - (1 - Real.exp (-1)) * θ else 1 := by
      intro j
      have htot : ∑ h : Fin P → Bool, (∏ π : Fin P, if h π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) = 1 := by
        rw [← Fintype.prod_sum (fun (π : Fin P) (b : Bool) => if b = true then (a π : ℝ) / s else 1 - (a π : ℝ) / s)]
        refine Finset.prod_eq_one fun π _ => ?_
        simp
      by_cases hj : j.1 < k
      · simp only [hj, true_and, if_pos hj]
        have hsplit : ∀ h : Fin P → Bool,
            (∏ π : Fin P, if h π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) *
              (if ∀ π, h π = false then Real.exp (-1) else 1) =
            (∏ π : Fin P, if h π then (a π : ℝ) / s else 1 - (a π : ℝ) / s) -
              (if h = fun _ => false then (1 - Real.exp (-1)) * θ else 0) := by
          intro h
          by_cases hh : h = fun _ => false
          · subst hh; simp [θ]; ring
          · have hnf : ¬ ∀ π, h π = false := fun hall => hh (funext hall)
            simp [hnf, hh]
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib, htot]; simp
      · simp [hj, htot]
    simp_rw [hcoord]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hkc : (Finset.univ.filter (fun j : Fin s => j.1 < k)).card = k := by
      have h : (Finset.univ.filter (fun j : Fin s => j.1 < k)).card = (Finset.univ : Finset (Fin k)).card :=
        Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
          (fun u _ => ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, Fin.ext rfl⟩)
      rw [h, Finset.card_univ, Fintype.card_fin]
    rw [hkc]
  -- Step 2: factor across M copies!
  let eCopy : ((Fin P × Fin M) → Finset (Fin s)) ≃ (Fin M → Fin P → Finset (Fin s)) := {
    toFun := fun U c π => U (π, c)
    invFun := fun V q => V q.2 q.1
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [← Equiv.sum_comp eCopy.symm]
  have hfac : ∀ V : Fin M → Fin P → Finset (Fin s),
      (∏ q : Fin P × Fin M, w q.1 (eCopy.symm V q)) *
      Real.exp (- ((Finset.univ.filter (fun cu : Fin M × Fin k =>
        ∀ π : Fin P, (⟨cu.2.1, by omega⟩ : Fin s) ∉ eCopy.symm V (π, cu.1))).card : ℝ)) =
      ∏ c : Fin M, ((∏ π : Fin P, w π (V c π)) *
        Real.exp (- ((Finset.univ.filter (fun u : Fin k =>
          ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ V c π)).card : ℝ))) := by
    intro V
    rw [Fintype.prod_prod_type_right]
    conv_rhs => rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    · congr 1
      have hcard : (Finset.univ.filter (fun cu : Fin M × Fin k =>
            ∀ π : Fin P, (⟨cu.2.1, by omega⟩ : Fin s) ∉ V cu.1 π)).card =
          ∑ c : Fin M, (Finset.univ.filter (fun u : Fin k =>
            ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ V c π)).card := by
        have hbi : Finset.univ.filter (fun cu : Fin M × Fin k =>
              ∀ π : Fin P, (⟨cu.2.1, by omega⟩ : Fin s) ∉ V cu.1 π) =
            (Finset.univ : Finset (Fin M)).biUnion (fun c =>
              (Finset.univ.filter (fun u : Fin k => ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ V c π)).map
                ⟨fun u => (c, u), fun _ _ h => (Prod.mk.inj h).2⟩) := by
          ext ⟨c, u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
          exact ⟨fun h => ⟨c, u, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ => Finset.card_map _
        · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
          exact hab (Prod.mk.inj h).1.symm
      simpa [eCopy, Finset.sum_neg_distrib] using congrArg (fun n : ℕ => -(n : ℝ)) hcard
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (c : Fin M) (V : Fin P → Finset (Fin s)) => (∏ π : Fin P, w π (V π)) * Real.exp (- ((Finset.univ.filter (fun u : Fin k => ∀ π : Fin P, (⟨u.1, by omega⟩ : Fin s) ∉ V π)).card : ℝ)))]
  calc ∏ _c : Fin M, _ = ∏ _c : Fin M, (1 - (1 - Real.exp (-1)) * θ) ^ k :=
        Finset.prod_congr rfl fun _ _ => h1D
    _ = (1 - (1 - Real.exp (-1)) * θ) ^ (M * k) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k M]

end PermProb

section Lemma51Random

/-- Concrete existence of `PhaseData d0 m0 d0_ge4` via the 5 probabilistic bounds `(9)–(13)`. -/
lemma appendixA_bounds :
    (P0 * specS d0 * (2 * (1 + specQ d0)) : ℝ) / (2 : ℝ) ^ specQ d0 < 1 / 16 ∧
    (n0 * specS d0 * P0 : ℝ) * ((m0 * P0 : ℝ) / (2 * specP d0)) ^ 32 < 1 / 16 ∧
    (n0 : ℝ) ^ 200 * ((200 * P0 : ℝ) / (2 * specP d0)) ^ 640 < 1 / 16 ∧
    ((1 + specS d0 * P0 : ℝ) ^ (10 * specP d0) *
      (specS d0 + 1 : ℝ) ^ (M0 * P0) *
      Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200)) < 1 / 16 ∧
    (P0 : ℝ) * (2 * ((specS d0 : ℝ) * (1 + specS d0 * P0) * (2 : ℝ) ^ specQ d0 /
      (12 : ℝ) ^ (specQ d0 - 203))) < 1 / 16 := by
  have ⟨hpl, hpu, hs, _, hm, hP, hn, _, _, _, _⟩ := param_bounds
  have hp_pos_nat : 0 < specP d0 := lt_of_le_of_lt (Nat.zero_le _) hpl
  have hp_pos : (0 : ℝ) < specP d0 := Nat.cast_pos.mpr hp_pos_nat
  have hQ_eq : specQ d0 = 480 := by decide
  have hb1 : (P0 * specS d0 * (2 * (1 + specQ d0)) : ℝ) / (2 : ℝ) ^ specQ d0 < 1 / 16 := by
    have hN : 16 * (P0 * specS d0 * (2 * (1 + specQ d0))) < 2 ^ specQ d0 := by
      have hq_hi : 2 * (1 + specQ d0) < 2 ^ 10 := by decide
      calc 16 * (P0 * specS d0 * (2 * (1 + specQ d0)))
          < 2 ^ 4 * (2 ^ 72 * 2 ^ 155 * 2 ^ 10) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hP hs) hq_hi
        _ = 2 ^ 241 := by rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ specQ d0 := Nat.pow_le_pow_right (by decide) (by rw [hQ_eq]; decide)
    rw [div_lt_iff₀ (by positivity)]
    have hR : 16 * ((P0 * specS d0 * (2 * (1 + specQ d0)) : ℝ)) < (2 : ℝ) ^ specQ d0 := by exact_mod_cast hN
    linarith
  have hb2 : (n0 * specS d0 * P0 : ℝ) * ((m0 * P0 : ℝ) / (2 * specP d0)) ^ 32 < 1 / 16 := by
    have hr : (m0 * P0 : ℝ) / (2 * specP d0) < (1 : ℝ) / 2 ^ 17 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hN : m0 * P0 * 2 ^ 17 < 2 * specP d0 := by
        calc m0 * P0 * 2 ^ 17
            < 2 ^ 62 * 2 ^ 72 * 2 ^ 17 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hm hP) (by positivity)
          _ = 2 * 2 ^ 150 := by rw [← pow_add, ← pow_add]; norm_num
          _ < 2 * specP d0 := Nat.mul_lt_mul_of_pos_left hpl (by decide)
      exact_mod_cast hN
    have h1 : ((m0 * P0 : ℝ) / (2 * specP d0)) ^ 32 ≤ ((1 : ℝ) / 2 ^ 17) ^ 32 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)) hr.le 32
    have h2 : (n0 * specS d0 * P0 : ℝ) < (2 : ℝ) ^ 442 := by
      have hN : n0 * specS d0 * P0 < 2 ^ 442 := by
        calc n0 * specS d0 * P0
            < 2 ^ 215 * 2 ^ 155 * 2 ^ 72 := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hn hs) hP
          _ = 2 ^ 442 := by rw [← pow_add, ← pow_add]
      exact_mod_cast hN
    calc (n0 * specS d0 * P0 : ℝ) * ((m0 * P0 : ℝ) / (2 * specP d0)) ^ 32
        ≤ (2 : ℝ) ^ 442 * ((1 : ℝ) / 2 ^ 17) ^ 32 :=
          mul_le_mul h2.le h1 (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)) _) (pow_nonneg (by norm_num) _)
      _ = (1 : ℝ) / (2 : ℝ) ^ 102 := by rw [one_div_pow, ← pow_mul, mul_one_div, show (2 : ℝ) ^ (17 * 32) = (2 : ℝ) ^ 442 * (2 : ℝ) ^ 102 by rw [← pow_add]]; field_simp
      _ < 1 / 16 := by norm_num
  have hb3 : (n0 : ℝ) ^ 200 * ((200 * P0 : ℝ) / (2 * specP d0)) ^ 640 < 1 / 16 := by
    have hr : (200 * P0 : ℝ) / (2 * specP d0) < (1 : ℝ) / 2 ^ 71 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hN : 200 * P0 * 2 ^ 71 < 2 * specP d0 := by
        calc 200 * P0 * 2 ^ 71
            < 2 ^ 8 * 2 ^ 72 * 2 ^ 71 := by
              apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
              exact Nat.mul_lt_mul_of_lt_of_lt (by decide : 200 < 2 ^ 8) hP
          _ = 2 * 2 ^ 150 := by rw [← pow_add, ← pow_add]; rw [show 2 ^ 151 = 2 * 2 ^ 150 by rw [pow_succ']]
          _ < 2 * specP d0 := Nat.mul_lt_mul_of_pos_left hpl (by decide)
      exact_mod_cast hN
    have h1 : ((200 * P0 : ℝ) / (2 * specP d0)) ^ 640 ≤ ((1 : ℝ) / 2 ^ 71) ^ 640 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith)) hr.le 640
    have h2 : (n0 : ℝ) ^ 200 ≤ ((2 : ℝ) ^ 215) ^ 200 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.le) 200
    calc (n0 : ℝ) ^ 200 * ((200 * P0 : ℝ) / (2 * specP d0)) ^ 640
        ≤ ((2 : ℝ) ^ 215) ^ 200 * ((1 : ℝ) / 2 ^ 71) ^ 640 :=
          mul_le_mul h2 h1 (pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith)) _) (pow_nonneg (pow_nonneg (by norm_num) _) _)
      _ = (1 : ℝ) / (2 : ℝ) ^ 2440 := by
          rw [one_div_pow, ← pow_mul, ← pow_mul, mul_one_div,
            show (2 : ℝ) ^ (71 * 640) = (2 : ℝ) ^ (215 * 200) * (2 : ℝ) ^ 2440 by rw [← pow_add]]
          field_simp
      _ < 1 / 16 := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
          exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have hb4 : ((1 + specS d0 * P0 : ℝ) ^ (10 * specP d0) *
      (specS d0 + 1 : ℝ) ^ (M0 * P0) *
      Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200)) < 1 / 16 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hA : (1 + specS d0 * P0 : ℝ) ≤ Real.exp 228 := by
      have h1 : 1 + specS d0 * P0 ≤ 2 ^ 228 := by
        have hmul : specS d0 * P0 < 2 ^ 227 := by
          calc specS d0 * P0 < 2 ^ 155 * 2 ^ 72 := Nat.mul_lt_mul_of_lt_of_lt hs hP
            _ = 2 ^ 227 := by rw [← pow_add]
        calc 1 + specS d0 * P0 ≤ 2 ^ 227 + 2 ^ 227 := Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) hmul.le
          _ = 2 ^ 228 := by rw [← two_mul, ← pow_succ']
      calc (1 + specS d0 * P0 : ℝ) ≤ (2 : ℝ) ^ 228 := by exact_mod_cast h1
        _ ≤ (Real.exp 1) ^ 228 := pow_le_pow_left₀ (by norm_num) h2e 228
        _ = Real.exp 228 := by rw [← Real.exp_nat_mul]; norm_num
    have hB : (specS d0 + 1 : ℝ) ^ (M0 * P0) ≤ Real.exp (specP d0) := by
      have h1 : specS d0 + 1 ≤ 2 ^ 156 := by
        calc specS d0 + 1 ≤ 2 ^ 155 + 2 ^ 155 := Nat.add_le_add hs.le (Nat.one_le_pow _ _ (by decide))
          _ = 2 ^ 156 := by rw [← two_mul, ← pow_succ']
      have h2 : (M0 * P0) * 156 ≤ specP d0 := by
        have hM : M0 * P0 * 156 < 2 ^ 150 := by
          calc M0 * P0 * 156
              < 2 ^ 19 * 2 ^ 72 * 2 ^ 8 := by
                apply Nat.mul_lt_mul_of_lt_of_lt _ (by decide : 156 < 2 ^ 8)
                exact Nat.mul_lt_mul_of_lt_of_lt (by decide : M0 < 2 ^ 19) hP
            _ = 2 ^ 99 := by rw [← pow_add, ← pow_add]
            _ ≤ 2 ^ 150 := Nat.pow_le_pow_right (by decide) (by decide)
        exact le_of_lt (hM.trans hpl)
      calc (specS d0 + 1 : ℝ) ^ (M0 * P0)
          ≤ ((2 : ℝ) ^ 156) ^ (M0 * P0) := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by exact_mod_cast h1) _
        _ = (2 : ℝ) ^ (M0 * P0 * 156) := by rw [← pow_mul]; ring_nf
        _ ≤ (2 : ℝ) ^ (specP d0) := pow_le_pow_right₀ (by norm_num) h2
        _ ≤ (Real.exp 1) ^ (specP d0) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (specP d0) := by rw [← Real.exp_nat_mul]; simp
    have hA_pow : (1 + specS d0 * P0 : ℝ) ^ (10 * specP d0) ≤ Real.exp (2280 * specP d0) := by
      calc (1 + specS d0 * P0 : ℝ) ^ (10 * specP d0)
          ≤ (Real.exp 228) ^ (10 * specP d0) := pow_le_pow_left₀ (add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hA _
        _ = Real.exp (2280 * specP d0) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc _ ≤ Real.exp (2280 * specP d0) * Real.exp (specP d0) *
            Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hA_pow hB (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2280 * specP d0 + specP d0 + (2000 * specP d0 - 3 * specP d0 * M0 / 200)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by
          simp only [M0, d0]
          have : (1 : ℝ) ≤ specP d0 := by exact_mod_cast hp_pos_nat
          norm_num; linarith)
      _ < 1 / 16 := by
          rw [Real.exp_neg, show (1 : ℝ) / 16 = (16 : ℝ)⁻¹ by norm_num,
            inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
          have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (16 : ℝ) < 2.7 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hb5 : (P0 : ℝ) * (2 * ((specS d0 : ℝ) * (1 + specS d0 * P0) * (2 : ℝ) ^ specQ d0 /
      (12 : ℝ) ^ (specQ d0 - 203))) < 1 / 16 := by
    have hN : 32 * P0 * (specS d0 * (1 + specS d0 * P0) * 2 ^ specQ d0) < 12 ^ (specQ d0 - 203) := by
      have h12 : 2 ^ 966 < 12 ^ 277 := by
        calc 2 ^ 966 = (2 ^ 7) ^ 138 := by rw [← pow_mul]
          _ < (12 ^ 2) ^ 138 := Nat.pow_lt_pow_left (by decide) (by decide)
          _ = 12 ^ 276 := by rw [← pow_mul]
          _ ≤ 12 ^ 277 := Nat.pow_le_pow_right (by decide) (by decide)
      have h1SP : 1 + specS d0 * P0 ≤ 2 ^ 228 := by
        have hmul : specS d0 * P0 < 2 ^ 227 := by
          calc specS d0 * P0 < 2 ^ 155 * 2 ^ 72 := Nat.mul_lt_mul_of_lt_of_lt hs hP
            _ = 2 ^ 227 := by rw [← pow_add]
        calc 1 + specS d0 * P0 ≤ 2 ^ 227 + 2 ^ 227 := Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) hmul.le
          _ = 2 ^ 228 := by rw [← two_mul, ← pow_succ']
      have hnum : 32 * P0 * (specS d0 * (1 + specS d0 * P0) * 2 ^ specQ d0) < 2 ^ 966 := by
        calc 32 * P0 * (specS d0 * (1 + specS d0 * P0) * 2 ^ specQ d0)
            < 2 ^ 5 * 2 ^ 72 * (2 ^ 155 * 2 ^ 228 * 2 ^ 480) := by
              rw [hQ_eq]
              have hleft : 32 * P0 < 2 ^ 5 * 2 ^ 72 := Nat.mul_lt_mul_of_pos_left hP (by positivity)
              have hright : specS d0 * (1 + specS d0 * P0) * 2 ^ 480 < 2 ^ 155 * 2 ^ 228 * 2 ^ 480 := by
                apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
                exact Nat.mul_lt_mul_of_lt_of_le hs h1SP (by positivity)
              exact Nat.mul_lt_mul_of_lt_of_lt hleft hright
          _ = 2 ^ 940 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          _ ≤ 2 ^ 966 := Nat.pow_le_pow_right (by decide) (by decide)
      exact hnum.trans h12
    rw [show (P0 : ℝ) * (2 * ((specS d0 : ℝ) * (1 + specS d0 * P0) * (2 : ℝ) ^ specQ d0 /
        (12 : ℝ) ^ (specQ d0 - 203))) =
        (2 * P0 * (specS d0 * (1 + specS d0 * P0) * 2 ^ specQ d0) : ℝ) / (12 : ℝ) ^ (specQ d0 - 203) by ring]
    rw [div_lt_iff₀ (by positivity)]
    have hR : 32 * (P0 : ℝ) * (specS d0 * (1 + specS d0 * P0) * 2 ^ specQ d0) < (12 : ℝ) ^ (specQ d0 - 203) := by
      exact_mod_cast hN
    linarith
  exact ⟨hb1, hb2, hb3, hb4, hb5⟩

end Lemma51Random

end Mod_ProbB

section Mod_MainA

open SimpleGraph Finset
open scoped Classical

section MainConstruction


/-! ### Fixed affine-plane palette data (Section 6.2) -/

/-- Block identifier: `M0` disjoint copies of the affine incidence graph `AffV`. -/
abbrev BlockId := Fin M0 × AffV

/-- Total number of blocks equals `m0 = 2 * D0^2 * M0`. -/
lemma card_BlockId : Fintype.card BlockId = m0 := by
  have hK : Fintype.card AffK = D0 := by rw [← Nat.card_eq_fintype_card]; exact card_AffK
  simp only [BlockId, AffV, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hK, m0]
  ring

/-- Canonical equivalence `Fin m0 ≃ BlockId`. -/
noncomputable def blockEquiv : Fin m0 ≃ BlockId :=
  (Equiv.cast (congrArg Fin card_BlockId.symm)).trans (Fintype.equivFin BlockId).symm

/-- Phase identifier indexed by `BlockId`. -/
abbrev PhaseId := BlockId × SpecIdx d0

/-- Total number of phases equals `P0 = m0 * specF d0`. -/
lemma card_PhaseId : Fintype.card PhaseId = P0 := by
  change Fintype.card (BlockId × SpecIdx d0) = m0 * specF d0
  rw [Fintype.card_prod, card_BlockId, card_specIdx]

/-- Canonical equivalence `Fin P0 ≃ PhaseId`. -/
noncomputable def phaseEquiv : Fin P0 ≃ PhaseId :=
  (Equiv.cast (congrArg Fin card_PhaseId.symm)).trans (Fintype.equivFin PhaseId).symm

/-- Vertex type `FV` indexed by `BlockId × BlockV d0`. -/
abbrev FV0 := BlockId × BlockV d0

lemma card_FV0 : Fintype.card FV0 = n0 := by
  change Fintype.card (BlockId × BlockV d0) = m0 * (3 * specP d0)
  rw [Fintype.card_prod, card_BlockId, card_blockV d0 (by decide : 1 ≤ d0)]

/-- Packaged witness to `exists_aff_oriented_palettes` (avoids nested `Classical.choose_spec` blowup). -/
structure AffData where
  dir : AffV → AffV → Prop
  assign : AffV → SpecIdx d0 → Finset AffV
  pal : AffV → SpecIdx d0 → AffV → Finset (Fin 9)
  witGrp : AffV → SpecIdx d0 → AffV → Option (Fin 3)
  spec :
    (∀ u v, dir u v → affAdj u v) ∧
    (∀ u v, dir u v → ¬ dir v u) ∧
    (∀ u v, affAdj u v → dir u v ∨ dir v u) ∧
    (∀ v σ, (assign v σ).card = 3 * specQ d0) ∧
    (∀ v σ u, u ∈ assign v σ → dir v u) ∧
    (∀ v σ₁ σ₂, σ₁ ≠ σ₂ → Disjoint (assign v σ₁) (assign v σ₂)) ∧
    (∀ v σ, pal v σ v = {0, 1}) ∧
    (∀ v σ u, u ≠ v → (pal v σ u).card = 3) ∧
    (∀ v σ u w, affAdj u w →
      ¬ ((u = v ∧ w ∈ assign v σ) ∨ (w = v ∧ u ∈ assign v σ)) →
      Disjoint (pal v σ u) (pal v σ w)) ∧
    (∀ v σ u, u ∈ assign v σ → ∃ b : Fin 3, witGrp v σ u = some b) ∧
    (∀ v σ u, u ∉ assign v σ → witGrp v σ u = none) ∧
    (∀ v σ u (g : Fin 9), witGrp v σ u = some ⟨g.1 / 3, by omega⟩ → g ∈ pal v σ u) ∧
    (∀ v σ (b : Fin 3),
      (Finset.univ.filter (fun u => witGrp v σ u = some b)).card = specQ d0)

private lemma affData_nonempty : Nonempty AffData := by
  rcases exists_aff_oriented_palettes with ⟨d, a, p, w, h⟩
  exact ⟨⟨d, a, p, w, h⟩⟩

noncomputable def affData : AffData := Classical.choice affData_nonempty
noncomputable def affDir : AffV → AffV → Prop := affData.dir
noncomputable def affAssign : AffV → SpecIdx d0 → Finset AffV := affData.assign
noncomputable def affPal : AffV → SpecIdx d0 → AffV → Finset (Fin 9) := affData.pal
noncomputable def affWitGrp : AffV → SpecIdx d0 → AffV → Option (Fin 3) := affData.witGrp
lemma affSpec :
    (∀ u v, affDir u v → affAdj u v) ∧
    (∀ u v, affDir u v → ¬ affDir v u) ∧
    (∀ u v, affAdj u v → affDir u v ∨ affDir v u) ∧
    (∀ v σ, (affAssign v σ).card = 3 * specQ d0) ∧
    (∀ v σ u, u ∈ affAssign v σ → affDir v u) ∧
    (∀ v σ₁ σ₂, σ₁ ≠ σ₂ → Disjoint (affAssign v σ₁) (affAssign v σ₂)) ∧
    (∀ v σ, affPal v σ v = {0, 1}) ∧
    (∀ v σ u, u ≠ v → (affPal v σ u).card = 3) ∧
    (∀ v σ u w, affAdj u w →
      ¬ ((u = v ∧ w ∈ affAssign v σ) ∨ (w = v ∧ u ∈ affAssign v σ)) →
      Disjoint (affPal v σ u) (affPal v σ w)) ∧
    (∀ v σ u, u ∈ affAssign v σ → ∃ b : Fin 3, affWitGrp v σ u = some b) ∧
    (∀ v σ u, u ∉ affAssign v σ → affWitGrp v σ u = none) ∧
    (∀ v σ u (g : Fin 9), affWitGrp v σ u = some ⟨g.1 / 3, by omega⟩ → g ∈ affPal v σ u) ∧
    (∀ v σ (b : Fin 3),
      (Finset.univ.filter (fun u => affWitGrp v σ u = some b)).card = specQ d0) :=
  affData.spec

/-- Group palette (subset of `Fin 9`) for phase `π` on block `b`. -/
noncomputable def grpPal (π : PhaseId) (b : BlockId) : Finset (Fin 9) :=
  if b.1 = π.1.1 then affPal π.1.2 π.2 b.2
  else if affSide b.2 = true then {0, 1, 2} else {3, 4, 5}

lemma grpPal_root (π : PhaseId) : grpPal π π.1 = {0, 1} := by
  simp only [grpPal, ite_true]; exact affSpec.2.2.2.2.2.2.1 π.1.2 π.2

lemma grpPal_nonroot_card (π : PhaseId) (b : BlockId) (hne : b ≠ π.1) :
    (grpPal π b).card = 3 := by
  simp only [grpPal]
  split_ifs with hr hs
  · exact affSpec.2.2.2.2.2.2.2.1 π.1.2 π.2 b.2 (fun h => hne (Prod.ext hr h))
  · decide
  · decide

lemma grpPal_disj_nonwit (π : PhaseId) (r : Fin M0) (u w : AffV) (hadj : affAdj u w)
    (hnot : ¬ (r = π.1.1 ∧ ((u = π.1.2 ∧ w ∈ affAssign π.1.2 π.2) ∨ (w = π.1.2 ∧ u ∈ affAssign π.1.2 π.2)))) :
    Disjoint (grpPal π (r, u)) (grpPal π (r, w)) := by
  simp only [grpPal]
  by_cases hr : r = π.1.1
  · simp only [if_pos hr]
    exact affSpec.2.2.2.2.2.2.2.2.1 π.1.2 π.2 u w hadj (fun h => hnot ⟨hr, h⟩)
  · simp only [if_neg hr]
    have hside := affAdj_side hadj
    cases h1 : affSide u <;> cases h2 : affSide w
    · exact (hside (h1.trans h2.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact (hside (h1.trans h2.symm)).elim

/-- Expand a group palette `G ⊆ Fin 9` into bin names in `Fin (specS d0)`. -/
def expandGrp (G : Finset (Fin 9)) : Finset (Fin (specS d0)) :=
  Finset.univ.filter (fun c => ⟨c.1 / specP d0, by
    exact Nat.div_lt_of_lt_mul (show c.1 < specP d0 * 9 by rw [mul_comm]; exact c.2)⟩ ∈ G)

lemma expandGrp_card (G : Finset (Fin 9)) : (expandGrp G).card = G.card * specP d0 := by
  classical
  have hPpos : 0 < specP d0 := Nat.pow_pos (by decide)
  let P : Fin (specS d0) → Prop := fun c => ⟨c.1 / specP d0,
    Nat.div_lt_of_lt_mul (show c.1 < specP d0 * 9 by rw [mul_comm]; exact c.2)⟩ ∈ G
  let e : {c : Fin (specS d0) // P c} ≃ G × Fin (specP d0) := {
    toFun := fun x => (⟨⟨x.1.1 / specP d0, Nat.div_lt_of_lt_mul (show x.1.1 < specP d0 * 9 by rw [mul_comm]; exact x.1.2)⟩, x.2⟩,
      ⟨x.1.1 % specP d0, Nat.mod_lt _ hPpos⟩)
    invFun := fun y => ⟨⟨y.1.1.1 * specP d0 + y.2.1, by
        have h1 : y.1.1.1 + 1 ≤ 9 := y.1.1.2
        have h2 := y.2.2
        have hm : (y.1.1.1 + 1) * specP d0 ≤ 9 * specP d0 := Nat.mul_le_mul_right _ h1
        change y.1.1.1 * specP d0 + y.2.1 < 9 * specP d0
        calc y.1.1.1 * specP d0 + y.2.1 < y.1.1.1 * specP d0 + specP d0 := Nat.add_lt_add_left h2 _
          _ = (y.1.1.1 + 1) * specP d0 := by ring
          _ ≤ 9 * specP d0 := hm⟩, by
      have hdiv : (y.1.1.1 * specP d0 + y.2.1) / specP d0 = y.1.1.1 := by
        rw [mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt y.2.2, add_zero]
      show (⟨(y.1.1.1 * specP d0 + y.2.1) / specP d0, _⟩ : Fin 9) ∈ G
      simp [hdiv, y.1.2]⟩
    left_inv := fun ⟨c, _⟩ => Subtype.ext (Fin.ext (by
      dsimp; have := Nat.div_add_mod c.1 (specP d0); linarith))
    right_inv := fun ⟨⟨g, _⟩, r⟩ => by
      have hdiv : (g.1 * specP d0 + r.1) / specP d0 = g.1 := by
        rw [mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt r.2, add_zero]
      have hmod : (g.1 * specP d0 + r.1) % specP d0 = r.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact Prod.ext (Subtype.ext (Fin.ext hdiv)) (Fin.ext hmod)
  }
  have hcard : (expandGrp G).card = Fintype.card {c : Fin (specS d0) // P c} := by
    rw [expandGrp, ← Fintype.card_subtype P]
  rw [hcard, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

/-- Canonical name of a group for a bin index `c : Fin (specS d0)`. -/
def binGrp (c : Fin (specS d0)) : Fin 9 :=
  ⟨c.1 / specP d0, by exact Nat.div_lt_of_lt_mul (show c.1 < specP d0 * 9 by rw [mul_comm]; exact c.2)⟩

/-- Unpermuted palette of block `b` in phase `π` (size `2 * specP d0` if root, else `3 * specP d0`). -/
noncomputable def basePal (π : PhaseId) (b : BlockId) : Finset (Fin (specS d0)) :=
  expandGrp (grpPal π b)

lemma basePal_card (π : PhaseId) (b : BlockId) :
    (basePal π b).card = if b = π.1 then 2 * specP d0 else 3 * specP d0 := by
  rw [basePal, expandGrp_card]
  split_ifs with hb
  · subst hb; rw [grpPal_root]; decide
  · rw [grpPal_nonroot_card π b hb]

lemma basePal_disj_nonwit (π : PhaseId) (r : Fin M0) (u w : AffV) (hadj : affAdj u w)
    (hnot : ¬ (r = π.1.1 ∧ ((u = π.1.2 ∧ w ∈ affAssign π.1.2 π.2) ∨ (w = π.1.2 ∧ u ∈ affAssign π.1.2 π.2)))) :
    Disjoint (basePal π (r, u)) (basePal π (r, w)) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  have hg1 : binGrp c ∈ grpPal π (r, u) := (Finset.mem_filter.mp h1).2
  have hg2 : binGrp c ∈ grpPal π (r, w) := (Finset.mem_filter.mp h2).2
  exact Finset.disjoint_left.mp (grpPal_disj_nonwit π r u w hadj hnot) hg1 hg2

/-- Ordinary vertices of block `b` in phase `π` (all `3 * specP d0`, except root drops `specSet`). -/
noncomputable def ordFinset (π : PhaseId) (b : BlockId) : Finset (BlockV d0) :=
  if b = π.1 then Finset.univ \ specSet d0 (by decide) π.2 else Finset.univ

lemma ordFinset_card (π : PhaseId) (b : BlockId) :
    (ordFinset π b).card = (basePal π b).card := by
  rw [ordFinset, basePal_card]
  split_ifs with hb
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        card_blockV d0 (by decide), specSet_card d0 (by decide)]; omega
  · rw [Finset.card_univ, card_blockV d0 (by decide)]

/-- Fixed bijection `ordFinset π b ≃ Fin (basePal π b).card`. -/
noncomputable def ordEquiv (π : PhaseId) (b : BlockId) :
    {v : BlockV d0 // v ∈ ordFinset π b} ≃ Fin (basePal π b).card :=
  (ordFinset π b).equivFin.trans (Equiv.cast (congrArg Fin (ordFinset_card π b)))

/-- Fixed bijection `Fin (basePal π b).card ≃ basePal π b`. -/
noncomputable def palEquiv (π : PhaseId) (b : BlockId) :
    Fin (basePal π b).card ≃ {c : Fin (specS d0) // c ∈ basePal π b} :=
  (basePal π b).equivFin.symm

/-- The `specQ d0` witness blocks for phase `π` and bin `c` (all in copy `π.1.1`, all `≠ π.1`). -/
noncomputable def witBlocks (π : PhaseId) (c : Fin (specS d0)) : Finset BlockId :=
  (Finset.univ.filter (fun u : AffV => affWitGrp π.1.2 π.2 u = some ⟨(binGrp c).1 / 3, by omega⟩)).map
    ⟨fun u => (π.1.1, u), fun _ _ h => (Prod.mk.inj h).2⟩

lemma witBlocks_card (π : PhaseId) (c : Fin (specS d0)) :
    (witBlocks π c).card = specQ d0 := by
  rw [witBlocks, Finset.card_map]
  exact affSpec.2.2.2.2.2.2.2.2.2.2.2.2 π.1.2 π.2 ⟨(binGrp c).1 / 3, by omega⟩

lemma witBlocks_ne_root (π : PhaseId) (c : Fin (specS d0)) {b : BlockId} (hb : b ∈ witBlocks π c) :
    b ≠ π.1 := by
  rcases Finset.mem_map.mp hb with ⟨u, hu, rfl⟩
  have hw := (Finset.mem_filter.mp hu).2
  have ha : u ∈ affAssign π.1.2 π.2 := by
    by_contra hn; rw [affSpec.2.2.2.2.2.2.2.2.2.2.1 π.1.2 π.2 u hn] at hw; cases hw
  have hdir := affSpec.2.2.2.2.1 π.1.2 π.2 u ha
  have hadj := affSpec.1 π.1.2 u hdir
  intro heq; exact (affAdj_side hadj) (by rw [(Prod.mk.inj heq).2])

lemma witBlocks_mem_assign (π : PhaseId) (c : Fin (specS d0)) {b : BlockId} (hb : b ∈ witBlocks π c) :
    b.1 = π.1.1 ∧ b.2 ∈ affAssign π.1.2 π.2 := by
  rcases Finset.mem_map.mp hb with ⟨u, hu, rfl⟩
  have hw := (Finset.mem_filter.mp hu).2
  refine ⟨rfl, ?_⟩
  by_contra hn; rw [affSpec.2.2.2.2.2.2.2.2.2.2.1 π.1.2 π.2 u hn] at hw; cases hw

lemma witBlocks_mem_basePal (π : PhaseId) (c : Fin (specS d0)) {b : BlockId} (hb : b ∈ witBlocks π c) :
    c ∈ basePal π b := by
  rcases Finset.mem_map.mp hb with ⟨u, hu, rfl⟩
  have hw := (Finset.mem_filter.mp hu).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  show binGrp c ∈ grpPal π (π.1.1, u)
  rw [grpPal, if_pos rfl]
  exact affSpec.2.2.2.2.2.2.2.2.2.2.2.1 π.1.2 π.2 u (binGrp c) (by simpa using hw)

lemma witBlocks_disj_other_phase {π π' : PhaseId} (hne : π' ≠ π)
    (c : Fin (specS d0)) {b : BlockId} (hb : b ∈ witBlocks π c) :
    Disjoint (basePal π' π.1) (basePal π' b) := by
  rcases witBlocks_mem_assign π c hb with ⟨hr, ha⟩
  have hdir := affSpec.2.2.2.2.1 π.1.2 π.2 b.2 ha
  have hadj := affSpec.1 π.1.2 b.2 hdir
  have hbe : b = (π.1.1, b.2) := Prod.ext hr rfl
  rw [hbe]
  refine basePal_disj_nonwit π' π.1.1 π.1.2 b.2 hadj ?_
  rintro ⟨hr', (⟨hv1, hw1⟩ | ⟨hv2, hu2⟩)⟩
  · have hσ : π'.2 ≠ π.2 := fun h => hne (Prod.ext (Prod.ext hr'.symm hv1.symm) h)
    exact Finset.disjoint_left.mp (affSpec.2.2.2.2.2.1 π.1.2 π'.2 π.2 hσ) (hv1 ▸ hw1) ha
  · have hdir' := affSpec.2.2.2.2.1 π'.1.2 π'.2 π.1.2 (hv2 ▸ hu2)
    exact affSpec.2.1 π.1.2 b.2 hdir (hv2 ▸ hdir')

/-- Probability space `Ω = TypeChoice × PermChoice × BijChoice`. -/
abbrev TypeChoice := BlockId → Bool
abbrev PermChoice := PhaseId → Fin M0 → Equiv.Perm (Fin (specS d0))
abbrev BijChoice := ∀ (π : PhaseId) (b : BlockId), Equiv.Perm (Fin (basePal π b).card)
abbrev Ω := TypeChoice × PermChoice × BijChoice

/-- Assign bin name (if ordinary) to vertex `v` in phase `π` under `(perm, bij)`. -/
noncomputable def binOfPB (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (v : FV0) :
    Option (Fin (specS d0)) :=
  if hv : v.2 ∈ ordFinset π v.1 then
    some (perm π v.1.1 (palEquiv π v.1 (bij π v.1 (ordEquiv π v.1 ⟨v.2, hv⟩))).1)
  else none

/-- The `specQ d0` witness vertices for phase `π` and permuted bin name `c`. -/
noncomputable def witPB (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (c : Fin (specS d0)) :
    Finset FV0 :=
  let c0 := (perm π π.1.1).symm c
  (witBlocks π c0).attach.image fun ⟨b, hb⟩ =>
    let idx := (palEquiv π b).symm ⟨c0, witBlocks_mem_basePal π c0 hb⟩
    let v0 := (ordEquiv π b).symm ((bij π b).symm idx)
    (b, v0.1)

private lemma mem_ite_sdiff_iff {α : Type*} [Fintype α] [DecidableEq α] {p : Prop} [Decidable p]
    (s : Finset α) (x : α) :
    x ∈ (if p then Finset.univ \ s else Finset.univ) ↔ ¬ (p ∧ x ∈ s) := by
  by_cases hp : p
  · rw [if_pos hp, Finset.mem_sdiff]
    exact ⟨fun h ⟨_, hs⟩ => h.2 hs, fun h => ⟨Finset.mem_univ _, fun hs => h ⟨hp, hs⟩⟩⟩
  · rw [if_neg hp]
    exact ⟨fun _ ⟨h, _⟩ => hp h, fun _ => Finset.mem_univ _⟩

private lemma mem_ordFinset_iff (π : PhaseId) (b : BlockId) (x : BlockV d0) :
    x ∈ ordFinset π b ↔ ¬ (b = π.1 ∧ x ∈ specSet d0 (by decide) π.2) := by
  unfold ordFinset
  exact mem_ite_sdiff_iff (specSet d0 (by decide) π.2) x

lemma binOfPB_none_iff (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (v : FV0) :
    binOfPB perm bij π v = none ↔ v.1 = π.1 ∧ v.2 ∈ specSet d0 (by decide) π.2 := by
  rcases v with ⟨b, x⟩
  unfold binOfPB
  dsimp only
  by_cases hv : x ∈ ordFinset π b
  · rw [dif_pos hv]
    refine ⟨?_, fun h => ((mem_ordFinset_iff π b x).mp hv h).elim⟩
    intro h; cases h
  · rw [dif_neg hv]
    exact ⟨fun _ => by_contra fun h => hv ((mem_ordFinset_iff π b x).mpr h), fun _ => rfl⟩

lemma binOfPB_inj_block (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (u v : FV0)
    (c : Fin (specS d0)) (hu : binOfPB perm bij π u = some c) (hv : binOfPB perm bij π v = some c)
    (hblk : u.1 = v.1) : u = v := by
  rcases u with ⟨bu, vu⟩; rcases v with ⟨bv, vv⟩; dsimp at hblk; subst hblk
  simp only [binOfPB] at hu hv
  split_ifs at hu hv with h1 h2
  have heq : perm π bu.1 (palEquiv π bu (bij π bu (ordEquiv π bu ⟨vu, h1⟩))).1 =
             perm π bu.1 (palEquiv π bu (bij π bu (ordEquiv π bu ⟨vv, h2⟩))).1 :=
    (Option.some.inj hu).trans (Option.some.inj hv).symm
  have h1' := (ordEquiv π bu).injective ((bij π bu).injective ((palEquiv π bu).injective
    (Subtype.ext ((perm π bu.1).injective heq))))
  exact Prod.ext rfl (congrArg Subtype.val h1')

lemma witPB_sub (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (c : Fin (specS d0)) :
    ∀ v ∈ witPB perm bij π c, binOfPB perm bij π v = some c := by
  intro v hv
  simp only [witPB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hv
  rcases hv with ⟨b, hb, rfl⟩
  have hhr : b.1 = π.1.1 := (witBlocks_mem_assign π ((perm π π.1.1).symm c) hb).1
  simp only [binOfPB]
  have hmem := ((ordEquiv π b).symm ((bij π b).symm ((palEquiv π b).symm ⟨(perm π π.1.1).symm c,
    witBlocks_mem_basePal π ((perm π π.1.1).symm c) hb⟩))).2
  rw [dif_pos hmem]
  simp [hhr]

lemma witPB_card (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (c : Fin (specS d0)) :
    (witPB perm bij π c).card = specQ d0 := by
  rw [witPB, Finset.card_image_of_injective]
  · rw [Finset.card_attach, witBlocks_card]
  · intro ⟨b1, _⟩ ⟨b2, _⟩ h; exact Subtype.ext (Prod.mk.inj h).1

lemma witPB_blocks (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (c : Fin (specS d0)) :
    (witPB perm bij π c).image Prod.fst = witBlocks π ((perm π π.1.1).symm c) := by
  ext b; simp only [witPB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩; exact hb'
  · intro hb; exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩

lemma witPB_types_iff (tp : TypeChoice) (perm : PermChoice) (bij : BijChoice)
    (π : PhaseId) (c : Fin (specS d0)) (bt : Bool) :
    ((witPB perm bij π c).filter (fun v => tp v.1 = bt)).card =
    ((witBlocks π ((perm π π.1.1).symm c)).filter (fun b => tp b = bt)).card := by
  rw [← witPB_blocks perm bij π c]
  have hinj : Set.InjOn Prod.fst ((witPB perm bij π c).filter (fun v => tp v.1 = bt) : Set FV0) := by
    intro u hu v hv heq
    exact binOfPB_inj_block perm bij π u v c
      (witPB_sub perm bij π c u (Finset.mem_filter.mp hu).1)
      (witPB_sub perm bij π c v (Finset.mem_filter.mp hv).1) heq
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_image] at hu ⊢
    exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩
  · intro u hu v hv h; exact hinj hu hv h
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_image] at hb ⊢
    rcases hb.1 with ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu, hb.2⟩, rfl⟩

/-! ### The 5 bad events `E₁..E₅` -/

def E1 (ω : Ω) : Prop :=
  ∃ π : PhaseId, ∃ c : Fin (specS d0), ∃ bt : Bool,
    ((witPB ω.2.1 ω.2.2 π c).filter (fun v => ω.1 v.1 = bt)).card ≤ 1

def E2 (ω : Ω) : Prop :=
  ∃ π : PhaseId, ∃ c : Fin (specS d0), ∃ v : FV0,
    ∃ B : Finset BlockId, B.card = 32 ∧ v.1 ∉ B ∧
    ∀ b ∈ B, ∃ w : FV0, w.1 = b ∧ binOfPB ω.2.1 ω.2.2 π w = some c ∧
      ∃ π' : PhaseId, π' ≠ π ∧ ∃ c' : Fin (specS d0),
        binOfPB ω.2.1 ω.2.2 π' w = some c' ∧ binOfPB ω.2.1 ω.2.2 π' v = some c'

def sharesBin (perm : PermChoice) (bij : BijChoice) (π : PhaseId) (u v : FV0) : Prop :=
  ∃ c : Fin (specS d0), binOfPB perm bij π u = some c ∧ binOfPB perm bij π v = some c

def reqPh (i : ℕ) : ℕ := (i + 30) / 31

lemma sum_reqPh_ge : 640 ≤ ∑ i : Fin 200, reqPh i.1 := by
  have h1 : ∑ i : Fin 200, reqPh i.1 = ∑ i ∈ Finset.range 200, reqPh i :=
    Fin.sum_univ_eq_sum_range reqPh 200
  rw [h1]
  have hsub : (Finset.Ico 32 63 ∪ Finset.Ico 63 125 ∪ Finset.Ico 125 187 ∪ Finset.Ico 187 200) ⊆ Finset.range 200 := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
  have hd01 : Disjoint (Finset.Ico 32 63) (Finset.Ico 63 125) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Ico] at h1 h2; omega
  have hd12 : Disjoint (Finset.Ico 32 63 ∪ Finset.Ico 63 125) (Finset.Ico 125 187) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
  have hd23 : Disjoint (Finset.Ico 32 63 ∪ Finset.Ico 63 125 ∪ Finset.Ico 125 187) (Finset.Ico 187 200) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
  calc 640 ≤ 31 * 2 + 62 * 3 + 62 * 5 + 13 * 7 := by decide
    _ ≤ (∑ _x ∈ Finset.Ico 32 63, 2) + (∑ _x ∈ Finset.Ico 63 125, 3) +
        (∑ _x ∈ Finset.Ico 125 187, 5) + (∑ _x ∈ Finset.Ico 187 200, 7) := by
        simp [Nat.card_Ico]
    _ ≤ (∑ x ∈ Finset.Ico 32 63, reqPh x) + (∑ x ∈ Finset.Ico 63 125, reqPh x) +
        (∑ x ∈ Finset.Ico 125 187, reqPh x) + (∑ x ∈ Finset.Ico 187 200, reqPh x) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact Finset.sum_le_sum fun x hx => by simp only [Finset.mem_Ico, reqPh] at hx ⊢; omega
        · exact Finset.sum_le_sum fun x hx => by simp only [Finset.mem_Ico, reqPh] at hx ⊢; omega
        · exact Finset.sum_le_sum fun x hx => by simp only [Finset.mem_Ico, reqPh] at hx ⊢; omega
        · exact Finset.sum_le_sum fun x hx => by simp only [Finset.mem_Ico, reqPh] at hx ⊢; omega
    _ = ∑ x ∈ (Finset.Ico 32 63 ∪ Finset.Ico 63 125 ∪ Finset.Ico 125 187 ∪ Finset.Ico 187 200), reqPh x := by
        rw [Finset.sum_union hd23, Finset.sum_union hd12, Finset.sum_union hd01]
    _ ≤ ∑ x ∈ Finset.range 200, reqPh x := Finset.sum_le_sum_of_subset hsub

def E3 (ω : Ω) : Prop :=
  ∃ v : Fin 200 → FV0,
    Function.Injective (fun i => (v i).1) ∧
    ∀ i : Fin 200,
      ∃ T : Finset PhaseId, T.card = reqPh i.1 ∧
        ∀ π ∈ T, ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin ω.2.1 ω.2.2 π (v j) (v i)

def E4 (ω : Ω) : Prop :=
  ∃ A : PhaseId → Finset (Fin (specS d0)),
    (∑ π : PhaseId, (A π).card) ≤ 10 * specP d0 ∧
    (∀ π : PhaseId, (A π).card ≤ specS d0 - specP d0 / 4) ∧
    (Finset.univ.filter (fun v : FV0 => ∀ π : PhaseId, ∀ c ∈ A π, binOfPB ω.2.1 ω.2.2 π v ≠ some c)).card ≤ 2000 * specP d0

def E5 (ω : Ω) : Prop :=
  ∃ π : PhaseId, ∃ u : ℕ, 1 ≤ u ∧ u ≤ specP d0 / 4 ∧
    ∃ U : Finset (Fin (specS d0)), U.card = u ∧
    ∃ B : Finset (PhaseId × Fin (specS d0)), B.card ≤ u ∧ (∀ p ∈ B, p.1 ≠ π) ∧
    (specQ d0 - 203) * u ≤
      ((U.biUnion (fun c => witPB ω.2.1 ω.2.2 π c)).filter
        (fun v => ∃ p ∈ B, binOfPB ω.2.1 ω.2.2 p.1 v = some p.2)).card

/-! ### Helper bound for a single `binOfPB` hit under a uniform bijection -/

lemma badFrac_bij_hit (perm : PermChoice) (π : PhaseId) (b : BlockId) (v : BlockV d0) (c : Fin (specS d0)) :
    badFrac (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
      ∃ h : v ∈ ordFinset π b,
        perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) ≤
    (1 : ℝ) / (2 * specP d0 : ℝ) := by
  classical
  have hPpos : (0 : ℝ) < specP d0 := by exact_mod_cast (by simp [specP] : 0 < specP d0)
  by_cases hv : v ∈ ordFinset π b
  · let c0 := (perm π b.1).symm c
    by_cases hc : c0 ∈ basePal π b
    · let i := ordEquiv π b ⟨v, hv⟩
      let t := (palEquiv π b).symm ⟨c0, hc⟩
      have heq : badFrac (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
          ∃ h : v ∈ ordFinset π b, perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) =
          badFrac (fun σ : Equiv.Perm (Fin (basePal π b).card) => σ i ∈ ({t} : Finset _)) := by
        congr 1; funext σ; simp only [propext_iff]
        constructor
        · rintro ⟨_, he⟩
          have h1 : (palEquiv π b (σ i)).1 = c0 := by
            simpa [c0] using congrArg (perm π b.1).symm he
          exact Finset.mem_singleton.mpr (by
            have : palEquiv π b (σ i) = ⟨c0, hc⟩ := Subtype.ext h1
            simpa [t] using congrArg (palEquiv π b).symm this)
        · intro hmem
          have hst : σ i = t := Finset.mem_singleton.mp hmem
          refine ⟨hv, ?_⟩
          rw [hst]; simp [t, c0]
      rw [heq, badFrac_perm_mem, Finset.card_singleton, Nat.cast_one]
      have hcard_ge : 2 * specP d0 ≤ (basePal π b).card := by
        rw [basePal_card]; split_ifs <;> [exact le_rfl; exact Nat.mul_le_mul_right _ (by decide)]
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) hPpos) (by exact_mod_cast hcard_ge)
    · have : (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
          ∃ h : v ∈ ordFinset π b, perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) =
          fun _ => False := by
        funext σ; apply propext; constructor
        · rintro ⟨_, he⟩
          have h1 : (palEquiv π b (σ (ordEquiv π b ⟨v, hv⟩))).1 = c0 := by
            simpa [c0] using congrArg (perm π b.1).symm he
          exact hc (h1 ▸ (palEquiv π b _).2)
        · exact False.elim
      rw [this]; simp only [badFrac, Finset.filter_const, if_false, Finset.card_empty, Nat.cast_zero, zero_div]
      exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) hPpos.le)
  · have : (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
        ∃ h : v ∈ ordFinset π b, perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) =
        fun _ => False := by
      funext σ; apply propext; exact ⟨fun ⟨h, _⟩ => hv h, False.elim⟩
    rw [this]; simp only [badFrac, Finset.filter_const, if_false, Finset.card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) hPpos.le)

lemma badFrac_bij_hit_set (perm : PermChoice) (π : PhaseId) (b : BlockId) (v : BlockV d0)
    (T : Finset (Fin (specS d0))) :
    badFrac (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
      ∃ c ∈ T, ∃ h : v ∈ ordFinset π b,
        perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) ≤
    (T.card : ℝ) / (2 * specP d0 : ℝ) := by
  calc badFrac _ ≤ ∑ c ∈ T, badFrac (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
          ∃ h : v ∈ ordFinset π b, perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) :=
        badFrac_union_le T _
    _ ≤ ∑ _c ∈ T, (1 : ℝ) / (2 * specP d0 : ℝ) := Finset.sum_le_sum fun c _ => badFrac_bij_hit perm π b v c
    _ = (T.card : ℝ) / (2 * specP d0 : ℝ) := by simp [div_eq_mul_inv]

private lemma badFrac_eq_natCard_subtype {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    badFrac P = (Nat.card {ω : Ω // P ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold badFrac
  refine congrArg (fun k : ℕ => (k : ℝ) / (Fintype.card Ω : ℝ)) ?_
  rw [← Fintype.card_subtype P, Nat.card_eq_fintype_card]

private lemma badFrac_perm_inv_subset_le {n : ℕ} (S T : Finset (Fin n)) :
    badFrac (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ.symm i ∈ T) ≤
    ((T.card : ℝ) / (n : ℝ)) ^ S.card := by
  have heq : badFrac (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ.symm i ∈ T) =
      badFrac (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ i ∈ T) := by
    rw [badFrac_eq_natCard_subtype, badFrac_eq_natCard_subtype]
    refine congrArg (fun k : ℕ => (k : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ?_
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.symm, x.2⟩
        invFun := fun x => ⟨x.1.symm, by simpa only [Equiv.symm_symm] using x.2⟩
        left_inv := fun x => Subtype.ext (Equiv.symm_symm x.1)
        right_inv := fun x => Subtype.ext (Equiv.symm_symm x.1) }
  rw [heq]
  exact badFrac_perm_subset_le S T

private lemma badFrac_bij_subset_aux {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C_all : Finset α) (V_all : Finset β)
    (eP : Fin n ≃ {c : α // c ∈ C_all})
    (eO : {v : β // v ∈ V_all} ≃ Fin n)
    (f : Equiv.Perm α)
    (Cset : Finset α) (Tset : Finset β) :
    badFrac (fun σ : Equiv.Perm (Fin n) =>
      ∀ c ∈ Cset, ∃ v ∈ Tset, ∃ h : v ∈ V_all, f (eP (σ (eO ⟨v, h⟩))).1 = c) ≤
    ((Tset.card : ℝ) / (n : ℝ)) ^ Cset.card := by
  classical
  by_cases hall : ∀ c ∈ Cset, f.symm c ∈ C_all
  · let S : Finset (Fin n) :=
      Cset.biUnion fun c => if hc : f.symm c ∈ C_all then {eP.symm ⟨f.symm c, hc⟩} else ∅
    have hScard : S.card = Cset.card := by
      refine Finset.card_bij (fun x _ => f (eP x).1) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨c, hcC, hxc⟩
        rw [dif_pos (hall c hcC)] at hxc
        rw [Finset.mem_singleton.mp hxc]; simpa using hcC
      · intro x _ y _ hxy
        exact eP.injective (Subtype.ext (f.injective hxy))
      · intro c hcC
        have hc := hall c hcC
        refine ⟨eP.symm ⟨f.symm c, hc⟩, ?_, by simp⟩
        exact Finset.mem_biUnion.mpr ⟨c, hcC, by rw [dif_pos hc]; simp⟩
    let T : Finset (Fin n) :=
      Tset.biUnion fun v => if hv : v ∈ V_all then {eO ⟨v, hv⟩} else ∅
    have hTcard : T.card ≤ Tset.card :=
      calc T.card ≤ ∑ v ∈ Tset, (if hv : v ∈ V_all then ({eO ⟨v, hv⟩} : Finset _) else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Tset, 1 := Finset.sum_le_sum fun v _ => by split_ifs <;> simp
        _ = Tset.card := by simp
    have hmono : badFrac (fun σ : Equiv.Perm (Fin n) =>
          ∀ c ∈ Cset, ∃ v ∈ Tset, ∃ h : v ∈ V_all, f (eP (σ (eO ⟨v, h⟩))).1 = c) ≤
        badFrac (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ.symm i ∈ T) := by
      refine badFrac_mono fun σ h i hi => ?_
      rcases Finset.mem_biUnion.mp hi with ⟨c, hcC, hic⟩
      rw [dif_pos (hall c hcC)] at hic
      rw [Finset.mem_singleton.mp hic]
      rcases h c hcC with ⟨v, hvT, hvo, he⟩
      have h1 : eP (σ (eO ⟨v, hvo⟩)) = ⟨f.symm c, hall c hcC⟩ :=
        Subtype.ext (by simpa using congrArg f.symm he)
      have h2 : σ (eO ⟨v, hvo⟩) = eP.symm ⟨f.symm c, hall c hcC⟩ := by
        simpa using congrArg eP.symm h1
      exact Finset.mem_biUnion.mpr ⟨v, hvT, by rw [dif_pos hvo]; simp [← h2]⟩
    calc badFrac _ ≤ badFrac (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ.symm i ∈ T) := hmono
      _ ≤ ((T.card : ℝ) / (n : ℝ)) ^ S.card := badFrac_perm_inv_subset_le S T
      _ = ((T.card : ℝ) / (n : ℝ)) ^ Cset.card := by rw [hScard]
      _ ≤ ((Tset.card : ℝ) / (n : ℝ)) ^ Cset.card :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (div_le_div_of_nonneg_right (by exact_mod_cast hTcard) (Nat.cast_nonneg _)) _
  · push Not at hall
    rcases hall with ⟨c, hcC, hcn⟩
    have hfalse : ∀ σ : Equiv.Perm (Fin n),
        ¬ (∀ c' ∈ Cset, ∃ v ∈ Tset, ∃ h : v ∈ V_all, f (eP (σ (eO ⟨v, h⟩))).1 = c') := by
      intro σ h
      rcases h c hcC with ⟨v, _, hvo, he⟩
      have h1 : (eP (σ (eO ⟨v, hvo⟩))).1 = f.symm c := by
        simpa using congrArg f.symm he
      exact hcn (h1 ▸ (eP (σ (eO ⟨v, hvo⟩))).2)
    have hzero : badFrac (fun σ : Equiv.Perm (Fin n) =>
        ∀ c' ∈ Cset, ∃ v ∈ Tset, ∃ h : v ∈ V_all, f (eP (σ (eO ⟨v, h⟩))).1 = c') = 0 := by
      rw [badFrac_eq_natCard_subtype]
      haveI : IsEmpty {ω : Equiv.Perm (Fin n) //
          ∀ c' ∈ Cset, ∃ v ∈ Tset, ∃ h : v ∈ V_all, f (eP (ω (eO ⟨v, h⟩))).1 = c'} :=
        ⟨fun ⟨σ, hσ⟩ => hfalse σ hσ⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
    rw [hzero]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

lemma badFrac_bij_subset_target (perm : PermChoice) (π : PhaseId) (b : BlockId)
    (Cset : Finset (Fin (specS d0))) (Tset : Finset (BlockV d0)) :
    badFrac (fun σ : Equiv.Perm (Fin (basePal π b).card) =>
      ∀ c ∈ Cset, ∃ v ∈ Tset, ∃ h : v ∈ ordFinset π b,
        perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c) ≤
    ((Tset.card : ℝ) / (3 * specP d0 : ℝ)) ^ Cset.card ∨ b = π.1 := by
  by_cases hbr : b = π.1
  · exact Or.inr hbr
  left
  have hcard_pal : (basePal π b).card = 3 * specP d0 := by rw [basePal_card, if_neg hbr]
  have hdenom : ((basePal π b).card : ℝ) = (3 * specP d0 : ℝ) := by
    have : ((basePal π b).card : ℝ) = ((3 * specP d0 : ℕ) : ℝ) := congrArg Nat.cast hcard_pal
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
  rw [← hdenom]
  exact badFrac_bij_subset_aux (basePal π b) (ordFinset π b) (palEquiv π b) (ordEquiv π b)
    (perm π b.1) Cset Tset


end MainConstruction

end Mod_MainA

section Mod_MainB

open SimpleGraph Finset
open scoped Classical

section MainConstruction

/-! ### Fintype instances on the finite probability space `Ω` -/

noncomputable instance instFintypeTypeChoice : Fintype TypeChoice := Pi.instFintype
noncomputable instance instFintypePermChoice : Fintype PermChoice := Pi.instFintype
noncomputable instance instFintypeBijChoice : Fintype BijChoice := Pi.instFintype
noncomputable instance instFintypeOmega : Fintype Ω := instFintypeProd TypeChoice (PermChoice × BijChoice)
instance instNonemptyTypeChoice : Nonempty TypeChoice := ⟨fun _ => false⟩
instance instNonemptyPermChoice : Nonempty PermChoice := ⟨fun _ _ => Equiv.refl _⟩
instance instNonemptyBijChoice : Nonempty BijChoice := ⟨fun _ _ => Equiv.refl _⟩

private lemma badFrac_false_eq_zero {Ω : Type*} [Fintype Ω] (P : Ω → Prop) (h : ∀ ω, ¬ P ω) :
    badFrac P = 0 := by
  rw [badFrac_eq_natCard_subtype]
  have : IsEmpty {ω : Ω // P ω} := ⟨fun ⟨ω, hω⟩ => h ω hω⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

private lemma badFrac_true_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    badFrac (fun _ : Ω => True) = 1 := by
  rw [badFrac_eq_natCard_subtype]
  have hc : Nat.card {ω : Ω // True} = Fintype.card Ω := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr ⟨Subtype.val, fun ω => ⟨ω, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hc, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma badFrac_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) (Q : β → Prop) (h : ∀ a, P a ↔ Q (e a)) :
    badFrac P = badFrac Q := by
  rw [badFrac_eq_natCard_subtype, badFrac_eq_natCard_subtype, Fintype.card_congr e]
  refine congrArg (fun k : ℕ => (k : ℝ) / (Fintype.card β : ℝ)) ?_
  exact Nat.card_congr
    { toFun := fun x => ⟨e x.1, (h x.1).mp x.2⟩
      invFun := fun y => ⟨e.symm y.1, (h (e.symm y.1)).mpr (by simpa only [Equiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

private lemma badFrac_drop_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (Q : β → Prop) : badFrac (fun p : α × β => Q p.2) = badFrac Q := by
  rw [badFrac_eq_natCard_subtype, badFrac_eq_natCard_subtype, Fintype.card_prod, Nat.cast_mul]
  have hcard : Nat.card {p : α × β // Q p.2} = Fintype.card α * Nat.card {b : β // Q b} := by
    calc Nat.card {p : α × β // Q p.2}
        = Nat.card (α × {b : β // Q b}) := Nat.card_congr
            { toFun := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
              invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
      _ = Nat.card α * Nat.card {b : β // Q b} := Nat.card_prod _ _
      _ = Fintype.card α * Nat.card {b : β // Q b} := by rw [Nat.card_eq_fintype_card]
  rw [hcard, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma badFrac_drop_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (P : α → Prop) : badFrac (fun p : α × β => P p.1) = badFrac P := by
  rw [badFrac_congr_equiv (Equiv.prodComm α β) (fun p => P p.1) (fun p => P p.2) (fun _ => Iff.rfl)]
  exact badFrac_drop_fst P

private lemma badFrac_filter_bits_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS1 : 1 ≤ S.card) (bt : Bool) :
    badFrac (fun tp : ι → Bool => (S.filter (fun b => tp b = bt)).card ≤ 1) ≤
    ((2 * (1 + S.card) : ℕ) : ℝ) / (2 : ℝ) ^ S.card := by
  classical
  have hcov : ∀ tp : ι → Bool, (S.filter (fun b => tp b = bt)).card ≤ 1 →
      (∀ b ∈ S, tp b = !bt) ∨ ∃ b0 ∈ S, ∀ b ∈ S, b ≠ b0 → tp b = !bt := by
    intro tp hcard
    by_cases h0 : (S.filter (fun b => tp b = bt)).card = 0
    · left; intro b hb
      have : tp b ≠ bt := fun he => by
        have hm : b ∈ S.filter (fun b => tp b = bt) := Finset.mem_filter.mpr ⟨hb, he⟩
        have := Finset.card_pos.mpr ⟨b, hm⟩; omega
      cases h1 : tp b <;> cases h2 : bt <;> simp_all
    · right
      rcases Finset.card_pos.mp (by omega : 0 < (S.filter (fun b => tp b = bt)).card) with ⟨b0, hb0⟩
      refine ⟨b0, (Finset.mem_filter.mp hb0).1, fun b hb hne => ?_⟩
      have : tp b ≠ bt := fun he => by
        have : 1 < (S.filter (fun b => tp b = bt)).card :=
          Finset.one_lt_card.mpr ⟨b0, hb0, b, Finset.mem_filter.mpr ⟨hb, he⟩, hne.symm⟩
        omega
      cases h1 : tp b <;> cases h2 : bt <;> simp_all
  have hbit1 : ∀ A : Finset ι,
      badFrac (fun tp : ι → Bool => ∀ b ∈ A, tp b = !bt) ≤ (1 / 2 : ℝ) ^ A.card := fun A => by
    calc badFrac _ ≤ ∏ _b ∈ A, (1 / 2 : ℝ) :=
          badFrac_pi_indep_le A (fun _ x => x = !bt) (fun _ _ => by norm_num) fun _ _ => by
            rw [badFrac_eq_natCard_subtype]
            have hc : Nat.card {x : Bool // x = !bt} = 1 := by
              rw [Nat.card_eq_fintype_card]; exact Fintype.card_unique
            rw [hc, Fintype.card_bool]; norm_num
      _ = (1 / 2 : ℝ) ^ A.card := by simp
  calc badFrac (fun tp : ι → Bool => (S.filter (fun b => tp b = bt)).card ≤ 1)
      ≤ badFrac (fun tp : ι → Bool => (∀ b ∈ S, tp b = !bt) ∨ ∃ b0 ∈ S, ∀ b ∈ S.erase b0, tp b = !bt) :=
        badFrac_mono fun tp htp => (hcov tp htp).imp id fun ⟨b0, hb0, hb⟩ =>
          ⟨b0, hb0, fun b hbm => hb b (Finset.mem_of_mem_erase hbm) (Finset.ne_of_mem_erase hbm)⟩
    _ ≤ badFrac (fun tp : ι → Bool => ∀ b ∈ S, tp b = !bt) +
        badFrac (fun tp : ι → Bool => ∃ b0 ∈ S, ∀ b ∈ S.erase b0, tp b = !bt) := by
        have h2 := badFrac_union_le (Finset.univ : Finset (Fin 2)) (fun (i : Fin 2) (tp : ι → Bool) =>
          if i = 0 then ∀ b ∈ S, tp b = !bt else ∃ b0 ∈ S, ∀ b ∈ S.erase b0, tp b = !bt)
        have hm : badFrac (fun tp : ι → Bool => (∀ b ∈ S, tp b = !bt) ∨ ∃ b0 ∈ S, ∀ b ∈ S.erase b0, tp b = !bt) ≤
            badFrac (fun tp : ι → Bool => ∃ i ∈ (Finset.univ : Finset (Fin 2)),
              if i = 0 then ∀ b ∈ S, tp b = !bt else ∃ b0 ∈ S, ∀ b ∈ S.erase b0, tp b = !bt) :=
          badFrac_mono fun tp h => h.elim (fun h1 => ⟨0, Finset.mem_univ _, by simpa using h1⟩)
            (fun h2 => ⟨1, Finset.mem_univ _, by simpa using h2⟩)
        refine hm.trans (h2.trans ?_); simp [Fin.sum_univ_two]
    _ ≤ (1 / 2 : ℝ) ^ S.card + ∑ b0 ∈ S, (1 / 2 : ℝ) ^ (S.erase b0).card :=
        add_le_add (hbit1 S) ((badFrac_union_le S _).trans (Finset.sum_le_sum fun b0 _ => hbit1 (S.erase b0)))
    _ = (1 / 2 : ℝ) ^ S.card + S.card * (1 / 2 : ℝ) ^ (S.card - 1) := by
        congr 1
        calc ∑ b0 ∈ S, (1 / 2 : ℝ) ^ (S.erase b0).card
            = ∑ _b0 ∈ S, (1 / 2 : ℝ) ^ (S.card - 1) := Finset.sum_congr rfl fun b0 hb0 => by
                rw [Finset.card_erase_of_mem hb0]
          _ = S.card * (1 / 2 : ℝ) ^ (S.card - 1) := by simp
    _ ≤ ((2 * (1 + S.card) : ℕ) : ℝ) / (2 : ℝ) ^ S.card := by
        have hpow : (1 / 2 : ℝ) ^ (S.card - 1) = 2 * (1 / 2 : ℝ) ^ S.card := by
          conv_rhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow, one_div, inv_pow]; push_cast
        have hs : ((2 : ℝ) ^ S.card)⁻¹ + (S.card : ℝ) * (2 * ((2 : ℝ) ^ S.card)⁻¹) =
            (1 + 2 * (S.card : ℝ)) / (2 : ℝ) ^ S.card := by ring
        rw [hs]
        exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)

private lemma card_prod_univ {α β : Type*} [Fintype α] [Fintype β] :
    ((Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β)).card = Fintype.card α * Fintype.card β := by
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ]

private lemma card_univ_prod {α β : Type*} [Fintype α] [Fintype β] :
    Fintype.card (α × β) = Fintype.card α * Fintype.card β :=
  Fintype.card_prod α β

private lemma card_pi_const_univ {α β : Type*} [Fintype α] [Fintype β] :
    Fintype.card (α → β) = (Fintype.card β) ^ (Fintype.card α) :=
  Fintype.card_fun

private lemma natCard_fun_eq {α β : Type*} [Finite α] [Finite β] :
    Nat.card (α → β) = (Nat.card β) ^ (Nat.card α) := by
  haveI := Fintype.ofFinite α
  haveI := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun]

private lemma badFrac_union_univ_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (P : ι → Ω → Prop)
    {c : ℝ} (h : ∀ i : ι, badFrac (P i) ≤ c) :
    badFrac (fun ω => ∃ i : ι, P i ω) ≤ (Nat.card ι : ℝ) * c := by
  have hu := badFrac_union_le (Finset.univ : Finset ι) P
  have hm : badFrac (fun ω => ∃ i : ι, P i ω) ≤ badFrac (fun ω => ∃ i ∈ (Finset.univ : Finset ι), P i ω) :=
    badFrac_mono fun ω ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
  calc badFrac _ ≤ ∑ i : ι, badFrac (P i) := hm.trans hu
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => h i
    _ = (Nat.card ι : ℝ) * c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]

/-! ### Bounds on `E₁, E₂, E₃, E₄, E₅` -/

lemma badFrac_E1_lt : badFrac E1 < 1 / 16 := by
  let ι := PhaseId × Fin (specS d0) × Bool
  let P_ev : ι → Ω → Prop := fun ⟨π, c, bt⟩ ω =>
    ((witPB ω.2.1 ω.2.2 π c).filter (fun v => ω.1 v.1 = bt)).card ≤ 1
  have hE : ∀ ω : Ω, E1 ω → ∃ idx : ι, P_ev idx ω := by
    rintro ω ⟨π, c, bt, h⟩; exact ⟨(π, c, bt), h⟩
  have hι : Nat.card ι = P0 * (specS d0 * 2) := by
    change Nat.card (PhaseId × (Fin (specS d0) × Bool)) = _
    rw [Nat.card_prod, show Nat.card PhaseId = P0 from Nat.card_eq_fintype_card.trans card_PhaseId,
      Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hterm : ∀ idx : ι, badFrac (P_ev idx) ≤
      ((2 * (1 + specQ d0) : ℕ) : ℝ) / (2 : ℝ) ^ specQ d0 := by
    rintro ⟨π, c, bt⟩
    have hswap := badFrac_congr_equiv (Equiv.prodComm TypeChoice (PermChoice × BijChoice))
      (P_ev (π, c, bt))
      (fun p : (PermChoice × BijChoice) × TypeChoice =>
        ((witBlocks π ((p.1.1 π π.1.1).symm c)).filter (fun b => p.2 b = bt)).card ≤ 1)
      (fun ω => by
        change ((witPB ω.2.1 ω.2.2 π c).filter (fun v => ω.1 v.1 = bt)).card ≤ 1 ↔
          ((witBlocks π ((ω.2.1 π π.1.1).symm c)).filter (fun b => ω.1 b = bt)).card ≤ 1
        rw [witPB_types_iff])
    rw [hswap]
    refine badFrac_prod_le (fun (q : PermChoice × BijChoice) (tp : TypeChoice) =>
      ((witBlocks π ((q.1 π π.1.1).symm c)).filter (fun b => tp b = bt)).card ≤ 1) fun ⟨perm, _⟩ => ?_
    have hScard : (witBlocks π ((perm π π.1.1).symm c)).card = specQ d0 := witBlocks_card π _
    have hS1 : 1 ≤ (witBlocks π ((perm π π.1.1).symm c)).card := by rw [hScard]; simp [specQ, d0]
    simpa only [hScard] using badFrac_filter_bits_le_one (witBlocks π ((perm π π.1.1).symm c)) hS1 bt
  have h1 : badFrac E1 ≤ (Nat.card ι : ℝ) * (((2 * (1 + specQ d0) : ℕ) : ℝ) / (2 : ℝ) ^ specQ d0) :=
    (badFrac_mono hE).trans (badFrac_union_univ_le P_ev hterm)
  have hnum : (Nat.card ι : ℝ) * (((2 * (1 + specQ d0) : ℕ) : ℝ) / (2 : ℝ) ^ specQ d0) < 1 / 16 := by
    have ⟨_, _, hs, _, _, hP, _, _, _, _, _⟩ := param_bounds
    have hQ : specQ d0 = 480 := by decide
    have hnat : 16 * (P0 * (specS d0 * 2) * (2 * (1 + specQ d0))) < 2 ^ specQ d0 := by
      rw [hQ]
      calc 16 * (P0 * (specS d0 * 2) * (2 * (1 + 480)))
          < 16 * (2 ^ 72 * (2 ^ 155 * 2) * (2 * (1 + 480))) := by
              have h1' : P0 * (specS d0 * 2) < 2 ^ 72 * (2 ^ 155 * 2) :=
                Nat.mul_lt_mul_of_lt_of_lt hP (Nat.mul_lt_mul_of_pos_right hs (by decide))
              have h2' := Nat.mul_lt_mul_of_pos_right h1' (by decide : 0 < 2 * (1 + 480))
              exact Nat.mul_lt_mul_of_pos_left h2' (by decide : 0 < 16)
        _ < 2 ^ 4 * (2 ^ 72 * (2 ^ 155 * 2 ^ 1) * 2 ^ 10) := by
              have h962 : 2 * (1 + 480) < 2 ^ 10 := by decide
              exact Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left h962 (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))))
                (by decide)
        _ = 2 ^ 242 := by simp only [← pow_add]
        _ < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
    rw [hι, mul_div_assoc', div_lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _) (by norm_num : (0 : ℝ) < 16)]
    calc ((P0 * (specS d0 * 2) : ℕ) : ℝ) * ((2 * (1 + specQ d0) : ℕ) : ℝ) * 16
        = ((16 * (P0 * (specS d0 * 2) * (2 * (1 + specQ d0))) : ℕ) : ℝ) := by
            simp only [Nat.cast_mul]; ring
      _ < ((2 ^ specQ d0 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      _ = 1 * (2 : ℝ) ^ specQ d0 := by rw [one_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact h1.trans_lt hnum

lemma badFrac_E2_lt : badFrac E2 < 1 / 16 := by
  classical
  have h1 : badFrac E2 ≤ (n0 * specS d0 * P0 : ℝ) * ((m0 * P0 : ℝ) / (2 * specP d0)) ^ 32 := by
    let ι := (PhaseId × Fin (specS d0) × FV0) × (Fin 32 → BlockId × PhaseId)
    let P_ev : ι → Ω → Prop :=
      fun ⟨⟨π, c, v⟩, f⟩ ω =>
        Function.Injective (Prod.fst ∘ f) ∧
        (∀ i : Fin 32, (f i).1 ≠ v.1) ∧
        (∀ i : Fin 32, (f i).2 ≠ π) ∧
        ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB ω.2.1 ω.2.2 π w = some c ∧
          ∃ c' : Fin (specS d0), binOfPB ω.2.1 ω.2.2 (f i).2 w = some c' ∧ binOfPB ω.2.1 ω.2.2 (f i).2 v = some c'
    have hE2_cov : ∀ ω : Ω, E2 ω → ∃ idx : ι, P_ev idx ω := by
      rintro ω ⟨π, c, v, B, hBcard, hvB, hB⟩
      let eB : Fin 32 ≃ B := (Equiv.cast (congrArg Fin hBcard.symm)).trans B.equivFin.symm
      have hch : ∀ i : Fin 32, ∃ π' : PhaseId, π' ≠ π ∧ ∃ w : FV0, w.1 = (eB i).1 ∧
          binOfPB ω.2.1 ω.2.2 π w = some c ∧ ∃ c' : Fin (specS d0),
            binOfPB ω.2.1 ω.2.2 π' w = some c' ∧ binOfPB ω.2.1 ω.2.2 π' v = some c' := fun i => by
        rcases hB (eB i).1 (eB i).2 with ⟨w, hw1, hcw, π', hπ', c', h1, h2⟩
        exact ⟨π', hπ', w, hw1, hcw, c', h1, h2⟩
      choose φ hφ using hch
      refine ⟨((π, c, v), fun i => ((eB i).1, φ i)), ?_, ?_, ?_, fun i => (hφ i).2⟩
      · intro i j hij; exact eB.injective (Subtype.ext hij)
      · intro i heq; exact hvB (heq ▸ (eB i).2)
      · intro i; exact (hφ i).1
    have hterm : ∀ idx : ι, badFrac (P_ev idx) ≤ ((1 : ℝ) / (2 * specP d0 : ℝ)) ^ 32 := by
      rintro ⟨⟨π, c, v⟩, f⟩
      by_cases hok : Function.Injective (Prod.fst ∘ f) ∧ (∀ i, (f i).1 ≠ v.1) ∧ (∀ i, (f i).2 ≠ π)
      · rcases hok with ⟨hinj, hnev, hneπ⟩
        -- Swap Ω to expose perm, bij π, and bij π' v.1 first; remaining (π', b) are fresh!
        let Keep := fun q : PhaseId × BlockId => q.1 = π ∨ q.2 = v.1
        let Ω₁ := PermChoice × (∀ q : {q : PhaseId × BlockId // Keep q}, Equiv.Perm (Fin (basePal q.1.1 q.1.2).card))
        let Ω₂ := ∀ q : {q : PhaseId × BlockId // ¬ Keep q}, Equiv.Perm (Fin (basePal q.1.1 q.1.2).card)
        letI : Fintype {q : PhaseId × BlockId // Keep q} := Fintype.ofFinite _
        letI : Fintype {q : PhaseId × BlockId // ¬ Keep q} := Fintype.ofFinite _
        letI : Fintype Ω₁ := @instFintypeProd PermChoice (∀ q : {q : PhaseId × BlockId // Keep q}, Equiv.Perm (Fin (basePal q.1.1 q.1.2).card)) _ Pi.instFintype
        letI : Fintype Ω₂ := Pi.instFintype
        haveI : Nonempty Ω₁ := ⟨(fun _ _ => Equiv.refl _, fun _ => Equiv.refl _)⟩
        let eBij : BijChoice ≃ (∀ q : {q // Keep q}, Equiv.Perm (Fin (basePal q.1.1 q.1.2).card)) × Ω₂ := {
          toFun := fun bij => (fun q => bij q.1.1 q.1.2, fun q => bij q.1.1 q.1.2)
          invFun := fun p π' b =>
            if h : Keep (π', b) then p.1 ⟨(π', b), h⟩ else p.2 ⟨(π', b), h⟩
          left_inv := fun bij => by funext π' b; by_cases h : Keep (π', b) <;> simp [h]
          right_inv := fun ⟨p1, p2⟩ => Prod.ext (by funext ⟨⟨_, _⟩, h⟩; simp [h]) (by funext ⟨⟨_, _⟩, h⟩; simp [h])
        }
        let eΩ : (PermChoice × BijChoice) ≃ Ω₁ × Ω₂ := {
          toFun := fun p => ((p.1, (eBij p.2).1), (eBij p.2).2)
          invFun := fun p => (p.1.1, eBij.symm (p.1.2, p.2))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
        }
        have hdrop_tp : badFrac (P_ev ((π, c, v), f)) ≤
            badFrac (fun p : Ω₁ × Ω₂ =>
              let bij := eBij.symm (p.1.2, p.2)
              ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB p.1.1 bij π w = some c ∧
                ∃ c' : Fin (specS d0), binOfPB p.1.1 bij (f i).2 w = some c' ∧ binOfPB p.1.1 bij (f i).2 v = some c') := by
          have hcard_eq : badFrac (fun ω : Ω =>
              ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB ω.2.1 ω.2.2 π w = some c ∧
                ∃ c' : Fin (specS d0), binOfPB ω.2.1 ω.2.2 (f i).2 w = some c' ∧ binOfPB ω.2.1 ω.2.2 (f i).2 v = some c') =
              badFrac (fun p : Ω₁ × Ω₂ =>
                let bij := eBij.symm (p.1.2, p.2)
                ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB p.1.1 bij π w = some c ∧
                  ∃ c' : Fin (specS d0), binOfPB p.1.1 bij (f i).2 w = some c' ∧ binOfPB p.1.1 bij (f i).2 v = some c') := by
            rw [badFrac_drop_fst (α := TypeChoice) (Q := fun q : PermChoice × BijChoice =>
              ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB q.1 q.2 π w = some c ∧
                ∃ c' : Fin (specS d0), binOfPB q.1 q.2 (f i).2 w = some c' ∧ binOfPB q.1 q.2 (f i).2 v = some c')]
            exact badFrac_congr_equiv eΩ _ _ (fun ⟨p1, p2⟩ => by simp [eΩ])
          exact (badFrac_mono fun _ h => h.2.2.2).trans_eq hcard_eq
        refine hdrop_tp.trans (badFrac_prod_le
          (fun (p1 : Ω₁) (p2 : Ω₂) =>
            let bij := eBij.symm (p1.2, p2)
            ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB p1.1 bij π w = some c ∧
              ∃ c' : Fin (specS d0), binOfPB p1.1 bij (f i).2 w = some c' ∧ binOfPB p1.1 bij (f i).2 v = some c')
          fun ⟨perm, bij1⟩ => ?_)
        -- For fixed perm, bij1, each i determines w_i (from π) and c'_i (from v.1)
        let qOf : Fin 32 → {q : PhaseId × BlockId // ¬ Keep q} := fun i =>
          ⟨((f i).2, (f i).1), fun hk => hk.elim (hneπ i) (hnev i)⟩
        have hqinj : Function.Injective qOf := fun i j h =>
          hinj (congrArg (fun x => x.1.2) h)
        let S : Finset {q : PhaseId × BlockId // ¬ Keep q} := Finset.univ.image qOf
        have hScard : S.card = 32 := by rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
        let ev_i : ∀ i : Fin 32, Equiv.Perm (Fin (basePal (f i).2 (f i).1).card) → Prop := fun i σ =>
          ∃ w : FV0, w.1 = (f i).1 ∧
            (∃ h : w.2 ∈ ordFinset π w.1, perm π w.1.1 (palEquiv π w.1 (bij1 ⟨(π, w.1), Or.inl rfl⟩ (ordEquiv π w.1 ⟨w.2, h⟩))).1 = c) ∧
            ∃ c' : Fin (specS d0),
              (∃ hv : v.2 ∈ ordFinset (f i).2 v.1, perm (f i).2 v.1.1 (palEquiv (f i).2 v.1 (bij1 ⟨((f i).2, v.1), Or.inr rfl⟩ (ordEquiv (f i).2 v.1 ⟨v.2, hv⟩))).1 = c') ∧
              (∃ hw : w.2 ∈ ordFinset (f i).2 (f i).1, perm (f i).2 (f i).1.1 (palEquiv (f i).2 (f i).1 (σ (ordEquiv (f i).2 (f i).1 ⟨w.2, hw⟩))).1 = c')
        have hev_le : ∀ i : Fin 32, badFrac (ev_i i) ≤ (1 : ℝ) / (2 * specP d0 : ℝ) := fun i => by
          by_cases hw_ex : ∃ w : BlockV d0, ∃ h : w ∈ ordFinset π (f i).1,
              perm π (f i).1.1 (palEquiv π (f i).1 (bij1 ⟨(π, (f i).1), Or.inl rfl⟩ (ordEquiv π (f i).1 ⟨w, h⟩))).1 = c
          · rcases hw_ex with ⟨w₀, hw₀, hcw₀⟩
            by_cases hc_ex : ∃ hv : v.2 ∈ ordFinset (f i).2 v.1, True
            · rcases hc_ex with ⟨hv₀, _⟩
              let c'₀ := perm (f i).2 v.1.1 (palEquiv (f i).2 v.1 (bij1 ⟨((f i).2, v.1), Or.inr rfl⟩ (ordEquiv (f i).2 v.1 ⟨v.2, hv₀⟩))).1
              have hsub : ∀ σ, ev_i i σ → ∃ hw : w₀ ∈ ordFinset (f i).2 (f i).1,
                  perm (f i).2 (f i).1.1 (palEquiv (f i).2 (f i).1 (σ (ordEquiv (f i).2 (f i).1 ⟨w₀, hw⟩))).1 = c'₀ := by
                rintro σ ⟨⟨bw, vw⟩, hbw, ⟨h1, hc1⟩, c', ⟨_, hcv⟩, ⟨h2, hc2⟩⟩
                dsimp at hbw; subst hbw
                have heqw : vw = w₀ := by
                  have := (ordEquiv π (f i).1).injective ((bij1 ⟨(π, (f i).1), Or.inl rfl⟩).injective
                    ((palEquiv π (f i).1).injective (Subtype.ext ((perm π (f i).1.1).injective (hc1.trans hcw₀.symm)))))
                  exact congrArg Subtype.val this
                subst heqw; exact ⟨h2, hc2.trans hcv.symm⟩
              exact (badFrac_mono hsub).trans (badFrac_bij_hit perm (f i).2 (f i).1 w₀ c'₀)
            · rw [badFrac_false_eq_zero _ fun _ ⟨_, _, _, _, ⟨hv, _⟩, _⟩ => hc_ex ⟨hv, trivial⟩]
              exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          · rw [badFrac_false_eq_zero _ fun _ ⟨⟨bw, vw⟩, hbw, ⟨h1, hc1⟩, _⟩ => by
                dsimp at hbw; subst hbw; exact hw_ex ⟨vw, h1, hc1⟩]
            exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        let P_q : ∀ q : {q : PhaseId × BlockId // ¬ Keep q}, Equiv.Perm (Fin (basePal q.1.1 q.1.2).card) → Prop :=
          fun q σ => ∀ i : Fin 32, qOf i = q → ∀ σ', HEq σ' σ → ev_i i σ'
        have hmono_pi : badFrac (fun bij2 : Ω₂ =>
              let bij := eBij.symm (bij1, bij2)
              ∀ i : Fin 32, ∃ w : FV0, w.1 = (f i).1 ∧ binOfPB perm bij π w = some c ∧
                ∃ c' : Fin (specS d0), binOfPB perm bij (f i).2 w = some c' ∧ binOfPB perm bij (f i).2 v = some c') ≤
            badFrac (fun bij2 : Ω₂ => ∀ q ∈ S, P_q q (bij2 q)) := by
          refine badFrac_mono fun bij2 h q hq j hj σ' hσ' => ?_
          subst hj
          have heqσ : σ' = bij2 (qOf j) := eq_of_heq hσ'
          subst heqσ
          rcases h j with ⟨⟨bw, vw⟩, hbw, hcw, c', hc1, hc2⟩
          dsimp at hbw; subst hbw
          simp only [binOfPB] at hcw hc1 hc2
          split_ifs at hcw hc1 hc2 with h1 h2 h3
          have hb_π : eBij.symm (bij1, bij2) π (f j).1 = bij1 ⟨(π, (f j).1), Or.inl rfl⟩ := by
            simp [eBij, Keep]
          have hb_v : eBij.symm (bij1, bij2) (f j).2 v.1 = bij1 ⟨((f j).2, v.1), Or.inr rfl⟩ := by
            simp [eBij, Keep]
          have hb_w : eBij.symm (bij1, bij2) (f j).2 (f j).1 = bij2 (qOf j) := by
            simp [eBij, qOf, Keep, hneπ j, hnev j]
          exact ⟨((f j).1, vw), rfl, ⟨h1, by simpa [hb_π] using Option.some.inj hcw⟩,
            c', ⟨h3, by simpa [hb_v] using Option.some.inj hc2⟩,
            ⟨h2, by simpa [hb_w] using Option.some.inj hc1⟩⟩
        have hPq_le : ∀ q ∈ S, badFrac (P_q q) ≤ (1 : ℝ) / (2 * specP d0 : ℝ) := fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
          exact (badFrac_mono (fun σ hσ => hσ i rfl σ HEq.rfl)).trans (hev_le i)
        calc badFrac _ ≤ badFrac (fun bij2 : Ω₂ => ∀ q ∈ S, P_q q (bij2 q)) := hmono_pi
          _ ≤ ∏ _q ∈ S, (1 : ℝ) / (2 * specP d0 : ℝ) :=
              badFrac_pi_indep_le S P_q (fun _ _ => div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hPq_le
          _ = ((1 : ℝ) / (2 * specP d0 : ℝ)) ^ 32 := by rw [Finset.prod_const, hScard]
      · rw [badFrac_false_eq_zero _ fun _ h => hok ⟨h.1, h.2.1, h.2.2.1⟩]
        exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) _
    have hι : Nat.card ι = (P0 * (specS d0 * n0)) * (m0 * P0) ^ 32 := by
      have hP_nc : Nat.card PhaseId = P0 := Nat.card_eq_fintype_card.trans card_PhaseId
      have hB_nc : Nat.card BlockId = m0 := Nat.card_eq_fintype_card.trans card_BlockId
      have hF_nc : Nat.card FV0 = n0 := Nat.card_eq_fintype_card.trans card_FV0
      change Nat.card ((PhaseId × (Fin (specS d0) × FV0)) × (Fin 32 → BlockId × PhaseId)) = _
      rw [Nat.card_prod]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [Nat.card_prod, hP_nc, Nat.card_prod, Nat.card_fin, hF_nc]
      · rw [natCard_fun_eq, Nat.card_prod, hB_nc, hP_nc, Nat.card_fin]
    calc badFrac E2
        ≤ (Nat.card ι : ℝ) * ((1 : ℝ) / (2 * specP d0 : ℝ)) ^ 32 :=
          (badFrac_mono hE2_cov).trans (badFrac_union_univ_le P_ev hterm)
      _ = (n0 * specS d0 * P0 : ℝ) * ((m0 * P0 : ℝ) / (2 * specP d0)) ^ 32 := by
          rw [hι]
          simp only [Nat.cast_mul, Nat.cast_pow]
          rw [mul_assoc, ← mul_pow, one_div, inv_eq_one_div, mul_one_div]
          ring
  exact h1.trans_lt appendixA_bounds.2.1

lemma badFrac_drop_tp {Q : (PermChoice × BijChoice) → Prop} :
    badFrac (fun ω : Ω => Q ω.2) = badFrac Q :=
  badFrac_drop_fst Q

lemma badFrac_prod_and_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (A : Ω₁ → Prop) (B : Ω₁ → Ω₂ → Prop) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ ω₁ : Ω₁, A ω₁ → badFrac (B ω₁) ≤ r) :
    badFrac (fun p : Ω₁ × Ω₂ => A p.1 ∧ B p.1 p.2) ≤ badFrac A * r := by
  by_cases h1 : Fintype.card Ω₁ = 0
  · simp [badFrac, h1]
  by_cases h2 : Fintype.card Ω₂ = 0
  · rw [badFrac_eq_natCard_subtype, Fintype.card_prod, h2, mul_zero, Nat.cast_zero, div_zero]
    exact mul_nonneg (by rw [badFrac_eq_natCard_subtype]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr
  have hpos1 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
  have hpos2 : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
  rw [badFrac_eq_natCard_subtype, badFrac_eq_natCard_subtype, Fintype.card_prod, Nat.cast_mul]
  haveI : Fintype {ω₁ : Ω₁ // A ω₁} := Fintype.ofFinite _
  haveI : ∀ x : {ω₁ : Ω₁ // A ω₁}, Fintype {ω₂ : Ω₂ // B x.1 ω₂} := fun _ => Fintype.ofFinite _
  have hsum : Nat.card {p : Ω₁ × Ω₂ // A p.1 ∧ B p.1 p.2} =
      ∑ x : {ω₁ : Ω₁ // A ω₁}, Nat.card {ω₂ : Ω₂ // B x.1 ω₂} := by
    calc Nat.card {p : Ω₁ × Ω₂ // A p.1 ∧ B p.1 p.2}
        = Nat.card (Σ x : {ω₁ : Ω₁ // A ω₁}, {ω₂ : Ω₂ // B x.1 ω₂}) :=
            Nat.card_congr
              { toFun := fun ⟨⟨a, b⟩, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
                invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(a, b), ha, hb⟩
                left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
                right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      _ = Fintype.card (Σ x : {ω₁ : Ω₁ // A ω₁}, {ω₂ : Ω₂ // B x.1 ω₂}) := Nat.card_eq_fintype_card
      _ = ∑ x : {ω₁ : Ω₁ // A ω₁}, Fintype.card {ω₂ : Ω₂ // B x.1 ω₂} := Fintype.card_sigma
      _ = ∑ x : {ω₁ : Ω₁ // A ω₁}, Nat.card {ω₂ : Ω₂ // B x.1 ω₂} :=
          Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm
  have hle : (Nat.card {p : Ω₁ × Ω₂ // A p.1 ∧ B p.1 p.2} : ℝ) ≤
      (Nat.card {ω₁ : Ω₁ // A ω₁} : ℝ) * (r * (Fintype.card Ω₂ : ℝ)) := by
    rw [hsum, Nat.cast_sum]
    calc ∑ x : {ω₁ : Ω₁ // A ω₁}, (Nat.card {ω₂ : Ω₂ // B x.1 ω₂} : ℝ)
        ≤ ∑ _x : {ω₁ : Ω₁ // A ω₁}, r * (Fintype.card Ω₂ : ℝ) :=
          Finset.sum_le_sum fun x _ => (div_le_iff₀ hpos2).mp (by
            simpa only [badFrac_eq_natCard_subtype] using hB x.1 x.2)
      _ = (Fintype.card {ω₁ : Ω₁ // A ω₁} : ℝ) * (r * (Fintype.card Ω₂ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.card {ω₁ : Ω₁ // A ω₁} : ℝ) * (r * (Fintype.card Ω₂ : ℝ)) := by
          rw [Nat.card_eq_fintype_card]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
  have := mul_le_mul_of_nonneg_right hle hpos1.le
  linarith

lemma badFrac_E3_prefix (perm : PermChoice) (v : Fin 200 → FV0)
    (hinj : Function.Injective (fun i => (v i).1))
    (φ : ∀ i : Fin 200, Fin (reqPh i.1) → PhaseId)
    (hφinj : ∀ i : Fin 200, Function.Injective (φ i)) :
    ∀ k : ℕ, k ≤ 200 →
      badFrac (fun bij : BijChoice =>
        ∀ i : Fin 200, i.1 < k → ∀ l : Fin (reqPh i.1),
          ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm bij (φ i l) (v j) (v i)) ≤
      ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ (∑ i : Fin 200, if i.1 < k then reqPh i.1 else 0) := by
  classical
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, pow_zero]
    haveI : Nonempty BijChoice := ⟨fun _ _ => Equiv.refl _⟩
    exact le_of_eq (by
      calc badFrac (fun _ : BijChoice => ∀ i : Fin 200, False → ∀ l : Fin (reqPh i.1), _)
          = badFrac (fun _ : BijChoice => True) := by
              congr 1; funext _; exact propext ⟨fun _ => trivial, fun _ _ h => h.elim⟩
        _ = 1 := badFrac_true_eq_one)
  | succ k ih =>
    let ik : Fin 200 := ⟨k, hk⟩
    let Keep := fun b : BlockId => ∃ j : Fin 200, j.1 < k ∧ (v j).1 = b
    let Ω₁ := ∀ (π : PhaseId) (b : {b : BlockId // Keep b}), Equiv.Perm (Fin (basePal π b.1).card)
    let Ω₂ := ∀ (π : PhaseId) (b : {b : BlockId // ¬ Keep b}), Equiv.Perm (Fin (basePal π b.1).card)
    letI : Fintype Ω₁ := @Pi.instFintype _ _ _ _ fun _ => Pi.instFintype
    letI : Fintype Ω₂ := @Pi.instFintype _ _ _ _ fun _ => Pi.instFintype
    let eBij : BijChoice ≃ Ω₁ × Ω₂ := {
      toFun := fun bij => (fun π b => bij π b.1, fun π b => bij π b.1)
      invFun := fun p π b => if h : Keep b then p.1 π ⟨b, h⟩ else p.2 π ⟨b, h⟩
      left_inv := fun bij => by funext π b; by_cases h : Keep b <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ => Prod.ext (by funext π ⟨b, h⟩; simp [h]) (by funext π ⟨b, h⟩; simp [h])
    }
    have hnot_keep : ¬ Keep (v ik).1 := fun ⟨j, hjk, hve⟩ => by
      have : j.1 = k := congrArg Fin.val (hinj hve); omega
    let mkB1 : Ω₁ → BijChoice := fun b1 => eBij.symm (b1, fun _ _ => Equiv.refl _)
    let EvA : Ω₁ → Prop := fun b1 =>
      ∀ i : Fin 200, i.1 < k → ∀ l : Fin (reqPh i.1),
        ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm (mkB1 b1) (φ i l) (v j) (v i)
    let EvB : Ω₁ → Ω₂ → Prop := fun b1 b2 =>
      ∀ l : Fin (reqPh ik.1),
        ∃ j : Fin 200, j.1 < k ∧ sharesBin perm (eBij.symm (b1, b2)) (φ ik l) (v j) (v ik)
    have hbin_keep : ∀ (b1 : Ω₁) (b2 : Ω₂) (π : PhaseId) (j : Fin 200), j.1 < k →
        binOfPB perm (eBij.symm (b1, b2)) π (v j) = binOfPB perm (mkB1 b1) π (v j) := by
      intro b1 b2 π j hjk
      have hk' : Keep (v j).1 := ⟨j, hjk, rfl⟩
      simp only [binOfPB, mkB1, eBij, Equiv.coe_fn_symm_mk, dif_pos hk']
    have hstep1 : badFrac (fun bij : BijChoice =>
          ∀ i : Fin 200, i.1 < k + 1 → ∀ l : Fin (reqPh i.1),
            ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm bij (φ i l) (v j) (v i)) ≤
        badFrac (fun p : Ω₁ × Ω₂ => EvA p.1 ∧ EvB p.1 p.2) := by
      have hcard : badFrac (fun bij : BijChoice =>
            ∀ i : Fin 200, i.1 < k + 1 → ∀ l : Fin (reqPh i.1),
              ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm bij (φ i l) (v j) (v i)) =
          badFrac (fun p : Ω₁ × Ω₂ =>
            ∀ i : Fin 200, i.1 < k + 1 → ∀ l : Fin (reqPh i.1),
              ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm (eBij.symm p) (φ i l) (v j) (v i)) := by
        exact badFrac_congr_equiv eBij _ _ (fun bij => by simp)
      rw [hcard]
      refine badFrac_mono
        (P := fun p : Ω₁ × Ω₂ =>
          ∀ i : Fin 200, i.1 < k + 1 → ∀ l : Fin (reqPh i.1),
            ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm (eBij.symm p) (φ i l) (v j) (v i))
        (Q := fun p : Ω₁ × Ω₂ => EvA p.1 ∧ EvB p.1 p.2)
        fun p h => ?_
      rcases p with ⟨b1, b2⟩
      refine ⟨fun i hi l => ?_, fun l => h ik (by change k < k + 1; omega) l⟩
      rcases h i (by omega) l with ⟨j, hji, c, h1, h2⟩
      exact ⟨j, hji, c, by rwa [← hbin_keep b1 b2 (φ i l) j (by omega)],
        by rwa [← hbin_keep b1 b2 (φ i l) i hi]⟩
    have hEvA_le : badFrac EvA ≤ ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ (∑ i : Fin 200, if i.1 < k then reqPh i.1 else 0) := by
      have hcard : badFrac EvA = badFrac (fun bij : BijChoice =>
          ∀ i : Fin 200, i.1 < k → ∀ l : Fin (reqPh i.1),
            ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm bij (φ i l) (v j) (v i)) := by
        haveI : Nonempty Ω₂ := ⟨fun _ _ => Equiv.refl _⟩
        rw [← badFrac_drop_snd (β := Ω₂)]
        refine badFrac_congr_equiv eBij.symm _ _ fun ⟨b1, b2⟩ => ?_
        constructor
        · intro h i hi l
          rcases h i hi l with ⟨j, hji, c, h1, h2⟩
          exact ⟨j, hji, c, by rwa [hbin_keep b1 b2 _ j (by omega)], by rwa [hbin_keep b1 b2 _ i hi]⟩
        · intro h i hi l
          rcases h i hi l with ⟨j, hji, c, h1, h2⟩
          exact ⟨j, hji, c, by rwa [← hbin_keep b1 b2 _ j (by omega)], by rwa [← hbin_keep b1 b2 _ i hi]⟩
      rw [hcard]; exact ih (by omega)
    have hEvB_le : ∀ b1 : Ω₁, badFrac (EvB b1) ≤ ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ reqPh ik.1 := fun b1 => by
      let Tof : Fin (reqPh ik.1) → Finset (Fin (specS d0)) := fun l =>
        (Finset.univ.filter (fun j : Fin 200 => j.1 < k)).biUnion fun j =>
          match binOfPB perm (mkB1 b1) (φ ik l) (v j) with
          | some c => {c}
          | none => ∅
      have hTcard : ∀ l, (Tof l).card ≤ 200 := fun l =>
        (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum (g := fun _ : Fin 200 => (1 : ℕ)) fun j _ => by
            cases binOfPB perm (mkB1 b1) (φ ik l) (v j) <;> simp)).trans
          (by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 200))
      -- Flatten Ω₂ into independent factors indexed by PhaseId × {b // ¬ Keep b}
      let Ω₂' := ∀ q : PhaseId × {b : BlockId // ¬ Keep b}, Equiv.Perm (Fin (basePal q.1 q.2.1).card)
      letI : Fintype Ω₂' := Pi.instFintype
      let eF : Ω₂ ≃ Ω₂' := {
        toFun := fun b2 q => b2 q.1 q.2
        invFun := fun f π b => f (π, b)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      let qOf : Fin (reqPh ik.1) → PhaseId × {b : BlockId // ¬ Keep b} := fun l =>
        (φ ik l, ⟨(v ik).1, hnot_keep⟩)
      have hqinj : Function.Injective qOf := fun l1 l2 h => hφinj ik (congrArg Prod.fst h)
      let S := Finset.univ.image qOf
      have hScard : S.card = reqPh ik.1 := by rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
      let Pq : ∀ q : PhaseId × {b : BlockId // ¬ Keep b}, Equiv.Perm (Fin (basePal q.1 q.2.1).card) → Prop :=
        fun q σ => ∀ l : Fin (reqPh ik.1), (hl : qOf l = q) →
          ∃ c ∈ Tof l, ∃ hv : (v ik).2 ∈ ordFinset (φ ik l) (v ik).1,
            perm (φ ik l) (v ik).1.1 (palEquiv (φ ik l) (v ik).1
              ((cast (congrArg (fun x : PhaseId × {b : BlockId // ¬ Keep b} =>
                Equiv.Perm (Fin (basePal x.1 x.2.1).card)) hl.symm) σ)
                (ordEquiv (φ ik l) (v ik).1 ⟨(v ik).2, hv⟩))).1 = c
      have hcard_eq : badFrac (EvB b1) ≤ badFrac (fun f : Ω₂' => ∀ q ∈ S, Pq q (f q)) := by
        have hc : badFrac (EvB b1) = badFrac (fun f : Ω₂' => EvB b1 (eF.symm f)) :=
          badFrac_congr_equiv eF _ _ (fun _ => Iff.rfl)
        rw [hc]
        refine badFrac_mono fun f hf q hq l hl => ?_
        subst hl
        rcases hf l with ⟨j, hjk, c, hjc, hic⟩
        rw [hbin_keep b1 (eF.symm f) (φ ik l) j hjk] at hjc
        have hcT : c ∈ Tof l := Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, by rw [hjc]; simp⟩
        simp only [binOfPB] at hic; split_ifs at hic with hv
        have hbx : eBij.symm (b1, eF.symm f) (φ ik l) (v ik).1 = f (qOf l) := by
          simp [eBij, eF, qOf, hnot_keep]
        exact ⟨c, hcT, hv, by simpa [hbx] using Option.some.inj hic⟩
      have hPq_le : ∀ q ∈ S, badFrac (Pq q) ≤ (200 : ℝ) / (2 * specP d0 : ℝ) := fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨l, _, rfl⟩
        refine (badFrac_mono fun σ hσ => hσ l rfl).trans ?_
        exact (badFrac_bij_hit_set perm (φ ik l) (v ik).1 (v ik).2 (Tof l)).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hTcard l) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      exact hcard_eq.trans ((badFrac_pi_indep_le S Pq
        (fun _ _ => div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hPq_le).trans_eq
        (by rw [Finset.prod_const, hScard]))
    have hsum_eq : (∑ i : Fin 200, if i.1 < k + 1 then reqPh i.1 else 0) =
        (∑ i : Fin 200, if i.1 < k then reqPh i.1 else 0) + reqPh ik.1 := by
      have : ∀ i : Fin 200, (if i.1 < k + 1 then reqPh i.1 else 0) =
          (if i.1 < k then reqPh i.1 else 0) + (if i = ik then reqPh ik.1 else 0) := fun i => by
        by_cases h1 : i.1 < k
        · have hne : i ≠ ik := fun h => by have := congrArg Fin.val h; change i.1 = k at this; omega
          simp [h1, hne, show i.1 < k + 1 by omega]
        · by_cases h2 : i = ik
          · subst h2; simp [ik]
          · have : ¬ i.1 < k + 1 := fun h => h2 (Fin.ext (by simp [ik]; omega))
            simp [h1, h2, this]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc badFrac _ ≤ badFrac (fun p : Ω₁ × Ω₂ => EvA p.1 ∧ EvB p.1 p.2) := hstep1
      _ ≤ badFrac EvA * ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ reqPh ik.1 :=
          badFrac_prod_and_le EvA EvB
            (pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) _)
            fun b1 _ => hEvB_le b1
      _ ≤ ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ (∑ i : Fin 200, if i.1 < k then reqPh i.1 else 0) *
          ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ reqPh ik.1 :=
          mul_le_mul_of_nonneg_right hEvA_le
            (pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) _)
      _ = _ := by rw [← pow_add, hsum_eq]

lemma badFrac_E3_lt : badFrac E3 < 1 / 16 := by
  classical
  have hPpos : (0 : ℝ) < specP d0 := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hr_le1 : (200 * P0 : ℝ) / (2 * specP d0 : ℝ) ≤ 1 := by
    rw [div_le_one (mul_pos (by norm_num) hPpos)]
    have ⟨hpl, _, _, _, _, hP, _, _, _, _, _⟩ := param_bounds
    have hN : 200 * P0 ≤ 2 * specP d0 :=
      (Nat.mul_le_mul_left 200 hP.le).trans
        ((by norm_num : 200 * 2 ^ 72 ≤ 2 * 2 ^ 150).trans (Nat.mul_le_mul_left 2 hpl.le))
    exact_mod_cast hN
  let Φ := ∀ i : Fin 200, Fin (reqPh i.1) → PhaseId
  let ι := (Fin 200 → FV0) × Φ
  let P_ev : ι → Ω → Prop := fun ⟨v, φ⟩ ω =>
    Function.Injective (fun i => (v i).1) ∧
    (∀ i, Function.Injective (φ i)) ∧
    ∀ i : Fin 200, ∀ l : Fin (reqPh i.1), ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin ω.2.1 ω.2.2 (φ i l) (v j) (v i)
  have hcov : ∀ ω : Ω, E3 ω → ∃ idx : ι, P_ev idx ω := by
    rintro ω ⟨v, hinj, hT⟩
    have hch : ∀ i : Fin 200, ∃ f : Fin (reqPh i.1) → PhaseId, Function.Injective f ∧
        ∀ l, ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin ω.2.1 ω.2.2 (f l) (v j) (v i) := fun i => by
      rcases hT i with ⟨T, hTc, hTm⟩
      let eT : Fin (reqPh i.1) ≃ T := (Equiv.cast (congrArg Fin hTc.symm)).trans T.equivFin.symm
      exact ⟨fun l => (eT l).1, fun a b h => eT.injective (Subtype.ext h), fun l => hTm (eT l).1 (eT l).2⟩
    choose φ hφ using hch
    exact ⟨(v, φ), hinj, fun i => (hφ i).1, fun i => (hφ i).2⟩
  have hterm : ∀ idx : ι, badFrac (P_ev idx) ≤
      ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ (∑ i : Fin 200, reqPh i.1) := by
    rintro ⟨v, φ⟩
    by_cases hok : Function.Injective (fun i => (v i).1) ∧ (∀ i, Function.Injective (φ i))
    · refine (badFrac_mono fun ω h => h.2.2).trans ?_
      rw [badFrac_drop_tp (Q := fun q : PermChoice × BijChoice =>
        ∀ i : Fin 200, ∀ l : Fin (reqPh i.1), ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin q.1 q.2 (φ i l) (v j) (v i))]
      refine badFrac_prod_le (fun (perm : PermChoice) (bij : BijChoice) =>
        ∀ i : Fin 200, ∀ l : Fin (reqPh i.1), ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm bij (φ i l) (v j) (v i))
        fun perm => ?_
      simpa using badFrac_E3_prefix perm v hok.1 φ hok.2 200 le_rfl
    · rw [badFrac_false_eq_zero _ fun _ h => hok ⟨h.1, h.2.1⟩]
      exact pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) _
  have hι : Nat.card ι = n0 ^ 200 * P0 ^ (∑ i : Fin 200, reqPh i.1) := by
    change Nat.card ((Fin 200 → FV0) × Φ) = _
    rw [Nat.card_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [natCard_fun_eq, show Nat.card FV0 = n0 from Nat.card_eq_fintype_card.trans card_FV0, Nat.card_fin]
    · change Nat.card (∀ i : Fin 200, Fin (reqPh i.1) → PhaseId) = _
      rw [Nat.card_pi]
      calc ∏ i : Fin 200, Nat.card (Fin (reqPh i.1) → PhaseId)
          = ∏ i : Fin 200, P0 ^ reqPh i.1 := Finset.prod_congr rfl fun i _ => by
              rw [natCard_fun_eq, show Nat.card PhaseId = P0 from Nat.card_eq_fintype_card.trans card_PhaseId, Nat.card_fin]
        _ = P0 ^ (∑ i : Fin 200, reqPh i.1) := Finset.prod_pow_eq_pow_sum _ _ _
  have h1 : badFrac E3 ≤ (n0 : ℝ) ^ 200 * ((200 * P0 : ℝ) / (2 * specP d0 : ℝ)) ^ 640 := by
    calc badFrac E3
        ≤ (Nat.card ι : ℝ) * ((200 : ℝ) / (2 * specP d0 : ℝ)) ^ (∑ i : Fin 200, reqPh i.1) :=
          (badFrac_mono hcov).trans (badFrac_union_univ_le P_ev hterm)
      _ = (n0 : ℝ) ^ 200 * ((200 * P0 : ℝ) / (2 * specP d0 : ℝ)) ^ (∑ i : Fin 200, reqPh i.1) := by
          rw [hι]; push_cast; rw [mul_assoc, ← mul_pow, mul_div_assoc]; ring
      _ ≤ (n0 : ℝ) ^ 200 * ((200 * P0 : ℝ) / (2 * specP d0 : ℝ)) ^ 640 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one
              (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) hPpos.le))
              hr_le1 sum_reqPh_ge)
            (pow_nonneg (Nat.cast_nonneg _) _)
  exact h1.trans_lt appendixA_bounds.2.2.1

end MainConstruction

end Mod_MainB

section Mod_MainC

open SimpleGraph Finset
open scoped Classical

section MainConstruction

private lemma specP_pos_nat : 0 < specP d0 := Nat.pow_pos (by decide)
private lemma specS_pos_nat : 0 < specS d0 := Nat.mul_pos (by decide) specP_pos_nat
private lemma specP_pos_real : (0 : ℝ) < specP d0 := Nat.cast_pos.mpr specP_pos_nat
private lemma specS_pos_real : (0 : ℝ) < specS d0 := Nat.cast_pos.mpr specS_pos_nat

private lemma mem_sdiff_univ_iff {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (x : α) :
    x ∈ Finset.univ \ s ↔ x ∉ s := by
  rw [Finset.mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma mem_filter_univ_iff {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : α) :
    x ∈ Finset.univ.filter p ↔ p x := by
  rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

noncomputable def repBlk (r : Fin M0) : BlockId := (r, Sum.inl (0, 0))

private lemma exists_ext_inj_aux {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (hST : S.card = T.card) (hle : Fintype.card α ≤ Fintype.card β)
    (e : S ≃ T) :
    ∃ g : α ↪ β, ∀ z : α, ∀ hz : z ∈ S, g z = (e ⟨z, hz⟩).1 := by
  let remV := Finset.univ \ S
  let remC := Finset.univ \ T
  have hcard : remV.card ≤ remC.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Finset.card_univ, hST]
    omega
  let eV := remV.equivFin
  let eC := remC.equivFin.symm
  let g : α → β := fun z =>
    if hz : z ∈ S then (e ⟨z, hz⟩).1
    else (eC (Fin.castLE hcard (eV ⟨z, (mem_sdiff_univ_iff S z).mpr hz⟩))).1
  have hinj : Function.Injective g := by
    intro u v huv; simp only [g] at huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [dif_pos hu, dif_pos hv] at huv
      exact congrArg Subtype.val (e.injective (Subtype.ext huv))
    · simp only [dif_pos hu, dif_neg hv] at huv
      have h1 := (e ⟨u, hu⟩).2
      have h2 := (mem_sdiff_univ_iff T _).mp (eC (Fin.castLE hcard (eV ⟨v, (mem_sdiff_univ_iff S v).mpr hv⟩))).2
      exact (h2 (huv ▸ h1)).elim
    · simp only [dif_neg hu, dif_pos hv] at huv
      have h1 := (e ⟨v, hv⟩).2
      have h2 := (mem_sdiff_univ_iff T _).mp (eC (Fin.castLE hcard (eV ⟨u, (mem_sdiff_univ_iff S u).mpr hu⟩))).2
      exact (h2 (huv.symm ▸ h1)).elim
    · simp only [dif_neg hu, dif_neg hv] at huv
      have h1 : (eV ⟨u, (mem_sdiff_univ_iff S u).mpr hu⟩).1 = (eV ⟨v, (mem_sdiff_univ_iff S v).mpr hv⟩).1 :=
        congrArg (Fin.val : Fin remC.card → ℕ) (eC.injective (Subtype.ext huv))
      exact congrArg Subtype.val (eV.injective (Fin.ext h1))
  exact ⟨⟨g, hinj⟩, fun z hz => by dsimp only [Function.Embedding.coeFn_mk, g]; rw [dif_pos hz]⟩

/-- Extend any injection `ordFinset π b → Fin s0` to an injection `BlockV d0 ↪ Fin s0`. -/
lemma exists_ext_inj_pal (_perm : PermChoice) (bij : BijChoice) (π : PhaseId) (r : Fin M0) :
    ∃ e : BlockV d0 ↪ Fin (specS d0),
      ∀ z : BlockV d0, ∀ hz : z ∈ ordFinset π (repBlk r),
        e z = (palEquiv π (repBlk r) (bij π (repBlk r) (ordEquiv π (repBlk r) ⟨z, hz⟩))).1 := by
  let b := repBlk r
  have hle : Fintype.card (BlockV d0) ≤ Fintype.card (Fin (specS d0)) := by
    rw [card_blockV d0 (by decide), Fintype.card_fin]; simp only [specS]
    exact Nat.mul_le_mul_right _ (by decide)
  let e0 : ordFinset π b ≃ basePal π b := (ordEquiv π b).trans ((bij π b).trans (palEquiv π b))
  rcases exists_ext_inj_aux (ordFinset π b) (basePal π b) (ordFinset_card π b) hle e0 with ⟨g, hg⟩
  exact ⟨g, fun z hz => hg z hz⟩

/-- Extend any injection `Fin k ↪ Fin s` to a permutation `Equiv.Perm (Fin s)`. -/
lemma exists_perm_extending {k s : ℕ} (hks : k ≤ s) (e : Fin k ↪ Fin s) :
    ∃ τ : Equiv.Perm (Fin s), ∀ i : Fin k, τ ⟨i.1, i.2.trans_le hks⟩ = e i := by
  classical
  let imgE : Finset (Fin s) := Finset.univ.image e
  let domL : Finset (Fin s) := Finset.univ.filter (fun j => j.1 < k)
  let remD := Finset.univ \ domL
  let remC := Finset.univ \ imgE
  have hdcard : domL.card = k := by
    let ed : domL ≃ Fin k := {
      toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun i => ⟨⟨i.1, i.2.trans_le hks⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl
    }
    rw [← Fintype.card_coe domL, Fintype.card_congr ed, Fintype.card_fin]
  have hrc : remD.card = remC.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hdcard, Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  let eRem : remD ≃ remC := remD.equivFin.trans ((Equiv.cast (congrArg Fin hrc)).trans remC.equivFin.symm)
  let f : Fin s → Fin s := fun j =>
    if hj : j.1 < k then e ⟨j.1, hj⟩
    else (eRem ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [domL, hj]⟩⟩).1
  have hinj : Function.Injective f := by
    intro a b hab; simp only [f] at hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · simp only [dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (e.injective hab))
    · simp only [dif_pos ha, dif_neg hb] at hab
      have hm := (Finset.mem_sdiff.mp (eRem ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [domL, hb]⟩⟩).2).2
      exact (hm (hab ▸ Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩)).elim
    · simp only [dif_neg ha, dif_pos hb] at hab
      have hm := (Finset.mem_sdiff.mp (eRem ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [domL, ha]⟩⟩).2).2
      exact (hm (hab.symm ▸ Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩)).elim
    · simp only [dif_neg ha, dif_neg hb] at hab
      exact congrArg Subtype.val (eRem.injective (Subtype.ext hab))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    fun i => by simp [Equiv.ofBijective_apply, f, i.2]⟩

private lemma prod_one_sub_ge_hundredth_37 {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (hnn : ∀ i ∈ I, 0 ≤ x i) (hhi : ∀ i ∈ I, x i ≤ 36 / 37)
    (hsum : ∑ i ∈ I, x i ≤ 10 / 9) :
    (1 : ℝ) / 100 ≤ ∏ i ∈ I, (1 - x i) := by
  have hbernoulli : ∀ (J : Finset ι), (∀ i ∈ J, 0 ≤ x i) → (∀ i ∈ J, x i ≤ 1) →
      1 - ∑ i ∈ J, x i ≤ ∏ i ∈ J, (1 - x i) := by
    intro J; classical
    induction J using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a J ha ih =>
      intro h0 h1
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := h0 a (Finset.mem_insert_self _ _)
      have ha1 : x a ≤ 1 := h1 a (Finset.mem_insert_self _ _)
      have hsub := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have hsum_nn : 0 ≤ ∑ i ∈ J, x i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      nlinarith
  by_cases hbig : ∃ i₀ ∈ I, (1 : ℝ) / 2 < x i₀
  · classical
    rcases hbig with ⟨i₀, hi₀, hx0⟩
    rw [← Finset.mul_prod_erase I (fun i => 1 - x i) hi₀]
    have hrem_sum : ∑ i ∈ I.erase i₀, x i ≤ 11 / 18 := by
      have := Finset.add_sum_erase I x hi₀; linarith
    have hrem : (7 : ℝ) / 18 ≤ ∏ i ∈ I.erase i₀, (1 - x i) := by
      have hb := hbernoulli (I.erase i₀)
        (fun i hi => hnn i (Finset.mem_of_mem_erase hi))
        (fun i hi => (hhi i (Finset.mem_of_mem_erase hi)).trans (by norm_num))
      linarith
    have h0 : (1 : ℝ) / 37 ≤ 1 - x i₀ := by linarith [hhi i₀ hi₀]
    nlinarith
  · push Not at hbig
    have hhalf : ∀ i ∈ I, Real.exp (-2 * x i) ≤ 1 - x i := fun i hi => by
      have hx0 := hnn i hi; have hx1 := hbig i hi
      have he := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * x i by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at he
      have hpoly : 1 ≤ (1 + 2 * x i + (2 * x i) ^ 2 / 2) * (1 - x i) := by nlinarith
      have hmul : 1 ≤ Real.exp (2 * x i) * (1 - x i) :=
        hpoly.trans (mul_le_mul_of_nonneg_right he (by linarith))
      rw [show -2 * x i = -(2 * x i) by ring, Real.exp_neg, inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    calc (1 : ℝ) / 100 ≤ Real.exp (-20 / 9) := by
          have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h2 : Real.exp 3 ≤ 27 := by
            calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
              _ = 27 := by norm_num
          have h3 : Real.exp (20 / 9) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
          rw [show (-20 / 9 : ℝ) = -(20 / 9) by ring, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          linarith
      _ ≤ Real.exp (-2 * ∑ i ∈ I, x i) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ i ∈ I, Real.exp (-2 * x i) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ i ∈ I, (1 - x i) := Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) hhalf

private lemma avg_perm_eq_aux {m : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι]
  (As : ι → Finset (Fin m)) (F : (ι → Finset (Fin m)) → ℝ) :
  (∑ f : ι → Equiv.Perm (Fin m), F (fun q => Finset.univ.filter (fun i => f q i ∈ As q))) /
    (Fintype.card (ι → Equiv.Perm (Fin m)) : ℝ) =
  (∑ U ∈ Fintype.piFinset (fun q => (Finset.univ : Finset (Fin m)).powersetCard (As q).card), F U) /
    (∏ q : ι, (Nat.choose m (As q).card : ℝ)) := by
  -- Prove for any Finset S ⊆ univ of active coordinates
  have hgen : ∀ (S : Finset ι) (f0 : ι → Finset (Fin (m))),
      (∑ g : S → Equiv.Perm (Fin (m)),
        F (fun q => if hq : q ∈ S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else f0 q)) /
        (Fintype.card (S → Equiv.Perm (Fin (m))) : ℝ) =
      (∑ U ∈ Fintype.piFinset (fun q : S => Finset.univ.powersetCard (As q.1).card),
        F (fun q => if hq : q ∈ S then U ⟨q, hq⟩ else f0 q)) /
        (∏ q : S, (Nat.choose (m) (As q.1).card : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f0
      simp
    | insert q0 S hnot ih =>
      intro f0
      let eG : (↑(insert q0 S) → Equiv.Perm (Fin (m))) ≃
          Equiv.Perm (Fin (m)) × (S → Equiv.Perm (Fin (m))) := {
        toFun := fun g => (g ⟨q0, Finset.mem_insert_self _ _⟩, fun q => g ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
        invFun := fun ⟨σ, g⟩ q => if h : q.1 = q0 then σ else g ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left h⟩
        left_inv := fun g => by funext ⟨q, hq⟩; by_cases h : q = q0 <;> simp [h]
        right_inv := fun ⟨σ, g⟩ => Prod.ext (by simp) (by funext ⟨q, hq⟩; simp [show q ≠ q0 from fun h => hnot (h ▸ hq)])
      }
      let eU : Fintype.piFinset (fun q : ↑(insert q0 S) => (Finset.univ : Finset (Fin (m))).powersetCard (As q.1).card) ≃
          ((Finset.univ : Finset (Fin (m))).powersetCard (As q0).card) ×
          Fintype.piFinset (fun q : S => (Finset.univ : Finset (Fin (m))).powersetCard (As q.1).card) := {
        toFun := fun ⟨U, hU⟩ =>
          (⟨U ⟨q0, Finset.mem_insert_self _ _⟩, Fintype.mem_piFinset.mp hU ⟨q0, Finset.mem_insert_self _ _⟩⟩,
           ⟨fun q => U ⟨q.1, Finset.mem_insert_of_mem q.2⟩,
            Fintype.mem_piFinset.mpr fun q => Fintype.mem_piFinset.mp hU ⟨q.1, Finset.mem_insert_of_mem q.2⟩⟩)
        invFun := fun ⟨⟨u0, hu0⟩, ⟨U, hU⟩⟩ =>
          ⟨fun q => if h : q.1 = q0 then u0 else U ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left h⟩,
           Fintype.mem_piFinset.mpr fun ⟨q, hq⟩ => by
             by_cases h : q = q0
             · subst h; simpa using hu0
             · simpa [h] using Fintype.mem_piFinset.mp hU ⟨q, (Finset.mem_insert.mp hq).resolve_left h⟩⟩
        left_inv := fun ⟨U, _⟩ => Subtype.ext (by funext ⟨q, hq⟩; by_cases h : q = q0 <;> simp [h])
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => Prod.ext (Subtype.ext (by simp))
          (Subtype.ext (by funext ⟨q, hq⟩; simp [show q ≠ q0 from fun h => hnot (h ▸ hq)]))
      }
      have hsum_eq_g : ∀ g : (↑(insert q0 S) : Type) → Equiv.Perm (Fin (m)),
          F (fun q => if hq : q ∈ insert q0 S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else f0 q) =
          F (fun q => if h : q = q0 then Finset.univ.filter (fun i => (eG g).1 i ∈ As q0)
            else if hq : q ∈ S then Finset.univ.filter (fun i => (eG g).2 ⟨q, hq⟩ i ∈ As q) else f0 q) := by
        intro g; congr 1; funext q
        by_cases h : q = q0
        · subst h; simp [eG]
        · by_cases hq : q ∈ S <;> simp [eG, h, hq]
      rw [Fintype.sum_equiv eG _ (fun p => F (fun q => if h : q = q0 then Finset.univ.filter (fun i => p.1 i ∈ As q0)
            else if hq : q ∈ S then Finset.univ.filter (fun i => p.2 ⟨q, hq⟩ i ∈ As q) else f0 q)) hsum_eq_g]
      rw [Fintype.sum_prod_type, Fintype.card_congr eG, Fintype.card_prod, Nat.cast_mul]
      have hstep_in : ∀ σ : Equiv.Perm (Fin (m)),
          (∑ g : S → Equiv.Perm (Fin (m)),
            F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
              else if hq : q ∈ S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else f0 q)) /
            (Fintype.card (S → Equiv.Perm (Fin (m))) : ℝ) =
          (∑ U ∈ Fintype.piFinset (fun q : S => (Finset.univ : Finset (Fin (m))).powersetCard (As q.1).card),
            F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
              else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q)) /
            (∏ q : S, (Nat.choose (m) (As q.1).card : ℝ)) := fun σ => by
        have hih := ih (Function.update f0 q0 (Finset.univ.filter (fun i => σ i ∈ As q0)))
        have hf1 : ∀ g : S → Equiv.Perm (Fin (m)),
            (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
              else if hq : q ∈ S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else f0 q) =
            (fun q => if hq : q ∈ S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q)
              else Function.update f0 q0 (Finset.univ.filter (fun i => σ i ∈ As q0)) q) := fun g => by
          funext q; by_cases h : q = q0
          · subst h; rw [dif_pos rfl, dif_neg hnot, Function.update_self]
          · rw [dif_neg h, Function.update_of_ne h]
        have hf2 : ∀ U : S → Finset (Fin (m)),
            (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
              else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q) =
            (fun q => if hq : q ∈ S then U ⟨q, hq⟩
              else Function.update f0 q0 (Finset.univ.filter (fun i => σ i ∈ As q0)) q) := fun U => by
          funext q; by_cases h : q = q0
          · subst h; rw [dif_pos rfl, dif_neg hnot, Function.update_self]
          · rw [dif_neg h, Function.update_of_ne h]
        simp_rw [hf1, hf2]
        exact hih
      have hmul_div : ∀ (x y z : ℝ), x / (y * z) = (x / z) / y := fun x y z => by ring
      rw [show (∑ σ : Equiv.Perm (Fin (m)),
            ∑ g : S → Equiv.Perm (Fin (m)),
              F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
                else if hq : q ∈ S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else f0 q)) /
            ((Fintype.card (Equiv.Perm (Fin (m))) : ℝ) * (Fintype.card (S → Equiv.Perm (Fin (m))) : ℝ)) =
          (∑ σ : Equiv.Perm (Fin (m)),
            (∑ g : S → Equiv.Perm (Fin (m)),
              F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
                else if hq : q ∈ S then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else f0 q)) /
              (Fintype.card (S → Equiv.Perm (Fin (m))) : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin (m))) : ℝ) by rw [← Finset.sum_div]; ring]
      simp_rw [hstep_in]
      rw [← Finset.sum_div,
          show (∑ σ : Equiv.Perm (Fin (m)), ∑ U ∈ _, _) / _ / _ =
            (∑ σ : Equiv.Perm (Fin (m)), ∑ U ∈ _, _) / _ / _ from rfl]
      rw [Finset.sum_comm]
      rw [show (∑ U ∈ Fintype.piFinset (fun q : S => Finset.univ.powersetCard (As q.1).card),
              ∑ σ : Equiv.Perm (Fin (m)),
                F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
                  else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q)) /
            (∏ q : S, (Nat.choose (m) (As q.1).card : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin (m))) : ℝ) =
          (∑ U ∈ Fintype.piFinset (fun q : S => Finset.univ.powersetCard (As q.1).card),
            (∑ σ : Equiv.Perm (Fin (m)),
              F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
                else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q)) /
              (Fintype.card (Equiv.Perm (Fin (m))) : ℝ)) /
            (∏ q : S, (Nat.choose (m) (As q.1).card : ℝ)) by rw [← Finset.sum_div]; ring]
      have hperm_one : ∀ U : S → Finset (Fin (m)),
          (∑ σ : Equiv.Perm (Fin (m)),
            F (fun q => if h : q = q0 then Finset.univ.filter (fun i => σ i ∈ As q0)
              else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q)) /
            (Fintype.card (Equiv.Perm (Fin (m))) : ℝ) =
          (∑ u0 ∈ Finset.univ.powersetCard (As q0).card,
            F (fun q => if h : q = q0 then u0
              else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q)) /
            (Nat.choose (m) (As q0).card : ℝ) := fun U =>
        perm_preimage_avg_eq (As q0) (fun u0 => F (fun q => if h : q = q0 then u0
          else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q))
      simp_rw [hperm_one]
      rw [← Finset.sum_div]
      have hprod_eq : (∏ q : ↑(insert q0 S), (Nat.choose (m) (As q.1).card : ℝ)) =
          (Nat.choose (m) (As q0).card : ℝ) * ∏ q : S, (Nat.choose (m) (As q.1).card : ℝ) := by
        rw [Finset.prod_coe_sort (insert q0 S) (fun q => (Nat.choose (m) (As q).card : ℝ)),
            Finset.prod_coe_sort S (fun q => (Nat.choose (m) (As q).card : ℝ)),
            Finset.prod_insert hnot]
      rw [hprod_eq, div_div]
      congr 1
      rw [← Finset.sum_coe_sort (Fintype.piFinset (fun q : ↑(insert q0 S) => Finset.univ.powersetCard (As q.1).card))]
      rw [Fintype.sum_equiv eU _ (fun p => F (fun q => if h : q = q0 then p.1.1
            else if hq : q ∈ S then p.2.1 ⟨q, hq⟩ else f0 q))
          (fun ⟨U, hU⟩ => by congr 1; funext q; by_cases h : q = q0
                             · subst h; simp [eU]
                             · by_cases hq : q ∈ S <;> simp [eU, h, hq])]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only
      symm
      rw [Finset.sum_coe_sort ((Finset.univ : Finset (Fin (m))).powersetCard (As q0).card) (fun u0 => ∑ y : Fintype.piFinset (fun q : S => (Finset.univ : Finset (Fin (m))).powersetCard (As q.1).card), F (fun q => if h : q = q0 then u0 else if hq : q ∈ S then y.1 ⟨q, hq⟩ else f0 q))]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      exact Finset.sum_coe_sort (Fintype.piFinset (fun q : S => (Finset.univ : Finset (Fin (m))).powersetCard (As q.1).card)) (fun U => F (fun q => if h : q = q0 then u0 else if hq : q ∈ S then U ⟨q, hq⟩ else f0 q))
  let eAll : (ι → Equiv.Perm (Fin (m))) ≃ ({q : ι // q ∈ (Finset.univ : Finset ι)} → Equiv.Perm (Fin (m))) := {
    toFun := fun f q => f q.1
    invFun := fun g q => g ⟨q, Finset.mem_univ _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eUAll : Fintype.piFinset (fun q : ι => (Finset.univ : Finset (Fin (m))).powersetCard (As q).card) ≃
      Fintype.piFinset (fun q : {q : ι // q ∈ (Finset.univ : Finset ι)} => (Finset.univ : Finset (Fin (m))).powersetCard (As q.1).card) := {
    toFun := fun ⟨U, hU⟩ => ⟨fun q => U q.1, Fintype.mem_piFinset.mpr fun q => Fintype.mem_piFinset.mp hU q.1⟩
    invFun := fun ⟨U, hU⟩ => ⟨fun q => U ⟨q, Finset.mem_univ _⟩, Fintype.mem_piFinset.mpr fun q => Fintype.mem_piFinset.mp hU ⟨q, Finset.mem_univ _⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have := hgen Finset.univ (fun _ => ∅)
  rw [Fintype.sum_equiv eAll _ (fun g => F (fun q => if hq : q ∈ (Finset.univ : Finset ι) then Finset.univ.filter (fun i => g ⟨q, hq⟩ i ∈ As q) else ∅)) (fun f => by simp [eAll]),
      Fintype.card_congr eAll]
  refine this.trans ?_
  congr 1
  · rw [← Finset.sum_coe_sort (Fintype.piFinset _), ← Finset.sum_coe_sort (Fintype.piFinset _)]
    exact Fintype.sum_equiv eUAll.symm _ _ (fun ⟨U, _⟩ => by simp [eUAll])
  · exact (Finset.prod_coe_sort Finset.univ (fun q => (Nat.choose (m) (As q).card : ℝ)))

private lemma card_uncov_le_abs {V I J K : Type}
    (φ : I → V) (hφ : Function.Injective φ)
    (eJ : J ≃ K)
    (U : K → I → Prop)
    (hit : J → V → Prop)
    (hstep : ∀ i j, hit j (φ i) → U (eJ j) i)
    {S : Finset I} {T : Finset V}
    (hS : ∀ i, i ∈ S → ∀ k : K, ¬ U k i)
    (hT : ∀ v, (∀ j : J, ¬ hit j v) → v ∈ T) :
    S.card ≤ T.card :=
  Finset.card_le_card_of_injOn φ
    (fun i hi => Finset.mem_coe.mpr (hT (φ i) fun j hj => hS i (Finset.mem_coe.mp hi) (eJ j) (hstep i j hj)))
    (fun _ _ _ _ h => hφ h)

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype P, Nat.card_eq_fintype_card]

private lemma E4_hmono_abs
    (A : PhaseId → Finset (Fin (specS d0)))
    (hk_le : 3 * specP d0 ≤ specS d0)
    (bij : BijChoice)
    (eBV : Fin (3 * specP d0) ≃ BlockV d0)
    (τ : PhaseId → Fin M0 → Equiv.Perm (Fin (specS d0)))
    (hτ : ∀ (π : PhaseId) (r : Fin M0) (j : Fin (3 * specP d0)) (hz : eBV j ∈ ordFinset π (repBlk r)),
      τ π r ⟨j.1, j.2.trans_le hk_le⟩ =
        (palEquiv π (repBlk r) (bij π (repBlk r) (ordEquiv π (repBlk r) ⟨eBV j, hz⟩))).1)
    (ePerm : PermChoice ≃ (∀ _ : Fin P0 × Fin M0, Equiv.Perm (Fin (specS d0))))
    (hePerm : ∀ perm π r, ePerm perm (π, r) = perm (phaseEquiv π) r * τ (phaseEquiv π) r) :
    badFrac (fun perm : PermChoice =>
        (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB perm bij π v ≠ some c)).card ≤ 2000 * specP d0) ≤
      badFrac (fun f : (Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0)) =>
        (Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
          ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉
            Finset.univ.filter (fun i => f (π, cu.1) i ∈ A (phaseEquiv π)))).card ≤ 2000 * specP d0) := by
  have hreidx := badFrac_congr_equiv ePerm
    (fun perm => (Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
      ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉
        Finset.univ.filter (fun i => (ePerm perm) (π, cu.1) i ∈ A (phaseEquiv π)))).card ≤ 2000 * specP d0)
    (fun f => (Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
      ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉
        Finset.univ.filter (fun i => f (π, cu.1) i ∈ A (phaseEquiv π)))).card ≤ 2000 * specP d0)
    (fun _ => Iff.rfl)
  rw [← hreidx]
  refine badFrac_mono fun perm hperm => ?_
  have hstep_pt : ∀ (cu : Fin M0 × Fin (3 * specP d0)) (p : PhaseId) (c : Fin (specS d0)),
      c ∈ A p → binOfPB perm bij p (repBlk cu.1, eBV cu.2) = some c →
      ePerm perm (phaseEquiv.symm p, cu.1) ⟨cu.2.1, cu.2.2.trans_le hk_le⟩ ∈ A (phaseEquiv (phaseEquiv.symm p)) := by
    intro cu p c hc heq
    unfold binOfPB at heq; dsimp only at heq
    by_cases hz : eBV cu.2 ∈ ordFinset p (repBlk cu.1)
    · rw [dif_pos hz] at heq
      have hval : (perm p cu.1) (palEquiv p (repBlk cu.1) (bij p (repBlk cu.1) (ordEquiv p (repBlk cu.1) ⟨eBV cu.2, hz⟩))).1 = c :=
        Option.some.inj heq
      rw [hePerm, Equiv.apply_symm_apply, Equiv.Perm.mul_apply, hτ p cu.1 cu.2 hz, hval]
      exact hc
    · rw [dif_neg hz] at heq; cases heq
  have hsub_le : ∀ {α β : Type} [Finite β] (P : α → Prop) (Q : β → Prop)
      (g : α → β) (hg : Function.Injective g) (hPQ : ∀ a, P a → Q (g a)),
      Nat.card {a // P a} ≤ Nat.card {b // Q b} := by
    intro α β _ P Q g hg hPQ
    exact Nat.card_le_card_of_injective (fun x => ⟨g x.1, hPQ x.1 x.2⟩)
      (fun x y hxy => Subtype.ext (hg (congrArg Subtype.val hxy)))
  have hLHS : (Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
      ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉
        Finset.univ.filter (fun i => ePerm perm (π, cu.1) i ∈ A (phaseEquiv π)))).card =
      Nat.card {cu : Fin M0 × Fin (3 * specP d0) //
        ∀ π : Fin P0, ePerm perm (π, cu.1) ⟨cu.2.1, cu.2.2.trans_le hk_le⟩ ∉ A (phaseEquiv π)} := by
    refine (card_filter_univ_eq_natCard _).trans (Nat.card_congr
      { toFun := fun x => ⟨x.1, fun p hp => x.2 p ((mem_filter_univ_iff _ _).mpr hp)⟩
        invFun := fun x => ⟨x.1, fun p hp => x.2 p (by rw [mem_filter_univ_iff] at hp; exact hp)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  have hRHS : (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB perm bij π v ≠ some c)).card =
      Nat.card {v : FV0 // ∀ π c, c ∈ A π → binOfPB perm bij π v ≠ some c} :=
    @card_filter_univ_eq_natCard FV0 _ _ _
  rw [hRHS] at hperm
  rw [hLHS]
  exact (hsub_le _ _ (fun cu : Fin M0 × Fin (3 * specP d0) => (repBlk cu.1, eBV cu.2))
    (fun p1 p2 heq => Prod.ext (Prod.mk.inj (Prod.mk.inj heq).1).1 (eBV.injective (Prod.mk.inj heq).2))
    (fun cu hcu p c hc heq => hcu (phaseEquiv.symm p) (hstep_pt cu p c hc heq))).trans hperm

set_option maxRecDepth 2000 in
lemma badFrac_E4_fixed (A : PhaseId → Finset (Fin (specS d0)))
    (hAsum : (∑ π : PhaseId, (A π).card) ≤ 10 * specP d0)
    (hAmax : ∀ π : PhaseId, (A π).card ≤ specS d0 - specP d0 / 4) :
    badFrac (fun ω : Ω =>
      (Finset.univ.filter (fun v : FV0 =>
        ∀ π : PhaseId, ∀ c ∈ A π, binOfPB ω.2.1 ω.2.2 π v ≠ some c)).card ≤ 2000 * specP d0) ≤
    (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200) := by
  classical
  have hs_pos : 0 < specS d0 := specS_pos_nat
  have hk_le : 3 * specP d0 ≤ specS d0 := by simp [specS]; omega
  rw [badFrac_drop_tp (Q := fun p : PermChoice × BijChoice =>
    (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB p.1 p.2 π v ≠ some c)).card ≤ 2000 * specP d0)]
  have hswap := badFrac_congr_equiv (Equiv.prodComm PermChoice BijChoice)
    (fun p : PermChoice × BijChoice =>
      (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB p.1 p.2 π v ≠ some c)).card ≤ 2000 * specP d0)
    (fun p : BijChoice × PermChoice =>
      (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB p.2 p.1 π v ≠ some c)).card ≤ 2000 * specP d0)
    (fun _ => Iff.rfl)
  rw [hswap]
  refine badFrac_prod_le
    (fun (bij : BijChoice) (perm : PermChoice) =>
      (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB perm bij π v ≠ some c)).card ≤ 2000 * specP d0)
    fun bij => ?_
  -- Build extending permutations τ π r for each (π, r)
  let eBV : Fin (3 * specP d0) ≃ BlockV d0 :=
    (Equiv.cast (congrArg Fin (card_blockV d0 (by decide)).symm)).trans (Fintype.equivFin (BlockV d0)).symm
  have hτ_ex : ∀ (π : PhaseId) (r : Fin M0), ∃ τ : Equiv.Perm (Fin (specS d0)),
      ∀ j : Fin (3 * specP d0), ∀ hz : eBV j ∈ ordFinset π (repBlk r),
        τ ⟨j.1, j.2.trans_le hk_le⟩ =
          (palEquiv π (repBlk r) (bij π (repBlk r) (ordEquiv π (repBlk r) ⟨eBV j, hz⟩))).1 := fun π r => by
    rcases exists_ext_inj_pal (fun _ _ => Equiv.refl _) bij π r with ⟨e, he⟩
    let e' : Fin (3 * specP d0) ↪ Fin (specS d0) := ⟨fun j => e (eBV j), e.injective.comp eBV.injective⟩
    rcases exists_perm_extending hk_le e' with ⟨τ, hτ⟩
    exact ⟨τ, fun j hz => (hτ j).trans (he (eBV j) hz)⟩
  choose τ hτ using hτ_ex
  -- Define event on representative indices (r, j) ∈ Fin M0 × Fin (3 * specP d0)
  let RepUncov := fun (U : (Fin P0 × Fin M0) → Finset (Fin (specS d0))) =>
    (Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
      ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉ U (π, cu.1))).card ≤ 2000 * specP d0
  let ePerm : PermChoice ≃ (∀ q : Fin P0 × Fin M0, Equiv.Perm (Fin (specS d0))) := {
    toFun := fun perm q => perm (phaseEquiv q.1) q.2 * τ (phaseEquiv q.1) q.2
    invFun := fun f π r => f (phaseEquiv.symm π, r) * (τ π r).symm
    left_inv := fun perm => by
      funext π r; dsimp only; rw [Equiv.apply_symm_apply, mul_assoc,
        show τ π r * (τ π r).symm = 1 from by ext x; simp, mul_one]
    right_inv := fun f => by
      funext ⟨π, r⟩; dsimp only; rw [Equiv.symm_apply_apply, mul_assoc,
        show (τ (phaseEquiv π) r).symm * τ (phaseEquiv π) r = 1 from by ext x; simp, mul_one]
  }
  have hmono : badFrac (fun perm : PermChoice =>
        (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → binOfPB perm bij π v ≠ some c)).card ≤ 2000 * specP d0) ≤
      badFrac (fun f : (Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0)) =>
        RepUncov (fun q => Finset.univ.filter (fun i => f q i ∈ A (phaseEquiv q.1)))) :=
    E4_hmono_abs A hk_le bij eBV τ hτ ePerm (fun _ _ _ => rfl)
  -- Convert perm average to powersetCard average via perm_preimage_avg_eq (by induction on Finset!)
  let a : Fin P0 × Fin M0 → ℕ := fun q => (A (phaseEquiv q.1)).card
  have ha_le : ∀ q, a q ≤ specS d0 := fun q => (hAmax _).trans (Nat.sub_le _ _)
  let Pset := Fintype.piFinset (fun q : Fin P0 × Fin M0 => (Finset.univ : Finset (Fin (specS d0))).powersetCard (a q))
  -- Apply havg_eq + coverage_coupling_le + Markov + bernoulli_uncovered_mgf + prod_one_sub_ge_hundredth
  let F_ind : ((Fin P0 × Fin M0) → Finset (Fin (specS d0))) → ℝ := fun U =>
    if RepUncov U then 1 else 0
  have h1 : badFrac (fun f : (Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0)) =>
        RepUncov (fun q => Finset.univ.filter (fun i => f q i ∈ A (phaseEquiv q.1)))) =
      (∑ U ∈ Pset, F_ind U) / (∏ q : Fin P0 × Fin M0, (Nat.choose (specS d0) (a q) : ℝ)) := by
    have hbf_boole : ∀ {α : Type} [Fintype α] (Q : α → Prop) (g : α → ℝ),
        (∀ x, g x = if Q x then (1 : ℝ) else 0) →
        badFrac Q = (∑ x : α, g x) / (Fintype.card α : ℝ) := by
      intro α _ Q g hg
      unfold badFrac
      have hsum : (∑ x : α, g x) = ∑ x : α, (if Q x then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x _ => hg x
      rw [hsum, Finset.sum_boole]
    have hlhs : badFrac (fun f : (Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0)) =>
        RepUncov (fun q => Finset.univ.filter (fun i => f q i ∈ A (phaseEquiv q.1)))) =
        (∑ f : (Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0)),
          F_ind (fun q => Finset.univ.filter (fun i => f q i ∈ A (phaseEquiv q.1)))) /
          (Fintype.card ((Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0))) : ℝ) :=
      hbf_boole _ _ fun f => by
        dsimp only [F_ind]
        by_cases hR : RepUncov (fun q => Finset.univ.filter (fun i => f q i ∈ A (phaseEquiv q.1)))
        · rw [if_pos hR, if_pos hR]
        · rw [if_neg hR, if_neg hR]
    exact hlhs.trans (avg_perm_eq_aux (m := specS d0) (Fin P0 × Fin M0) (fun q => A (phaseEquiv q.1)) F_ind)
  let w : Fin P0 → Finset (Fin (specS d0)) → ℝ := fun π U =>
    ((A (phaseEquiv π)).card : ℝ) / specS d0 |> fun p => p ^ U.card * (1 - p) ^ (specS d0 - U.card)
  let θ : ℝ := ∏ π : Fin P0, (1 - ((A (phaseEquiv π)).card : ℝ) / specS d0)
  have hθ : (1 : ℝ) / 100 ≤ θ := by
    refine prod_one_sub_ge_hundredth_37 Finset.univ (fun π => ((A (phaseEquiv π)).card : ℝ) / specS d0)
      (fun π _ => div_nonneg (Nat.cast_nonneg _) specS_pos_real.le)
      (fun π _ => by
        rw [div_le_iff₀ specS_pos_real]
        have hmax := hAmax (phaseEquiv π)
        have hp_ge : 111 ≤ specP d0 := by
          have hp := param_bounds.1
          have : 111 ≤ 2 ^ 150 := by norm_num
          exact this.trans hp.le
        have hN : 37 * (A (phaseEquiv π)).card ≤ 36 * specS d0 := by
          simp only [specS] at hmax ⊢; omega
        have hR : (37 : ℝ) * (A (phaseEquiv π)).card ≤ 36 * specS d0 := by exact_mod_cast hN
        linarith)
      (by
        rw [← Finset.sum_div, div_le_iff₀ specS_pos_real]
        have hsumP : ∑ π : Fin P0, (A (phaseEquiv π)).card = ∑ π : PhaseId, (A π).card :=
          Fintype.sum_equiv phaseEquiv _ _ (fun _ => rfl)
        have hN : 9 * ∑ π : PhaseId, (A π).card ≤ 10 * specS d0 := by
          have hs_eq : specS d0 = 9 * specP d0 := rfl
          omega
        have hsum_cast : (∑ π : Fin P0, ((A (phaseEquiv π)).card : ℝ)) = ((∑ π : PhaseId, (A π).card : ℕ) : ℝ) := by
          rw [← hsumP, Nat.cast_sum]
        have hR : (9 : ℝ) * ((∑ π : PhaseId, (A π).card : ℕ) : ℝ) ≤ 10 * specS d0 := by exact_mod_cast hN
        rw [hsum_cast]; linarith)
  have hw_nn : ∀ π U, 0 ≤ w π U := fun π U => by
    simp only [w]
    have hnn : (0 : ℝ) ≤ ((A (phaseEquiv π)).card : ℝ) / specS d0 :=
      div_nonneg (Nat.cast_nonneg _) specS_pos_real.le
    have hle : ((A (phaseEquiv π)).card : ℝ) / specS d0 ≤ 1 :=
      (div_le_one specS_pos_real).mpr (by exact_mod_cast ha_le (π, ⟨0, by decide⟩))
    exact mul_nonneg (pow_nonneg hnn _) (pow_nonneg (by linarith) _)
  have hmarkov : ∀ U : (Fin P0 × Fin M0) → Finset (Fin (specS d0)),
      F_ind U ≤ Real.exp (2000 * specP d0) *
        Real.exp (- ((Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
          ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉ U (π, cu.1))).card : ℝ)) := fun U => by
    simp only [F_ind]; split_ifs with h
    · rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hR : ((Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) => ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉ U (π, cu.1))).card : ℝ) ≤ 2000 * specP d0 := by exact_mod_cast h
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hcard_idx : Fintype.card (Fin P0 × Fin M0) = M0 * P0 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hbase_le : 1 - (1 - Real.exp (-1)) * θ ≤ Real.exp (- (1 / 200 : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg]; have : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
      linarith
    have h2 : (1 / 200 : ℝ) ≤ (1 - Real.exp (-1)) * θ :=
      calc (1 / 200 : ℝ) = (1 / 2) * (1 / 100) := by norm_num
        _ ≤ (1 - Real.exp (-1)) * θ := mul_le_mul h1 hθ (by norm_num) (by linarith)
    calc 1 - (1 - Real.exp (-1)) * θ ≤ 1 - 1 / 200 := by linarith
      _ ≤ Real.exp (- (1 / 200 : ℝ)) := by linarith [Real.add_one_le_exp (- (1 / 200 : ℝ))]
  have hbase_nn : 0 ≤ 1 - (1 - Real.exp (-1)) * θ := by
    have hθ1 : θ ≤ 1 := Finset.prod_le_one (fun π _ => by
      have : ((A (phaseEquiv π)).card : ℝ) / specS d0 ≤ 1 :=
        (div_le_one specS_pos_real).mpr (by exact_mod_cast ha_le (π, ⟨0, by decide⟩))
      linarith) (fun π _ => by
      have : (0 : ℝ) ≤ ((A (phaseEquiv π)).card : ℝ) / specS d0 :=
        div_nonneg (Nat.cast_nonneg _) specS_pos_real.le
      linarith)
    have hθnn : 0 ≤ θ := by linarith
    have h1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1 : ℝ)]
    have h2 : (1 - Real.exp (-1)) * θ ≤ 1 * 1 := mul_le_mul h1 hθ1 hθnn (by norm_num)
    linarith
  calc badFrac (fun perm : PermChoice => (Finset.univ.filter (fun v : FV0 => ∀ π : PhaseId, ∀ c ∈ A π, binOfPB perm bij π v ≠ some c)).card ≤ 2000 * specP d0)
      ≤ badFrac (fun f : (Fin P0 × Fin M0) → Equiv.Perm (Fin (specS d0)) => RepUncov (fun q => Finset.univ.filter (fun i => f q i ∈ A (phaseEquiv q.1)))) := hmono
    _ = (∑ U ∈ Pset, F_ind U) / (∏ q, (Nat.choose (specS d0) (a q) : ℝ)) := h1
    _ ≤ ((specS d0 + 1 : ℕ) : ℝ) ^ Fintype.card (Fin P0 × Fin M0) *
          ∑ U : (Fin P0 × Fin M0) → Finset (Fin (specS d0)),
            (∏ q, w q.1 (U q)) * F_ind U :=
        coverage_coupling_le hs_pos a ha_le RepUncov
    _ ≤ (specS d0 + 1 : ℝ) ^ (M0 * P0) *
          ∑ U : (Fin P0 × Fin M0) → Finset (Fin (specS d0)),
            (∏ q : Fin P0 × Fin M0, w q.1 (U q)) * (Real.exp (2000 * specP d0) *
              Real.exp (- ((Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
                ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉ U (π, cu.1))).card : ℝ))) := by
        rw [hcard_idx]; push_cast
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ =>
          mul_le_mul_of_nonneg_left (hmarkov U) (Finset.prod_nonneg fun q _ => hw_nn q.1 (U q)))
          (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
    _ = (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0) *
          (1 - (1 - Real.exp (-1)) * θ) ^ (M0 * (3 * specP d0)) := by
        have hm_eq := bernoulli_uncovered_mgf (M := M0) (P := P0) hs_pos hk_le
          (fun π => (A (phaseEquiv π)).card) (fun π => ha_le (π, ⟨0, by decide⟩))
        have hpull : ∑ U : (Fin P0 × Fin M0) → Finset (Fin (specS d0)),
            (∏ q : Fin P0 × Fin M0, w q.1 (U q)) * (Real.exp (2000 * specP d0) *
              Real.exp (- ((Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
                ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉ U (π, cu.1))).card : ℝ))) =
            Real.exp (2000 * specP d0) *
              ∑ U : (Fin P0 × Fin M0) → Finset (Fin (specS d0)),
                (∏ q : Fin P0 × Fin M0, w q.1 (U q)) *
                  Real.exp (- ((Finset.univ.filter (fun cu : Fin M0 × Fin (3 * specP d0) =>
                    ∀ π : Fin P0, (⟨cu.2.1, cu.2.2.trans_le hk_le⟩ : Fin (specS d0)) ∉ U (π, cu.1))).card : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, hm_eq]; ring
    _ ≤ (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0) *
          (Real.exp (- (1 / 200 : ℝ))) ^ (M0 * (3 * specP d0)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_le _)
          (mul_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) _) (Real.exp_pos _).le)
    _ = (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200) := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        refine congrArg ((specS d0 + 1 : ℝ) ^ (M0 * P0) * ·) (congrArg Real.exp ?_)
        push_cast; ring

private lemma toBins_sum_le_aux {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {m : ℕ} (L : Fin m → Option (β × γ)) :
    (∑ b : β, (Finset.univ.filter (fun c : γ => ∃ i : Fin m, L i = some (b, c))).card) ≤ m := by
  let img := Finset.univ.biUnion fun i : Fin m => match L i with | some p => {p} | none => ∅
  have hcard_img : img.card ≤ m :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun _ : Fin m => (1 : ℕ)) fun i _ => by
      cases L i <;> simp)).trans
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
  have hbi : img = (Finset.univ : Finset β).biUnion fun b =>
      (Finset.univ.filter (fun c : γ => ∃ i : Fin m, L i = some (b, c))).map
        ⟨fun c => (b, c), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨b, c⟩
    simp only [img, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi⟩; cases hLi : L i with
      | none => simp [hLi] at hi
      | some p => simp only [hLi, Finset.mem_singleton] at hi; exact ⟨b, c, ⟨i, hi ▸ hLi⟩, rfl⟩
    · rintro ⟨b', c', ⟨i, hi⟩, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨i, by simp [hi]⟩
  have hsum_eq : ∑ b : β, (Finset.univ.filter (fun c : γ => ∃ i : Fin m, L i = some (b, c))).card = img.card := by
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => (Finset.card_map _).symm
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  rw [hsum_eq]; exact hcard_img

private lemma exists_list_rep_aux {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {m : ℕ} (A : β → Finset γ) (hAsum : (∑ b : β, (A b).card) ≤ m) :
    ∃ L : Fin m → Option (β × γ), ∀ b c, (∃ i : Fin m, L i = some (b, c)) ↔ c ∈ A b := by
  let S : Finset (β × γ) :=
    Finset.univ.biUnion fun b => (A b).map ⟨fun c => (b, c), fun _ _ h => (Prod.mk.inj h).2⟩
  have hScard : S.card = ∑ b : β, (A b).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  have hSle : S.card ≤ m := hScard ▸ hAsum
  let eS := S.equivFin
  let L : Fin m → Option (β × γ) := fun i => if h : i.1 < S.card then some (eS.symm ⟨i.1, h⟩).1 else none
  refine ⟨L, fun b c => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    dsimp only [L] at hi; split_ifs at hi with h
    have hmem : (b, c) ∈ S := (Option.some.inj hi) ▸ (eS.symm ⟨i.1, h⟩).2
    rcases Finset.mem_biUnion.mp hmem with ⟨b', _, h'⟩
    rcases Finset.mem_map.mp h' with ⟨c', hc', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hc'
  · intro hc
    have hm : (b, c) ∈ S := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩
    let idx := eS ⟨(b, c), hm⟩
    refine ⟨⟨idx.1, idx.2.trans_le hSle⟩, ?_⟩
    dsimp only [L]; rw [dif_pos idx.2]
    exact congrArg (fun x => some x.1) (eS.symm_apply_apply ⟨(b, c), hm⟩)

lemma badFrac_E4_lt : badFrac E4 < 1 / 16 := by
  let ListTy := Fin (10 * specP d0) → Option (PhaseId × Fin (specS d0))
  let toBins : ListTy → PhaseId → Finset (Fin (specS d0)) := fun L π => by
    classical exact Finset.univ.filter (fun c => ∃ i : Fin (10 * specP d0), L i = some (π, c))
  have htoBins_sum : ∀ L : ListTy, (∑ π : PhaseId, (toBins L π).card) ≤ 10 * specP d0 := fun L => by
    have h := toBins_sum_le_aux L
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun π _ => ?_)) h
    exact congrArg Finset.card (Finset.ext fun c => by
      dsimp only [toBins]; rw [mem_filter_univ_iff, mem_filter_univ_iff])
  have hcov : ∀ ω : Ω, E4 ω → ∃ L : ListTy,
      (∀ π, (toBins L π).card ≤ specS d0 - specP d0 / 4) ∧
      (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ toBins L π → binOfPB ω.2.1 ω.2.2 π v ≠ some c)).card ≤ 2000 * specP d0 := by
    rintro ω ⟨A, hAsum, hAmax, huncov⟩
    rcases exists_list_rep_aux A hAsum with ⟨L, hL⟩
    have hLA : toBins L = A := by
      funext π; ext c
      dsimp only [toBins]
      rw [mem_filter_univ_iff]
      exact hL π c
    exact ⟨L, hLA ▸ hAmax, hLA ▸ huncov⟩
  let P_ev : ListTy → Ω → Prop := fun L ω =>
    (∀ π, (toBins L π).card ≤ specS d0 - specP d0 / 4) ∧
    (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ toBins L π → binOfPB ω.2.1 ω.2.2 π v ≠ some c)).card ≤ 2000 * specP d0
  have hterm : ∀ L : ListTy, badFrac (P_ev L) ≤
      (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200) := fun L => by
    by_cases hmax : ∀ π, (toBins L π).card ≤ specS d0 - specP d0 / 4
    · exact (badFrac_mono fun ω h => h.2).trans (badFrac_E4_fixed (toBins L) (htoBins_sum L) hmax)
    · rw [badFrac_false_eq_zero _ fun _ h => hmax h.1]
      exact mul_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) _) (Real.exp_pos _).le
  have hList : Nat.card ListTy = (1 + specS d0 * P0) ^ (10 * specP d0) := by
    have hP_nc : Nat.card PhaseId = P0 := Nat.card_eq_fintype_card.trans card_PhaseId
    have hOpt : Nat.card (Option (PhaseId × Fin (specS d0))) = 1 + specS d0 * P0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
          Nat.card_prod, hP_nc, Nat.card_fin, add_comm, mul_comm P0]
    have hFin : Nat.card (Fin (10 * specP d0)) = 10 * specP d0 := Nat.card_fin _
    have hfun : Nat.card (Fin (10 * specP d0) → Option (PhaseId × Fin (specS d0))) =
        Nat.card (Option (PhaseId × Fin (specS d0))) ^ Nat.card (Fin (10 * specP d0)) := natCard_fun_eq
    exact hfun.trans (congrArg₂ (· ^ ·) hOpt hFin)
  have h1 : badFrac E4 ≤ (1 + specS d0 * P0 : ℝ) ^ (10 * specP d0) *
      (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200) := by
    calc badFrac E4
        ≤ (Nat.card ListTy : ℝ) *
            ((specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200)) :=
          (badFrac_mono hcov).trans (badFrac_union_univ_le P_ev hterm)
      _ = (1 + specS d0 * P0 : ℝ) ^ (10 * specP d0) *
            (specS d0 + 1 : ℝ) ^ (M0 * P0) * Real.exp (2000 * specP d0 - 3 * specP d0 * M0 / 200) := by
          rw [hList, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ← mul_assoc]
  exact h1.trans_lt appendixA_bounds.2.2.2.1

set_option maxRecDepth 2000 in
lemma badFrac_E5_fixed (π : PhaseId) {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ specP d0 / 4)
    (U : Finset (Fin (specS d0))) (hUc : U.card = u)
    (B : Finset (PhaseId × Fin (specS d0))) (hBc : B.card ≤ u) (hBf : ∀ p ∈ B, p.1 ≠ π) :
    badFrac (fun ω : Ω =>
      (specQ d0 - 203) * u ≤
        ((U.biUnion (fun c => witPB ω.2.1 ω.2.2 π c)).filter
          (fun v => ∃ p ∈ B, binOfPB ω.2.1 ω.2.2 p.1 v = some p.2)).card) ≤
    ((2 : ℝ) ^ specQ d0 / (12 : ℝ) ^ (specQ d0 - 203)) ^ u := by
  classical
  rw [badFrac_drop_tp (Q := fun q : PermChoice × BijChoice =>
    (specQ d0 - 203) * u ≤
      ((U.biUnion (fun c => witPB q.1 q.2 π c)).filter
        (fun v => ∃ p ∈ B, binOfPB q.1 q.2 p.1 v = some p.2)).card)]
  -- Fix perm and all bij π' for π' ≠ π; only bij π remains fresh!
  let Ω₁ := PermChoice × (∀ q : {π' : PhaseId // π' ≠ π}, ∀ b : BlockId, Equiv.Perm (Fin (basePal q.1 b).card))
  let Ω₂ := ∀ b : BlockId, Equiv.Perm (Fin (basePal π b).card)
  letI : Fintype {π' : PhaseId // π' ≠ π} := Fintype.ofFinite _
  letI : Fintype (∀ q : {π' : PhaseId // π' ≠ π}, ∀ b : BlockId, Equiv.Perm (Fin (basePal q.1 b).card)) :=
    @Pi.instFintype _ _ _ _ fun _ => Pi.instFintype
  letI : Fintype Ω₁ := @instFintypeProd PermChoice (∀ q : {π' : PhaseId // π' ≠ π}, ∀ b : BlockId, Equiv.Perm (Fin (basePal q.1 b).card)) _ inferInstance
  letI : Fintype Ω₂ := Pi.instFintype
  haveI : Nonempty Ω₁ := ⟨(fun _ _ => Equiv.refl _, fun _ _ => Equiv.refl _)⟩
  let eBij : BijChoice ≃ (∀ q : {π' : PhaseId // π' ≠ π}, ∀ b : BlockId, Equiv.Perm (Fin (basePal q.1 b).card)) × Ω₂ := {
    toFun := fun bij => (fun q b => bij q.1 b, fun b => bij π b)
    invFun := fun p π' b => if h : π' = π then h ▸ p.2 b else p.1 ⟨π', h⟩ b
    left_inv := fun bij => by
      funext π' b
      by_cases h : π' = π
      · subst h; simp
      · simp [h]
    right_inv := fun ⟨p1, p2⟩ => Prod.ext (by funext ⟨π', h⟩ b; simp [h]) (by funext b; simp)
  }
  let eΩ : (PermChoice × BijChoice) ≃ Ω₁ × Ω₂ := {
    toFun := fun p => ((p.1, (eBij p.2).1), (eBij p.2).2)
    invFun := fun p => (p.1.1, eBij.symm (p.1.2, p.2))
    left_inv := fun ⟨_, _⟩ => by simp
    right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
  }
  have hreidx : badFrac (fun p : PermChoice × BijChoice =>
      (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB p.1 p.2 π c)).filter
        (fun v => ∃ p' ∈ B, binOfPB p.1 p.2 p'.1 v = some p'.2)).card) =
      badFrac (fun p : Ω₁ × Ω₂ =>
        (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB p.1.1 (eBij.symm (p.1.2, p.2)) π c)).filter
          (fun v => ∃ p' ∈ B, binOfPB p.1.1 (eBij.symm (p.1.2, p.2)) p'.1 v = some p'.2)).card) :=
    badFrac_congr_equiv eΩ _ _ (fun ⟨p1, p2⟩ => by simp [eΩ])
  rw [hreidx]
  refine badFrac_prod_le
    (fun (p1 : Ω₁) (p2 : Ω₂) =>
      (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB p1.1 (eBij.symm (p1.2, p2)) π c)).filter
        (fun v => ∃ p' ∈ B, binOfPB p1.1 (eBij.symm (p1.2, p2)) p'.1 v = some p'.2)).card)
    fun ⟨perm, bijO⟩ => ?_
  have heBij_self : ∀ (b2 : Ω₂) (b : BlockId), eBij.symm (bijO, b2) π b = b2 b := fun b2 b => by
    dsimp only [eBij, Equiv.coe_fn_symm_mk]; rw [dif_pos rfl]
  obtain ⟨F_union, hF_bin⟩ : ∃ F_union : Finset FV0, ∀ (b2 : Ω₂) (v : FV0),
      (∃ p' ∈ B, binOfPB perm (eBij.symm (bijO, b2)) p'.1 v = some p'.2) ↔ v ∈ F_union := by
    refine ⟨Finset.univ.filter fun v =>
      ∃ p' ∈ B, binOfPB perm (eBij.symm (bijO, fun _ => Equiv.refl _)) p'.1 v = some p'.2,
      fun b2 v => ?_⟩
    rw [mem_filter_univ_iff]
    refine exists_congr fun p' => and_congr_right fun hp' => ?_
    have hne : p'.1 ≠ π := hBf p' hp'
    unfold binOfPB
    dsimp only [eBij, Equiv.coe_fn_symm_mk]
    rw [dif_neg hne, dif_neg hne]
  obtain ⟨Tblk, hTblk_mem, hTblk_le⟩ : ∃ Tblk : BlockId → Finset (BlockV d0),
      (∀ v ∈ F_union, v.2 ∈ Tblk v.1) ∧ (∀ b : BlockId, (Tblk b).card ≤ u) := by
    let bij0 := eBij.symm (bijO, fun _ => Equiv.refl _)
    let Tb : BlockId → Finset (BlockV d0) := fun b =>
      (F_union.filter (fun v => v.1 = b)).image Prod.snd
    refine ⟨Tb, fun v hv => Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩, fun b => ?_⟩
    have hsub : Tb b ⊆ B.biUnion fun p' =>
        Finset.univ.filter fun z : BlockV d0 => binOfPB perm bij0 p'.1 (b, z) = some p'.2 := by
      intro z hzT
      rw [Finset.mem_image] at hzT
      rcases hzT with ⟨⟨bz, vz⟩, hmem, hvz⟩
      rw [Finset.mem_filter] at hmem
      rcases hmem with ⟨hF, hbz⟩
      dsimp only at hbz hvz; subst hbz; subst hvz
      rcases (hF_bin (fun _ => Equiv.refl _) (bz, vz)).mpr hF with ⟨p', hpB, hbin⟩
      exact Finset.mem_biUnion.mpr ⟨p', hpB, (mem_filter_univ_iff _ vz).mpr hbin⟩
    have hcard1 : ∀ p' : PhaseId × Fin (specS d0),
        (Finset.univ.filter fun z : BlockV d0 => binOfPB perm bij0 p'.1 (b, z) = some p'.2).card ≤ 1 := by
      intro p'
      exact Finset.card_le_one.mpr fun z1 hz1 z2 hz2 =>
        (Prod.mk.inj (binOfPB_inj_block perm bij0 p'.1 (b, z1) (b, z2) p'.2
          ((mem_filter_univ_iff _ z1).mp hz1) ((mem_filter_univ_iff _ z2).mp hz2) rfl)).2
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun p' _ => hcard1 p')).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hBc))
  let witPos : Finset (Fin (specS d0) × BlockId) :=
    U.biUnion fun c => (witBlocks π ((perm π π.1.1).symm c)).map
      ⟨fun b => (c, b), fun _ _ h => (Prod.mk.inj h).2⟩
  have hwitPos_card : witPos.card = specQ d0 * u := by
    rw [Finset.card_biUnion]
    · calc ∑ c ∈ U, ((witBlocks π ((perm π π.1.1).symm c)).map _).card
          = ∑ _c ∈ U, specQ d0 := Finset.sum_congr rfl fun _ _ => by rw [Finset.card_map, witBlocks_card]
        _ = specQ d0 * u := by rw [Finset.sum_const, hUc, smul_eq_mul, mul_comm]
    · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  let Wset := witPos.powerset.filter (fun W => (specQ d0 - 203) * u ≤ W.card)
  have hWset_card : Wset.card ≤ 2 ^ (specQ d0 * u) := by
    calc Wset.card ≤ witPos.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ witPos.card := Finset.card_powerset _
      _ = 2 ^ (specQ d0 * u) := by rw [hwitPos_card]
  have hcov : ∀ b2 : Ω₂,
      (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB perm (eBij.symm (bijO, b2)) π c)).filter
        (fun v => ∃ p' ∈ B, binOfPB perm (eBij.symm (bijO, b2)) p'.1 v = some p'.2)).card →
      ∃ W ∈ Wset, ∀ q ∈ W, ∃ z ∈ Tblk q.2, binOfPB perm (eBij.symm (bijO, b2)) π (q.2, z) = some q.1 := by
    intro b2 hcard
    let W : Finset (Fin (specS d0) × BlockId) := witPos.filter fun q =>
      ∃ z ∈ Tblk q.2, binOfPB perm (eBij.symm (bijO, b2)) π (q.2, z) = some q.1
    refine ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩,
      fun q hq => (Finset.mem_filter.mp hq).2⟩
    let Sfilt := (U.biUnion (fun c => witPB perm (eBij.symm (bijO, b2)) π c)).filter
      (fun v => v ∈ F_union)
    have hSfilt_card : ((U.biUnion (fun c => witPB perm (eBij.symm (bijO, b2)) π c)).filter
        (fun v => ∃ p' ∈ B, binOfPB perm (eBij.symm (bijO, b2)) p'.1 v = some p'.2)).card = Sfilt.card := by
      refine congrArg Finset.card (Finset.ext fun v => ?_)
      simp only [Sfilt, Finset.mem_filter, hF_bin b2 v]
    have hbin_S : ∀ v ∈ Sfilt, ∃ c ∈ U, v ∈ witPB perm (eBij.symm (bijO, b2)) π c :=
      fun v hv => Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1
    let toQ : FV0 → Fin (specS d0) × BlockId := fun v =>
      match binOfPB perm (eBij.symm (bijO, b2)) π v with
      | some c => (c, v.1)
      | none => (⟨0, by simp [specS, specP]⟩, v.1)
    have hS_card_le : Sfilt.card ≤ W.card := by
      refine Finset.card_le_card_of_injOn toQ ?_ ?_
      · intro v hv
        rcases hbin_S v hv with ⟨c, hcU, hvw⟩
        have hbin := witPB_sub perm (eBij.symm (bijO, b2)) π c v hvw
        have hblk : v.1 ∈ witBlocks π ((perm π π.1.1).symm c) := by
          rw [← witPB_blocks perm (eBij.symm (bijO, b2)) π c]
          exact Finset.mem_image.mpr ⟨v, hvw, rfl⟩
        have hF : v ∈ F_union := by rw [Finset.mem_coe, Finset.mem_filter] at hv; exact hv.2
        have hT : v.2 ∈ Tblk v.1 := hTblk_mem v hF
        have htoQ : toQ v = (c, v.1) := by simp [toQ, hbin]
        change toQ v ∈ W; rw [htoQ]
        have hmem_wp : (c, v.1) ∈ witPos :=
          Finset.mem_biUnion.mpr ⟨c, hcU, Finset.mem_map.mpr ⟨v.1, hblk, rfl⟩⟩
        have hex_z : ∃ z ∈ Tblk v.1, binOfPB perm (eBij.symm (bijO, b2)) π (v.1, z) = some c :=
          ⟨v.2, hT, by simpa only [Prod.mk.eta] using hbin⟩
        exact Finset.mem_filter.mpr ⟨hmem_wp, hex_z⟩
      · intro u hu v hv heq
        rcases hbin_S u hu with ⟨cu, _, huw⟩
        rcases hbin_S v hv with ⟨cv, _, hvw⟩
        have hbu := witPB_sub perm (eBij.symm (bijO, b2)) π cu u huw
        have hbv := witPB_sub perm (eBij.symm (bijO, b2)) π cv v hvw
        simp only [toQ, hbu, hbv] at heq
        rcases Prod.mk.inj heq with ⟨hc, hb⟩
        subst hc
        exact binOfPB_inj_block _ _ π u v cu hbu hbv hb
    rw [hSfilt_card] at hcard
    exact hcard.trans hS_card_le
  calc badFrac _ ≤ ∑ W ∈ Wset, badFrac (fun b2 : Ω₂ =>
          ∀ q ∈ W, ∃ z ∈ Tblk q.2, binOfPB perm (eBij.symm (bijO, b2)) π (q.2, z) = some q.1) :=
        (badFrac_mono hcov).trans (badFrac_union_le Wset _)
    _ ≤ ∑ _W ∈ Wset, ((1 : ℝ) / 12) ^ ((specQ d0 - 203) * u) := by
        refine Finset.sum_le_sum fun W hW => ?_
        have hWsub : W ⊆ witPos := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
        have hWge : (specQ d0 - 203) * u ≤ W.card := (Finset.mem_filter.mp hW).2
        let Blks : Finset BlockId := W.image Prod.snd
        let Cblk : BlockId → Finset (Fin (specS d0)) := fun b =>
          (W.filter (fun q => q.2 = b)).image Prod.fst
        have hCsum : ∑ b ∈ Blks, (Cblk b).card = W.card := by
          have hbi : W = Blks.biUnion fun b => (Cblk b).map ⟨fun c => (c, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
            ext ⟨c, b⟩; simp only [Blks, Cblk, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_map]
            constructor
            · intro h; exact ⟨b, ⟨(c, b), h, rfl⟩, c, ⟨(c, b), ⟨h, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨b', _, c', ⟨⟨c'', b''⟩, ⟨h, hb⟩, hc⟩, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp only at hc hb; subst hc; subst hb; exact h
          conv_rhs => rw [hbi]
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun _ _ => (Finset.card_map _).symm
          · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
            exact hab (Prod.mk.inj h).2.symm
        let P_b : ∀ b : BlockId, Equiv.Perm (Fin (basePal π b).card) → Prop := fun b σ =>
          ∀ c ∈ Cblk b, ∃ v ∈ Tblk b, ∃ h : v ∈ ordFinset π b,
            perm π b.1 (palEquiv π b (σ (ordEquiv π b ⟨v, h⟩))).1 = c
        have hmono : badFrac (fun b2 : Ω₂ =>
              ∀ q ∈ W, ∃ z ∈ Tblk q.2, binOfPB perm (eBij.symm (bijO, b2)) π (q.2, z) = some q.1) ≤
            badFrac (fun b2 : Ω₂ => ∀ b ∈ Blks, P_b b (b2 b)) := by
          refine badFrac_mono fun b2 h b _ c hc => ?_
          rcases Finset.mem_image.mp hc with ⟨⟨c', b'⟩, hmem, hc'⟩
          rcases Finset.mem_filter.mp hmem with ⟨hqW, hb'⟩
          dsimp at hc' hb'; subst hc'; subst hb'
          rcases h (c', b') hqW with ⟨z, hzT, hbin⟩
          have hbin' : binOfPB perm (eBij.symm (bijO, b2)) π (b', z) = some c' := hbin
          unfold binOfPB at hbin'
          dsimp only at hbin'
          by_cases hv : z ∈ ordFinset π b'
          · rw [dif_pos hv, heBij_self b2 b'] at hbin'
            have hres : perm π b'.1 (palEquiv π b' (b2 b' (ordEquiv π b' ⟨z, hv⟩))).1 = c' := by
              injection hbin'
            exact ⟨z, hzT, hv, hres⟩
          · rw [dif_neg hv] at hbin'
            cases hbin'
        have hPb_le : ∀ b ∈ Blks, badFrac (P_b b) ≤ ((1 : ℝ) / 12) ^ (Cblk b).card := fun b hb => by
          rcases Finset.mem_image.mp hb with ⟨⟨c, b'⟩, hqW, rfl⟩
          rcases Finset.mem_biUnion.mp (hWsub hqW) with ⟨c', _, hcm⟩
          rcases Finset.mem_map.mp hcm with ⟨b'', hb'', heq⟩
          have hne_root : b' ≠ π.1 := witBlocks_ne_root π _ (by rw [← (Prod.mk.inj heq).2]; exact hb'')
          rcases badFrac_bij_subset_target perm π b' (Cblk b') (Tblk b') with hle | he
          · refine hle.trans (pow_le_pow_left₀
              (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) specP_pos_real.le)) ?_ _)
            have hu12 : 12 * u ≤ 3 * specP d0 := by omega
            have hTle : ((Tblk b').card : ℝ) ≤ u := by exact_mod_cast hTblk_le b'
            calc ((Tblk b').card : ℝ) / (3 * specP d0 : ℝ)
                ≤ (u : ℝ) / (3 * specP d0 : ℝ) :=
                  div_le_div_of_nonneg_right hTle (mul_nonneg (by norm_num) specP_pos_real.le)
              _ ≤ 1 / 12 := by
                  rw [div_le_div_iff₀ (mul_pos (by norm_num) specP_pos_real) (by norm_num)]
                  have h12 : (u : ℝ) * 12 ≤ (3 * specP d0 : ℝ) := by
                    have := Nat.cast_le (α := ℝ).mpr hu12
                    simp only [Nat.cast_mul, Nat.cast_ofNat] at this; linarith
                  linarith
          · exact (hne_root he).elim
        calc badFrac _ ≤ badFrac (fun b2 : Ω₂ => ∀ b ∈ Blks, P_b b (b2 b)) := hmono
          _ ≤ ∏ b ∈ Blks, ((1 : ℝ) / 12) ^ (Cblk b).card :=
              badFrac_pi_indep_le Blks P_b (fun _ _ => pow_nonneg (by norm_num) _) hPb_le
          _ = ((1 : ℝ) / 12) ^ W.card := by rw [Finset.prod_pow_eq_pow_sum, hCsum]
          _ ≤ ((1 : ℝ) / 12) ^ ((specQ d0 - 203) * u) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hWge
    _ = (Wset.card : ℝ) * ((1 : ℝ) / 12) ^ ((specQ d0 - 203) * u) := by simp
    _ ≤ ((2 : ℝ) ^ (specQ d0 * u)) * ((1 : ℝ) / 12) ^ ((specQ d0 - 203) * u) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hWset_card) (pow_nonneg (by norm_num) _)
    _ = _ := by rw [pow_mul, pow_mul, ← mul_pow, one_div, inv_pow, div_eq_mul_inv]


set_option maxRecDepth 2000 in
lemma badFrac_E5_lt : badFrac E5 < 1 / 16 := by
  classical
  let β : ℝ := (specS d0 : ℝ) * (1 + specS d0 * P0) * (2 : ℝ) ^ specQ d0 / (12 : ℝ) ^ (specQ d0 - 203)
  have hβ_nn : 0 ≤ β :=
    div_nonneg
      (mul_nonneg (mul_nonneg specS_pos_real.le (add_nonneg (by norm_num) (mul_nonneg specS_pos_real.le (Nat.cast_nonneg _))))
        (pow_nonneg (by norm_num) _))
      (pow_nonneg (by norm_num) _)
  have hP0_ge1 : (1 : ℝ) ≤ P0 := by
    have : 1 ≤ P0 := by decide
    exact_mod_cast this
  have hβ_lt_half : β < 1 / 2 := by
    have h := appendixA_bounds.2.2.2.2
    have : (P0 : ℝ) * (2 * β) < 1 / 16 := h
    nlinarith
  have hper_πu : ∀ (π : PhaseId) (u : ℕ), 1 ≤ u → u ≤ specP d0 / 4 →
      badFrac (fun ω : Ω =>
        ∃ U : Finset (Fin (specS d0)), U.card = u ∧
        ∃ B : Finset (PhaseId × Fin (specS d0)), B.card ≤ u ∧ (∀ p ∈ B, p.1 ≠ π) ∧
        (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB ω.2.1 ω.2.2 π c)).filter
          (fun v => ∃ p ∈ B, binOfPB ω.2.1 ω.2.2 p.1 v = some p.2)).card) ≤ β ^ u := by
    intro π u hu1 hu2
    let UTy := Fin u → Fin (specS d0)
    let BTy := Fin u → Option (PhaseId × Fin (specS d0))
    let toU : UTy → Finset (Fin (specS d0)) := fun f => Finset.univ.image f
    let toB : BTy → Finset (PhaseId × Fin (specS d0)) := fun g =>
      Finset.univ.biUnion fun i => match g i with | some p => {p} | none => ∅
    have htoB_le : ∀ g : BTy, (toB g).card ≤ u := fun g =>
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun _ : Fin u => (1 : ℕ)) fun i _ => by
        cases g i <;> simp)).trans (by simp)
    let P_ub : UTy × BTy → Ω → Prop := fun ⟨f, g⟩ ω =>
      (toU f).card = u ∧ (∀ p ∈ toB g, p.1 ≠ π) ∧
      (specQ d0 - 203) * u ≤ (((toU f).biUnion (fun c => witPB ω.2.1 ω.2.2 π c)).filter
        (fun v => ∃ p ∈ toB g, binOfPB ω.2.1 ω.2.2 p.1 v = some p.2)).card
    have hcov : ∀ ω : Ω,
        (∃ U : Finset (Fin (specS d0)), U.card = u ∧
          ∃ B : Finset (PhaseId × Fin (specS d0)), B.card ≤ u ∧ (∀ p ∈ B, p.1 ≠ π) ∧
          (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB ω.2.1 ω.2.2 π c)).filter
            (fun v => ∃ p ∈ B, binOfPB ω.2.1 ω.2.2 p.1 v = some p.2)).card) →
        ∃ fg ∈ (Finset.univ : Finset (UTy × BTy)), P_ub fg ω := by
      rintro ω ⟨U, hUc, B, hBc, hBf, hcard⟩
      let eU : Fin u ≃ U := (Equiv.cast (congrArg Fin hUc.symm)).trans U.equivFin.symm
      let f : UTy := fun i => (eU i).1
      have hfU : toU f = U := by
        ext c; simp only [toU, f, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eU i).2, fun hc => ⟨eU.symm ⟨c, hc⟩, by simp⟩⟩
      let eB := B.equivFin
      let g : BTy := fun i => if h : i.1 < B.card then some (eB.symm ⟨i.1, h⟩).1 else none
      have hgB : toB g = B := by
        ext p; simp only [toB, g, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩; split_ifs at hi with h
          · simp only [Finset.mem_singleton] at hi; exact hi ▸ (eB.symm ⟨i.1, h⟩).2
          · simp at hi
        · intro hp; let idx := eB ⟨p, hp⟩
          exact ⟨⟨idx.1, idx.2.trans_le hBc⟩, by rw [dif_pos idx.2]; simp [idx]⟩
      exact ⟨(f, g), Finset.mem_univ _, by rwa [hfU], by rwa [hgB], by rwa [hfU, hgB]⟩
    have hterm : ∀ fg : UTy × BTy, badFrac (P_ub fg) ≤
        ((2 : ℝ) ^ specQ d0 / (12 : ℝ) ^ (specQ d0 - 203)) ^ u := by
      rintro ⟨f, g⟩
      by_cases hok : (toU f).card = u ∧ (∀ p ∈ toB g, p.1 ≠ π)
      · exact (badFrac_mono fun ω h => h.2.2).trans
          (badFrac_E5_fixed π hu1 hu2 (toU f) hok.1 (toB g) (htoB_le g) hok.2)
      · rw [badFrac_false_eq_zero _ fun _ h => hok ⟨h.1, h.2.1⟩]
        exact pow_nonneg (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) _
    have hcard_ub : Nat.card (UTy × BTy) = (specS d0) ^ u * (1 + specS d0 * P0) ^ u := by
      have hP_nc : Nat.card PhaseId = P0 := Nat.card_eq_fintype_card.trans card_PhaseId
      change Nat.card ((Fin u → Fin (specS d0)) × (Fin u → Option (PhaseId × Fin (specS d0)))) = _
      rw [Nat.card_prod]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [natCard_fun_eq, Nat.card_fin, Nat.card_fin]
      · rw [natCard_fun_eq, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_option,
            ← Nat.card_eq_fintype_card, Nat.card_prod, hP_nc, Nat.card_fin]; ring
    calc badFrac _
        ≤ (Nat.card (UTy × BTy) : ℝ) * ((2 : ℝ) ^ specQ d0 / (12 : ℝ) ^ (specQ d0 - 203)) ^ u :=
          (badFrac_mono fun ω h => by rcases hcov ω h with ⟨fg, _, hfg⟩; exact ⟨fg, hfg⟩).trans
            (badFrac_union_univ_le P_ub hterm)
      _ = β ^ u := by
          rw [hcard_ub, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
              Nat.cast_mul, ← mul_pow, ← mul_pow]
          congr 1; simp only [β]; ring
  have hgeom : ∑ u ∈ Finset.Icc 1 (specP d0 / 4), β ^ u ≤ 2 * β := by
    have hmul : (1 - β) * ∑ u ∈ Finset.Icc 1 (specP d0 / 4), β ^ u ≤ β := by
      have hsub : ∀ N : ℕ, (1 - β) * ∑ u ∈ Finset.Icc 1 N, β ^ u ≤ β := fun N => by
        induction N with
        | zero => simp [hβ_nn]
        | succ N ih =>
          by_cases hN : N = 0
          · subst hN; simp; nlinarith
          · have hsplit : ∑ u ∈ Finset.Icc 1 (N + 1), β ^ u = (∑ u ∈ Finset.Icc 1 N, β ^ u) + β ^ (N + 1) := by
              rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                  Finset.sum_insert (by simp)]
              ring
            have htel : ∀ M : ℕ, (1 - β) * ∑ u ∈ Finset.Icc 1 M, β ^ u = β - β ^ (M + 1) := fun M => by
              induction M with
              | zero => simp
              | succ M ihM =>
                rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                    Finset.sum_insert (by simp), mul_add, ihM]; ring
            rw [htel (N + 1)]; linarith [pow_nonneg hβ_nn (N + 2)]
      exact hsub (specP d0 / 4)
    nlinarith
  have hsum_abs : ∀ {Ph : Type} [Fintype Ph] {M : ℕ} (ev : Ph → ℕ → Ω → Prop)
      (hper : ∀ π u, 1 ≤ u → u ≤ M → badFrac (ev π u) ≤ β ^ u),
      badFrac (fun ω => ∃ π : Ph, ∃ u : ℕ, 1 ≤ u ∧ u ≤ M ∧ ev π u ω) ≤
      (Fintype.card Ph : ℝ) * ∑ u ∈ Finset.Icc 1 M, β ^ u := by
    intro Ph _ M ev hper
    let I := (Finset.univ : Finset Ph) ×ˢ Finset.Icc 1 M
    have hcv : ∀ ω : Ω, (∃ π : Ph, ∃ u : ℕ, 1 ≤ u ∧ u ≤ M ∧ ev π u ω) →
        ∃ idx ∈ I, ev idx.1 idx.2 ω := by
      rintro ω ⟨π, u, hu1, hu2, h⟩
      exact ⟨(π, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hu1, hu2⟩⟩, h⟩
    calc badFrac _ ≤ ∑ idx ∈ I, badFrac (ev idx.1 idx.2) :=
          (badFrac_mono hcv).trans (badFrac_union_le I fun idx => ev idx.1 idx.2)
      _ ≤ ∑ idx ∈ I, β ^ idx.2 :=
          Finset.sum_le_sum fun ⟨π, u⟩ h =>
            hper π u (Finset.mem_Icc.mp (Finset.mem_product.mp h).2).1
              (Finset.mem_Icc.mp (Finset.mem_product.mp h).2).2
      _ = (Fintype.card Ph : ℝ) * ∑ u ∈ Finset.Icc 1 M, β ^ u := by
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : badFrac E5 ≤ (P0 : ℝ) * (2 * β) := by
    have hs := hsum_abs (Ph := PhaseId) (M := specP d0 / 4)
      (fun π u ω =>
        ∃ U : Finset (Fin (specS d0)), U.card = u ∧
        ∃ B : Finset (PhaseId × Fin (specS d0)), B.card ≤ u ∧ (∀ p ∈ B, p.1 ≠ π) ∧
        (specQ d0 - 203) * u ≤ ((U.biUnion (fun c => witPB ω.2.1 ω.2.2 π c)).filter
          (fun v => ∃ p ∈ B, binOfPB ω.2.1 ω.2.2 p.1 v = some p.2)).card)
      hper_πu
    rw [card_PhaseId] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _))
  exact h1.trans_lt appendixA_bounds.2.2.2.2

end MainConstruction

end Mod_MainC

section Mod_MainD

open SimpleGraph Finset
open scoped Classical

section MainConstruction

theorem exists_good_omega : ∃ ω : Ω, ¬ E1 ω ∧ ¬ E2 ω ∧ ¬ E3 ω ∧ ¬ E4 ω ∧ ¬ E5 ω := by
  haveI : Nonempty Ω := ⟨(fun _ => false, fun _ _ => Equiv.refl _, fun _ _ => Equiv.refl _)⟩
  exact exists_good_of_sum_lt_one (by
    linarith [badFrac_E1_lt, badFrac_E2_lt, badFrac_E3_lt, badFrac_E4_lt, badFrac_E5_lt])

/-! ### Section 6.1: Deterministic counting ⇒ `PhaseData d0 m0 d0_ge4` -/

private lemma filter_card_eq_natCard_d {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card = Nat.card {x : α // x ∈ s ∧ P x} := by
  rw [← Fintype.card_coe (s.filter P), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1, Finset.mem_filter.mp x.2⟩
      invFun := fun y => ⟨y.1, Finset.mem_filter.mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma filter_card_indep_dec {α : Type*} (s : Finset α) (P : α → Prop)
    {d1 d2 : DecidablePred P} :
    (@Finset.filter α P d1 s).card = (@Finset.filter α P d2 s).card :=
  (@filter_card_eq_natCard_d α s P d1).trans (@filter_card_eq_natCard_d α s P d2).symm

private lemma univ_filter_card_eq_natCard_d {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype P, Nat.card_eq_fintype_card]

private lemma hbin_inter_abs {V Ph Cl Bl : Type} [Fintype V] [DecidableEq Bl]
    (blk : V → Bl) (bin : Ph → V → Option Cl)
    (hinj : ∀ p u v c, bin p u = some c → bin p v = some c → blk u = blk v → u = v)
    (hno : ¬ ∃ (p1 : Ph) (c1 : Cl) (v : V) (B : Finset Bl), B.card = 32 ∧ blk v ∉ B ∧
      ∀ b ∈ B, ∃ w : V, blk w = b ∧ bin p1 w = some c1 ∧
        ∃ p2 : Ph, p2 ≠ p1 ∧ ∃ c2 : Cl, bin p2 w = some c2 ∧ bin p2 v = some c2)
    (p1 p2 : Ph) (c1 c2 : Cl) (hne : p1 ≠ p2) :
    Nat.card {v : V // bin p1 v = some c1 ∧ bin p2 v = some c2} ≤ 32 := by
  by_contra hgt; push Not at hgt
  have hgt' : 33 ≤ Fintype.card {v : V // bin p1 v = some c1 ∧ bin p2 v = some c2} := by
    rwa [← Nat.card_eq_fintype_card]
  rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset {v : V // bin p1 v = some c1 ∧ bin p2 v = some c2}))
    (n := 33) (by rw [Finset.card_univ]; exact hgt') with ⟨T, _, hTcard⟩
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨v, hvT⟩
  let T' := T.erase v
  have hT'card : T'.card = 32 := by rw [Finset.card_erase_of_mem hvT, hTcard]
  let B := T'.image (fun x => blk x.1)
  have hBcard : B.card = 32 := by
    rw [Finset.card_image_of_injOn, hT'card]
    intro a _ b _ heq
    exact Subtype.ext (hinj p1 a.1 b.1 c1 a.2.1 b.2.1 heq)
  have hvB : blk v.1 ∉ B := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨w, hwT', heq⟩
    exact (Finset.ne_of_mem_erase hwT') (Subtype.ext (hinj p1 w.1 v.1 c1 w.2.1 v.2.1 heq))
  exact hno ⟨p1, c1, v.1, B, hBcard, hvB, fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    exact ⟨w.1, rfl, w.2.1, p2, hne.symm, c2, w.2.2, v.2.2⟩⟩

private lemma sum_card_bins_le_abs {Ph Cl ι : Type} [Fintype Ph] [DecidableEq Ph] [DecidableEq Cl]
    (L : Finset ι) (pOf : ι → Option (Ph × Cl)) (A : Ph → Finset Cl)
    (hA : ∀ p c, c ∈ A p → ∃ a ∈ L, pOf a = some (p, c)) :
    (∑ p : Ph, (A p).card) ≤ L.card := by
  let fEmb : (p : Ph) → Cl ↪ Ph × Cl := fun p => ⟨fun c => (p, c), fun _ _ h => (Prod.mk.inj h).2⟩
  have hbi : (Finset.univ : Finset Ph).biUnion (fun p => (A p).map (fEmb p)) ⊆
      L.biUnion (fun a => match pOf a with | some q => {q} | none => ∅) := by
    rintro ⟨p, c⟩ hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨p', _, h'⟩
    rw [Finset.mem_map] at h'
    rcases h' with ⟨c', hc', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases hA p' c' hc' with ⟨a, haL, hpa⟩
    exact Finset.mem_biUnion.mpr ⟨a, haL, by rw [hpa]; exact Finset.mem_singleton_self _⟩
  calc ∑ p : Ph, (A p).card
      = ((Finset.univ : Finset Ph).biUnion (fun p => (A p).map (fEmb p))).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p _ => (Finset.card_map (fEmb p)).symm
        · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
          exact hab (Prod.mk.inj h).1.symm
    _ ≤ (L.biUnion (fun a => match pOf a with | some q => {q} | none => ∅)).card := Finset.card_le_card hbi
    _ ≤ L.card := (Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun a _ => by cases pOf a <;> simp)).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])

set_option maxRecDepth 2000 in
theorem exists_phaseData_d0 : Nonempty (PhaseData d0 m0 d0_ge4) := by
  classical
  rcases exists_good_omega with ⟨⟨tp, perm, bij⟩, hE1, hE2, hE3, hE4, hE5⟩
  -- Transport BlockId ↔ Fin m0 via blockEquiv
  let bOf : Fin m0 × SpecIdx d0 → PhaseId := fun π => (blockEquiv π.1, π.2)
  let vOf : Fin m0 × BlockV d0 → FV0 := fun v => (blockEquiv v.1, v.2)
  have hbInj : Function.Injective bOf := fun a b h =>
    Prod.ext (blockEquiv.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hvBij : Function.Bijective vOf :=
    ⟨fun a b h => Prod.ext (blockEquiv.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2,
     fun ⟨b, z⟩ => ⟨(blockEquiv.symm b, z), by simp [vOf]⟩⟩
  let bin0 : PhaseId → FV0 → Option (Fin (specS d0)) := binOfPB perm bij
  let wit0 : PhaseId → Fin (specS d0) → Finset FV0 := witPB perm bij
  let F0 : SimpleGraph FV0 := {
    Adj := fun u v => u ≠ v ∧ ∀ π c, ¬ (bin0 π u = some c ∧ bin0 π v = some c)
    symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun π c ⟨h1, h2⟩ => h π c ⟨h2, h1⟩⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  -- Distinct vertices in the same block are always adjacent in F0
  have hadj_same_blk : ∀ u v : FV0, u ≠ v → u.1 = v.1 → F0.Adj u v := fun u v hne hblk =>
    ⟨hne, fun π c ⟨h1, h2⟩ => hne (binOfPB_inj_block perm bij π u v c h1 h2 hblk)⟩
  -- Recognition property 1: bin intersections ≤ 32
  have hbin_inter : ∀ π₁ π₂ : PhaseId, ∀ c₁ c₂ : Fin (specS d0), π₁ ≠ π₂ →
      Nat.card {v : FV0 // bin0 π₁ v = some c₁ ∧ bin0 π₂ v = some c₂} ≤ 32 :=
    hbin_inter_abs Prod.fst bin0 (binOfPB_inj_block perm bij) hE2
  -- Recognition property 2: if stable set K has ≥ 32 members in bin (π, c), then K ⊆ bin (π, c)
  have hstable_sub_bin : ∀ (K : Finset FV0) (π : PhaseId) (c : Fin (specS d0)),
      (∀ u ∈ K, ∀ v ∈ K, ¬ F0.Adj u v) →
      32 ≤ (K.filter (fun w => bin0 π w = some c)).card →
      ∀ v ∈ K, bin0 π v = some c := by
    intro K π c hst h32 v hvK
    by_contra hnv
    rcases Finset.exists_subset_card_eq h32 with ⟨T, hTK, hTcard⟩
    let B := T.image Prod.fst
    have hBcard : B.card = 32 := by
      rw [Finset.card_image_of_injOn, hTcard]
      intro a ha b hb heq
      exact binOfPB_inj_block perm bij π a b c (Finset.mem_filter.mp (hTK ha)).2 (Finset.mem_filter.mp (hTK hb)).2 heq
    have hvB : v.1 ∉ B := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨w, hwT, heq⟩
      have hvw : v ≠ w := fun h => hnv (h ▸ (Finset.mem_filter.mp (hTK hwT)).2)
      exact hst v hvK w (Finset.mem_filter.mp (hTK hwT)).1 (hadj_same_blk v w hvw heq.symm)
    apply hE2
    refine ⟨π, c, v, B, hBcard, hvB, fun b hb => ?_⟩
    rcases Finset.mem_image.mp hb with ⟨w, hwT, rfl⟩
    have hwK := (Finset.mem_filter.mp (hTK hwT)).1
    have hwc := (Finset.mem_filter.mp (hTK hwT)).2
    have hvw : w ≠ v := fun h => hnv (h ▸ hwc)
    have hna : ¬ F0.Adj w v := hst w hwK v hvK
    have hex : ∃ π' c', bin0 π' w = some c' ∧ bin0 π' v = some c' := by
      by_contra hno; push Not at hno
      exact hna ⟨hvw, fun π' c' ⟨h1, h2⟩ => hno π' c' h1 h2⟩
    rcases hex with ⟨π', c', h1, h2⟩
    have hne : π' ≠ π := fun he => by
      subst he; rw [hwc] at h1; exact hnv (Option.some.inj h1 ▸ h2)
    exact ⟨w, rfl, hwc, π', hne, c', h1, h2⟩
  -- Recognition property 3: every stable set K of size ≥ 200 lies in a unique bin (π, c)
  have hlarge_bin : ∀ K : Finset FV0,
      (∀ u ∈ K, ∀ v ∈ K, ¬ F0.Adj u v) → 200 ≤ K.card →
      ∃! p : PhaseId × Fin (specS d0), ∀ v ∈ K, bin0 p.1 v = some p.2 := by
    intro K hst h200
    -- First show ∃ (π, c) with 32 ≤ |K ∩ bin(π, c)| (else contradicts ¬ E3!)
    have hex32 : ∃ π : PhaseId, ∃ c : Fin (specS d0), 32 ≤ (K.filter (fun w => bin0 π w = some c)).card := by
      by_contra hno; push Not at hno
      rcases Finset.exists_subset_card_eq h200 with ⟨K0, hK0K, hK0c⟩
      let eK : Fin 200 ≃ K0 := (Equiv.cast (congrArg Fin hK0c.symm)).trans K0.equivFin.symm
      let v : Fin 200 → FV0 := fun i => (eK i).1
      have hinj : Function.Injective (fun i => (v i).1) := fun i j heq => by
        by_contra hne
        have hne_v : v i ≠ v j := fun h => hne (eK.injective (Subtype.ext h))
        exact hst (v i) (hK0K (eK i).2) (v j) (hK0K (eK j).2) (hadj_same_blk _ _ hne_v heq)
      have hT_ex : ∀ i : Fin 200, ∃ T : Finset PhaseId, T.card = reqPh i.1 ∧
          ∀ π ∈ T, ∃ j : Fin 200, j.1 < i.1 ∧ sharesBin perm bij π (v j) (v i) := fun i => by
        obtain ⟨Prev, hPrev_iff⟩ : ∃ Prev : Finset (Fin 200), ∀ j, j ∈ Prev ↔ j.1 < i.1 :=
          ⟨Finset.univ.filter (fun j : Fin 200 => j.1 < i.1), fun j => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
        obtain ⟨Ph, hPh_iff⟩ : ∃ Ph : Finset PhaseId, ∀ π, π ∈ Ph ↔ ∃ j ∈ Prev, sharesBin perm bij π (v j) (v i) :=
          ⟨Finset.univ.filter (fun π => ∃ j ∈ Prev, sharesBin perm bij π (v j) (v i)),
            fun π => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
        have hcovP : Prev ⊆ Ph.biUnion (fun π => Prev.filter (fun j => sharesBin perm bij π (v j) (v i))) := by
          intro j hj
          have hne_v : v j ≠ v i := fun h => by
            have : j.1 = i.1 := congrArg Fin.val (eK.injective (Subtype.ext h))
            have := (hPrev_iff j).mp hj; omega
          have hna := hst (v j) (hK0K (eK j).2) (v i) (hK0K (eK i).2)
          have hex : ∃ π c, bin0 π (v j) = some c ∧ bin0 π (v i) = some c := by
            by_contra h'
            exact hna ⟨hne_v, fun π c ⟨h1, h2⟩ => h' ⟨π, c, h1, h2⟩⟩
          obtain ⟨π, c, h1, h2⟩ := hex
          exact Finset.mem_biUnion.mpr ⟨π, (hPh_iff π).mpr ⟨j, hj, c, h1, h2⟩,
            by rw [Finset.mem_filter]; exact ⟨hj, c, h1, h2⟩⟩
        have hfib_le : ∀ π ∈ Ph, (Prev.filter (fun j => sharesBin perm bij π (v j) (v i))).card ≤ 31 := fun π _ => by
          cases hbi : bin0 π (v i) with
          | none =>
            have : Prev.filter (fun j => sharesBin perm bij π (v j) (v i)) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              rintro _ ⟨c, _, h2⟩; simp [bin0] at hbi; rw [hbi] at h2; cases h2
            simp [this]
          | some c =>
            have hle : (Prev.filter (fun j => sharesBin perm bij π (v j) (v i))).card ≤
                ((K.erase (v i)).filter (fun w => bin0 π w = some c)).card := by
              refine Finset.card_le_card_of_injOn v ?_ (fun a _ b _ h => eK.injective (Subtype.ext h))
              intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨c', h1, h2⟩
              have hcc : c' = c := Option.some.inj (h2.symm.trans hbi)
              have hjlt := (hPrev_iff j).mp (Finset.mem_filter.mp hj).1
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg Fin.val (eK.injective (Subtype.ext h)); omega, hK0K (eK j).2⟩, hcc ▸ h1⟩
            have hlt := hno π c
            have her : ((K.erase (v i)).filter (fun w => bin0 π w = some c)).card + 1 =
                (K.filter (fun w => bin0 π w = some c)).card := by
              have : K.filter (fun w => bin0 π w = some c) =
                  insert (v i) ((K.erase (v i)).filter (fun w => bin0 π w = some c)) := by
                ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                by_cases h : w = v i
                · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hK0K (eK i).2, hbi⟩⟩
                · simp [h]
              rw [this, Finset.card_insert_of_notMem (by simp)]
            omega
        have hPrev_card : Prev.card = i.1 := by
          let eP : Prev ≃ Fin i.1 := {
            toFun := fun x => ⟨x.1.1, (hPrev_iff x.1).mp x.2⟩
            invFun := fun k => ⟨⟨k.1, k.2.trans i.2⟩, (hPrev_iff _).mpr k.2⟩
            left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
            right_inv := fun _ => Fin.ext rfl
          }
          rw [← Fintype.card_coe Prev, Fintype.card_congr eP, Fintype.card_fin]
        have hPh_ge : reqPh i.1 ≤ Ph.card := by
          have hmul : i.1 ≤ Ph.card * 31 := by
            calc i.1 = Prev.card := hPrev_card.symm
              _ ≤ ∑ π ∈ Ph, (Prev.filter (fun j => sharesBin perm bij π (v j) (v i))).card :=
                  (Finset.card_le_card hcovP).trans Finset.card_biUnion_le
              _ ≤ ∑ _π ∈ Ph, 31 := Finset.sum_le_sum hfib_le
              _ = Ph.card * 31 := by simp
          simp only [reqPh]; omega
        rcases Finset.exists_subset_card_eq hPh_ge with ⟨T, hTPh, hTc⟩
        refine ⟨T, hTc, fun π hπ => ?_⟩
        rcases (hPh_iff π).mp (hTPh hπ) with ⟨j, hj, hsh⟩
        exact ⟨j, (hPrev_iff j).mp hj, hsh⟩
      exact hE3 ⟨v, hinj, hT_ex⟩
    rcases hex32 with ⟨π, c, h32⟩
    have hsub : ∀ v ∈ K, bin0 π v = some c := hstable_sub_bin K π c hst h32
    refine ⟨(π, c), hsub, fun ⟨π', c'⟩ hsub' => ?_⟩
    by_cases hπ : π' = π
    · subst hπ
      rcases Finset.card_pos.mp (by omega : 0 < K.card) with ⟨v, hv⟩
      exact Prod.ext rfl (Option.some.inj ((hsub' v hv).symm.trans (hsub v hv)))
    · have hle := hbin_inter π π' c c' (Ne.symm hπ)
      have hge : 200 ≤ Nat.card {v : FV0 // bin0 π v = some c ∧ bin0 π' v = some c'} := by
        have hsubK : ∀ v ∈ K, bin0 π v = some c ∧ bin0 π' v = some c' := fun v hv => ⟨hsub v hv, hsub' v hv⟩
        refine h200.trans ?_
        rw [← Fintype.card_coe K, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective (fun x : K => ⟨x.1, hsubK x.1 x.2⟩)
          (fun x y hxy => Subtype.ext (by injection hxy))
      omega
  -- Display coloring of F0 for any phase π
  have hdisp_col : ∀ π : PhaseId, F0.Colorable (specT d0) := fun π => by
    have hs_le : specS d0 ≤ specT d0 := by simp [specS, specT]; omega
    let Sπ := specSet d0 (by decide) π.2
    let eS : Sπ ≃ Fin (specP d0) := Sπ.equivFin.trans (Equiv.cast (congrArg Fin (specSet_card d0 (by decide) π.2)))
    refine ⟨⟨fun v =>
      if h : v.1 = π.1 ∧ v.2 ∈ Sπ then
        ⟨specS d0 + (eS ⟨v.2, h.2⟩).1, by have := (eS ⟨v.2, h.2⟩).2; simp only [specT, specS]; omega⟩
      else
        match hb : bin0 π v with
        | some c => ⟨c.1, c.2.trans_le hs_le⟩
        | none => absurd ((binOfPB_none_iff perm bij π v).mp hb) h,
      fun {u v} huv heq => ?_⟩⟩
    by_cases hu : u.1 = π.1 ∧ u.2 ∈ Sπ <;> by_cases hv : v.1 = π.1 ∧ v.2 ∈ Sπ
    · simp only [dif_pos hu, dif_pos hv] at heq
      have h1 : (eS ⟨u.2, hu.2⟩).1 = (eS ⟨v.2, hv.2⟩).1 := by
        have := Fin.mk.inj heq; omega
      have h2 : u.2 = v.2 := congrArg Subtype.val (eS.injective (Fin.ext h1))
      exact huv.1 (Prod.ext (hu.1.trans hv.1.symm) h2)
    · simp only [dif_pos hu, dif_neg hv] at heq
      split at heq
      · rename_i c _; have := Fin.mk.inj heq; have := c.2; omega
      · rename_i hb; exact hv ((binOfPB_none_iff perm bij π v).mp hb)
    · simp only [dif_neg hu, dif_pos hv] at heq
      split at heq
      · rename_i c _; have := Fin.mk.inj heq; have := c.2; omega
      · rename_i ha; exact hu ((binOfPB_none_iff perm bij π u).mp ha)
    · simp only [dif_neg hu, dif_neg hv] at heq
      split at heq
      · rename_i ca ha
        split at heq
        · rename_i cb hb
          have hcc : ca = cb := Fin.ext (Fin.mk.inj heq)
          exact huv.2 π ca ⟨ha, hcc ▸ hb⟩
        · rename_i hb; exact hv ((binOfPB_none_iff perm bij π v).mp hb)
      · rename_i ha; exact hu ((binOfPB_none_iff perm bij π u).mp ha)
  -- Core Section 6.1 counting lemma for any coloring with k ≤ specT d0 colors
  have hcount : ∀ {k : ℕ} (hk : k ≤ specT d0) (col : F0.Coloring (Fin k)),
      specT d0 ≤ k ∧
      ∃ π : PhaseId, ∃ Lπ : Fin (specS d0) → Fin k,
        (∀ c v, col v = Lπ c → bin0 π v = some c) ∧
        (∀ c, ∀ v ∈ wit0 π c, col v = Lπ c) ∧
        (∀ u v, u.1 = π.1 → u.2 ∈ specSet d0 (by decide) π.2 →
          v.1 = π.1 → v.2 ∈ specSet d0 (by decide) π.2 → u ≠ v → col u ≠ col v) ∧
        (∀ u c, u.1 = π.1 → u.2 ∈ specSet d0 (by decide) π.2 → col u ≠ Lπ c) := by
    intro k hk col
    obtain ⟨K, hK_iff⟩ : ∃ K : Fin k → Finset FV0, ∀ a v, v ∈ K a ↔ col v = a :=
      ⟨fun a => Finset.univ.filter (fun v => col v = a),
        fun a v => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
    have hKst : ∀ a, ∀ u ∈ K a, ∀ v ∈ K a, ¬ F0.Adj u v := fun a u hu v hv hadj =>
      col.valid hadj (((hK_iff a u).mp hu).trans ((hK_iff a v).mp hv).symm)
    obtain ⟨L, hL_iff⟩ : ∃ L : Finset (Fin k), ∀ a, a ∈ L ↔ 200 ≤ (K a).card :=
      ⟨Finset.univ.filter (fun a => 200 ≤ (K a).card),
        fun a => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
    have hLbin : ∀ a ∈ L, ∃! p : PhaseId × Fin (specS d0), ∀ v ∈ K a, bin0 p.1 v = some p.2 :=
      fun a ha => hlarge_bin (K a) (hKst a) ((hL_iff a).mp ha)
    let pOf : Fin k → Option (PhaseId × Fin (specS d0)) := fun a =>
      if ha : a ∈ L then some (Classical.choose (hLbin a ha)) else none
    obtain ⟨A, hA_iff⟩ : ∃ A : PhaseId → Finset (Fin (specS d0)), ∀ π c, c ∈ A π ↔ ∃ a ∈ L, pOf a = some (π, c) :=
      ⟨fun π => Finset.univ.filter (fun c => ∃ a ∈ L, pOf a = some (π, c)),
        fun π c => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
    have hAsum : (∑ π : PhaseId, (A π).card) ≤ 10 * specP d0 :=
      (sum_card_bins_le_abs L pOf A (fun p c hc => (hA_iff p c).mp hc)).trans
        ((Finset.card_le_univ L).trans ((Fintype.card_fin k).le.trans hk))
    have huncov : (Finset.univ.filter (fun v : FV0 =>
        ∀ π : PhaseId, ∀ c ∈ A π, bin0 π v ≠ some c)).card ≤ 2000 * specP d0 := by
      obtain ⟨Small, hSmall_iff⟩ : ∃ Small : Finset (Fin k), ∀ a, a ∈ Small ↔ (K a).card < 200 :=
        ⟨Finset.univ.filter (fun a : Fin k => (K a).card < 200),
          fun a => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
      have hmem_small : ∀ v : FV0, (∀ π c, c ∈ A π → bin0 π v ≠ some c) → v ∈ Small.biUnion K := by
        intro v hv_mem
        have hvK : v ∈ K (col v) := (hK_iff (col v) v).mpr rfl
        refine Finset.mem_biUnion.mpr ⟨col v, (hSmall_iff (col v)).mpr ?_, hvK⟩
        by_contra hge; push Not at hge
        have hL : col v ∈ L := (hL_iff (col v)).mpr hge
        let p := Classical.choose (hLbin (col v) hL)
        have hbin := (Classical.choose_spec (hLbin (col v) hL)).1 v hvK
        have hcA : p.2 ∈ A p.1 := (hA_iff p.1 p.2).mpr ⟨col v, hL, by dsimp only [pOf]; rw [dif_pos hL]⟩
        exact hv_mem p.1 p.2 hcA hbin
      have hle_bi : (Finset.univ.filter (fun v : FV0 => ∀ π c, c ∈ A π → bin0 π v ≠ some c)).card ≤
          (Small.biUnion K).card := by
        rw [univ_filter_card_eq_natCard_d, ← Fintype.card_coe (Small.biUnion K), ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective (fun x => ⟨x.1, hmem_small x.1 x.2⟩)
          (fun x y hxy => Subtype.ext (by injection hxy))
      calc _ ≤ ∑ a ∈ Small, (K a).card := hle_bi.trans Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ Small, 199 := Finset.sum_le_sum fun a ha => by have := (hSmall_iff a).mp ha; omega
        _ = Small.card * 199 := by simp
        _ ≤ k * 199 := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ Small)
        _ ≤ 2000 * specP d0 := by
          have hk' : k ≤ 10 * specP d0 := by
            simp only [specT] at hk; omega
          calc k * 199 ≤ (10 * specP d0) * 199 := Nat.mul_le_mul_right _ hk'
            _ ≤ 2000 * specP d0 := by omega
    -- By ¬ E4, some phase π has > s0 - p0/4 represented bins!
    have hexπ : ∃ π : PhaseId, specS d0 - specP d0 / 4 < (A π).card := by
      by_contra hno; push Not at hno
      exact hE4 ⟨A, hAsum, hno, huncov⟩
    rcases hexπ with ⟨π, hAπ_gt⟩
    let u := specS d0 - (A π).card
    have hAπ_le : (A π).card ≤ specS d0 := by simpa using Finset.card_le_univ (A π)
    have hu_lt : u < specP d0 / 4 := by omega
    -- Each represented bin c ∈ A π has a chosen color Lπ0 c ∈ L (all distinct!)
    let Lπ_set : Finset (Fin k) := Finset.univ.filter (fun a => ∃ c ∈ A π, pOf a = some (π, c))
    have hLπ_sub : Lπ_set ⊆ L := fun a ha => by
      rcases (Finset.mem_filter.mp ha).2 with ⟨c, _, hpa⟩
      by_contra hnl; dsimp only [pOf] at hpa; rw [dif_neg hnl] at hpa; cases hpa
    have hspec_pos_p : 0 < specP d0 := Nat.pow_pos (by decide)
    have hAπ_pos : 0 < (A π).card := by
      have : specP d0 / 4 < specS d0 := by simp only [specS]; omega
      omega
    have hk_pos : 0 < k := by
      rcases Finset.card_pos.mp hAπ_pos with ⟨c0, hc0⟩
      rcases (hA_iff π c0).mp hc0 with ⟨a0, _, _⟩
      exact a0.pos
    have hLπ_card : (A π).card ≤ Lπ_set.card := by
      refine Finset.card_le_card_of_injOn
        (fun c => if hc : c ∈ A π then Classical.choose ((hA_iff π c).mp hc) else ⟨0, hk_pos⟩) ?_ ?_
      · intro c hc
        have hc' : c ∈ A π := Finset.mem_coe.mp hc
        dsimp only; rw [dif_pos hc']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc', (Classical.choose_spec ((hA_iff π c).mp hc')).2⟩
      · intro c1 hc1 c2 hc2 heq
        have hc1' : c1 ∈ A π := Finset.mem_coe.mp hc1
        have hc2' : c2 ∈ A π := Finset.mem_coe.mp hc2
        dsimp only at heq; rw [dif_pos hc1', dif_pos hc2'] at heq
        have h1 := (Classical.choose_spec ((hA_iff π c1).mp hc1')).2
        have h2 := (Classical.choose_spec ((hA_iff π c2).mp hc2')).2
        rw [heq] at h1
        exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).2
    -- Special vertices of π take specP d0 distinct colors disjoint from Lπ_set!
    let Sπ_v : Finset FV0 := (specSet d0 (by decide) π.2).map ⟨fun z => (π.1, z), fun _ _ h => (Prod.mk.inj h).2⟩
    let SpecCol : Finset (Fin k) := Sπ_v.image col
    have hSpec_card : SpecCol.card = specP d0 := by
      rw [Finset.card_image_of_injOn, Finset.card_map, specSet_card d0 (by decide)]
      intro x hx y hy heq
      by_contra hne
      rcases Finset.mem_map.mp hx with ⟨zx, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨zy, _, rfl⟩
      exact col.valid (hadj_same_blk _ _ hne rfl) heq
    have hdisj_LS : Disjoint Lπ_set SpecCol := by
      rw [Finset.disjoint_left]; intro a haL haS
      rcases (Finset.mem_filter.mp haL).2 with ⟨c, _, hpa⟩
      rcases Finset.mem_image.mp haS with ⟨x, hxS, hcolx⟩
      rcases Finset.mem_map.mp hxS with ⟨z, hz, rfl⟩
      have ha_in_L : a ∈ L := hLπ_sub haL
      simp only [pOf, dif_pos ha_in_L] at hpa
      have hbin := (Classical.choose_spec (hLbin a ha_in_L)).1 (π.1, z) ((hK_iff a (π.1, z)).mpr hcolx)
      rw [Option.some.inj hpa] at hbin
      have hnone := (binOfPB_none_iff perm bij π (π.1, z)).mpr ⟨rfl, hz⟩
      rw [show bin0 π (π.1, z) = none from hnone] at hbin; cases hbin
    let Rem : Finset (Fin k) := Finset.univ \ (Lπ_set ∪ SpecCol)
    have hRem_card : Rem.card ≤ u := by
      have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Lπ_set ∪ SpecCol))
      rw [Finset.card_union_of_disjoint hdisj_LS, hSpec_card, Finset.card_univ, Fintype.card_fin] at htot
      change Rem.card + (Lπ_set.card + specP d0) = k at htot
      have hsp : specS d0 + specP d0 = specT d0 := by simp only [specS, specT]; omega
      omega
    -- Show u = 0 using ¬ E5!
    have hu0 : u = 0 := by
      by_contra hpos
      have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hpos
      let U : Finset (Fin (specS d0)) := Finset.univ \ A π
      have hUc : U.card = u := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let B : Finset (PhaseId × Fin (specS d0)) :=
        (Rem.filter (fun a => ∃ p, pOf a = some p ∧ p.1 ≠ π)).biUnion
          (fun a => match pOf a with | some p => {p} | none => ∅)
      have hBc : B.card ≤ u :=
        ((Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun a _ => by cases pOf a <;> simp)).trans
          (by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact Finset.card_filter_le Rem _)).trans hRem_card
      have hBf : ∀ p ∈ B, p.1 ≠ π := fun p hp => by
        rcases Finset.mem_biUnion.mp hp with ⟨a, ha, hmem⟩
        rcases (Finset.mem_filter.mp ha).2 with ⟨p', hpa, hne⟩
        simp only [hpa, Finset.mem_singleton] at hmem; rwa [hmem]
      -- Every witness of c ∈ U has color in Rem!
      let Wset := U.biUnion (fun c => wit0 π c)
      have hW_card : Wset.card = specQ d0 * u := by
        rw [Finset.card_biUnion]
        · calc ∑ c ∈ U, (wit0 π c).card = ∑ _c ∈ U, specQ d0 := Finset.sum_congr rfl fun c _ => witPB_card perm bij π c
            _ = specQ d0 * u := by rw [Finset.sum_const, hUc, smul_eq_mul, mul_comm]
        · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
          exact hne (Option.some.inj ((witPB_sub perm bij π c1 w h1).symm.trans (witPB_sub perm bij π c2 w h2)))
      have hW_rem : ∀ w ∈ Wset, col w ∈ Rem := fun w hw => by
        rcases Finset.mem_biUnion.mp hw with ⟨c, hcU, hww⟩
        have hbin := witPB_sub perm bij π c w hww
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with haL | haS
        · rcases (Finset.mem_filter.mp haL).2 with ⟨c', hc'A, hpa⟩
          have ha_in_L := hLπ_sub haL
          simp only [pOf, dif_pos ha_in_L] at hpa
          have hb' := (Classical.choose_spec (hLbin (col w) ha_in_L)).1 w ((hK_iff (col w) w).mpr rfl)
          rw [Option.some.inj hpa] at hb'
          have hcc : c = c' := Option.some.inj (hbin.symm.trans hb')
          exact (Finset.mem_sdiff.mp hcU).2 (hcc ▸ hc'A)
        · rcases Finset.mem_image.mp haS with ⟨x, hxS, hcolx⟩
          rcases Finset.mem_map.mp hxS with ⟨z, hz, rfl⟩
          have hne_wx : w ≠ (π.1, z) := fun h => by
            have := (binOfPB_none_iff perm bij π (π.1, z)).mpr ⟨rfl, hz⟩
            rw [h] at hbin; change binOfPB perm bij π (π.1, z) = some c at hbin; rw [this] at hbin; cases hbin
          have hadj : F0.Adj w (π.1, z) := ⟨hne_wx, fun π' c' ⟨h1, h2⟩ => by
            by_cases hπ' : π' = π
            · subst hπ'; change binOfPB perm bij π' (π'.1, z) = some c' at h2
              rw [(binOfPB_none_iff perm bij π' (π'.1, z)).mpr ⟨rfl, hz⟩] at h2; cases h2
            · have hblk : w.1 ∈ witBlocks π ((perm π π.1.1).symm c) := by
                rw [← witPB_blocks perm bij π c]; exact Finset.mem_image.mpr ⟨w, hww, rfl⟩
              have hr_eq : w.1.1 = π.1.1 := (witBlocks_mem_assign π _ hblk).1
              have hdisj := witBlocks_disj_other_phase hπ' ((perm π π.1.1).symm c) hblk
              unfold bin0 binOfPB at h1 h2; dsimp only at h1 h2
              by_cases h1o : w.2 ∈ ordFinset π' w.1
              · rw [dif_pos h1o] at h1
                by_cases h2o : z ∈ ordFinset π' π.1
                · rw [dif_pos h2o] at h2
                  have heq0 : perm π' w.1.1 (palEquiv π' w.1 (bij π' w.1 (ordEquiv π' w.1 ⟨w.2, h1o⟩))).1 =
                      perm π' π.1.1 (palEquiv π' π.1 (bij π' π.1 (ordEquiv π' π.1 ⟨z, h2o⟩))).1 :=
                    (Option.some.inj h1).trans (Option.some.inj h2).symm
                  rw [hr_eq] at heq0
                  have hval := (perm π' π.1.1).injective heq0
                  exact Finset.disjoint_left.mp hdisj (palEquiv π' π.1 _).2
                    (hval ▸ (palEquiv π' w.1 _).2)
                · rw [dif_neg h2o] at h2; cases h2
              · rw [dif_neg h1o] at h1; cases h1⟩
          exact col.valid hadj hcolx.symm
      -- Small colors in Rem take at most 199 * u witnesses
      let Wsmall := Wset.filter (fun w => col w ∉ L)
      have hWsmall_le : Wsmall.card ≤ 199 * u := by
        have hsub : Wsmall ⊆ (Rem.filter (fun a => a ∉ L)).biUnion K := fun w hw =>
          Finset.mem_biUnion.mpr ⟨col w, Finset.mem_filter.mpr ⟨hW_rem w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩,
            (hK_iff (col w) w).mpr rfl⟩
        calc Wsmall.card ≤ ∑ a ∈ Rem.filter (fun a => a ∉ L), (K a).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ Rem.filter (fun a => a ∉ L), 199 := Finset.sum_le_sum fun a ha => by
              have hnl := (Finset.mem_filter.mp ha).2; rw [hL_iff] at hnl; omega
          _ = (Rem.filter (fun a => a ∉ L)).card * 199 := by simp
          _ ≤ Rem.card * 199 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
          _ ≤ 199 * u := by rw [mul_comm]; exact Nat.mul_le_mul_left 199 hRem_card
      -- Remaining witnesses all lie in B!
      let Wfor := Wset.filter (fun w => col w ∈ L)
      have hWfor_sub : Wfor ⊆ Wset.filter (fun w => ∃ p ∈ B, bin0 p.1 w = some p.2) := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwW, hwL⟩
        have hwr := hW_rem w hwW
        let p := Classical.choose (hLbin (col w) hwL)
        have hpa : pOf (col w) = some p := by dsimp only [pOf]; rw [dif_pos hwL]
        have hpne : p.1 ≠ π := fun h => by
          have hpa' : pOf (col w) = some (π, p.2) := by rwa [show p = (π, p.2) from Prod.ext h rfl] at hpa
          have hcA : p.2 ∈ A π := (hA_iff π p.2).mpr ⟨col w, hwL, hpa'⟩
          exact (Finset.mem_sdiff.mp hwr).2 (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hcA, hpa'⟩)))
        have hpB : p ∈ B := Finset.mem_biUnion.mpr ⟨col w, Finset.mem_filter.mpr ⟨hwr, p, hpa, hpne⟩, by simp [hpa]⟩
        have hbin := (Classical.choose_spec (hLbin (col w) hwL)).1 w ((hK_iff (col w) w).mpr rfl)
        exact Finset.mem_filter.mpr ⟨hwW, p, hpB, hbin⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := Wset) (p := fun w => col w ∈ L)
      have hge : (specQ d0 - 203) * u ≤ (Wset.filter (fun w => ∃ p ∈ B, bin0 p.1 w = some p.2)).card := by
        have h1 : Wfor.card ≤ (Wset.filter (fun w => ∃ p ∈ B, bin0 p.1 w = some p.2)).card := Finset.card_le_card hWfor_sub
        have : specQ d0 * u - 199 * u ≤ Wfor.card := by change Wfor.card + Wsmall.card = Wset.card at hpart; omega
        have : (specQ d0 - 203) * u ≤ specQ d0 * u - 199 * u := by
          rw [Nat.sub_mul]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_right u (by decide)) _
        omega
      exact hE5 ⟨π, u, hu1, hu_lt.le, U, hUc, B, hBc, hBf, hge⟩
    -- Since u = 0, A π = univ, Lπ_set ∪ SpecCol = univ, and k = specT d0!
    have hAπ_full : A π = Finset.univ := Finset.eq_univ_of_card (A π) (by simp only [Fintype.card_fin]; omega)
    have hsp_t : specS d0 + specP d0 = specT d0 := by simp only [specS, specT]; omega
    have hAπ_eq : (A π).card = specS d0 := by omega
    have hge_t : specT d0 ≤ k := by
      have h1 := Finset.card_le_univ (Lπ_set ∪ SpecCol)
      rw [Finset.card_union_of_disjoint hdisj_LS, hSpec_card, Fintype.card_fin] at h1
      omega
    have hk_eq : k = specT d0 := le_antisymm hk hge_t
    have hLπ_eq : Lπ_set.card = specS d0 := by
      have h1 := Finset.card_le_univ (Lπ_set ∪ SpecCol)
      rw [Finset.card_union_of_disjoint hdisj_LS, hSpec_card, Fintype.card_fin] at h1
      omega
    have hRem_emp : Rem = ∅ := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Lπ_set ∪ SpecCol))
      rw [Finset.card_union_of_disjoint hdisj_LS, hSpec_card, Finset.card_univ, Fintype.card_fin, hLπ_eq] at h1
      exact Finset.card_eq_zero.mp (by omega)
    let Lπ : Fin (specS d0) → Fin k := fun c =>
      Classical.choose ((hA_iff π c).mp (by rw [hAπ_full]; exact Finset.mem_univ c))
    have hLπ_spec : ∀ c, Lπ c ∈ L ∧ pOf (Lπ c) = some (π, c) := fun c =>
      Classical.choose_spec ((hA_iff π c).mp (by rw [hAπ_full]; exact Finset.mem_univ c))
    have hLπ_bin : ∀ c v, col v = Lπ c → bin0 π v = some c := fun c v hv => by
      have ⟨hL1, hpa⟩ := hLπ_spec c
      simp only [pOf, dif_pos hL1] at hpa
      have hb := (Classical.choose_spec (hLbin (Lπ c) hL1)).1 v ((hK_iff (Lπ c) v).mpr hv)
      rwa [Option.some.inj hpa] at hb
    refine ⟨hge_t, π, Lπ, hLπ_bin, fun c v hvw => ?_, fun x y hx1 hx2 hy1 hy2 hne => ?_, fun x c hx1 hx2 heq => ?_⟩
    · -- Witness v ∈ wit0 π c must get color Lπ c!
      have hv_not_rem : col v ∉ Rem := by rw [hRem_emp]; simp
      have hv_in : col v ∈ Lπ_set ∪ SpecCol := by
        by_contra hn; exact hv_not_rem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
      rcases Finset.mem_union.mp hv_in with haL | haS
      · rcases (Finset.mem_filter.mp haL).2 with ⟨c', _, hpa'⟩
        have hbin_v := witPB_sub perm bij π c v hvw
        have hL1 := hLπ_sub haL
        simp only [pOf, dif_pos hL1] at hpa'
        have hb' := (Classical.choose_spec (hLbin (col v) hL1)).1 v ((hK_iff (col v) v).mpr rfl)
        rw [Option.some.inj hpa'] at hb'
        have hcc : c = c' := Option.some.inj (hbin_v.symm.trans hb')
        subst hcc
        have h1 := (hLπ_spec c).2; have h2 : pOf (col v) = some (π, c) := by dsimp only [pOf]; rw [dif_pos hL1, hpa']
        have hlinj : Function.Injective Lπ := fun c1 c2 h => by
          have := (hLπ_spec c1).2; rw [h] at this; exact (Prod.mk.inj (Option.some.inj (this.symm.trans (hLπ_spec c2).2))).2
        have hsurj : Finset.univ.image Lπ = Lπ_set := Finset.eq_of_subset_of_card_le
          (fun a ha => by rcases Finset.mem_image.mp ha with ⟨c1, _, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c1, by rw [hAπ_full]; exact Finset.mem_univ _, (hLπ_spec c1).2⟩)
          (by rw [Finset.card_image_of_injective _ hlinj, Finset.card_fin, hLπ_eq])
        rcases Finset.mem_image.mp (hsurj ▸ haL) with ⟨c1, _, hc1⟩
        have h1c := (hLπ_spec c1).2; rw [hc1, h2] at h1c
        rw [← hc1, (Prod.mk.inj (Option.some.inj h1c)).2]
      · rcases Finset.mem_image.mp haS with ⟨x, hxS, hcolx⟩
        rcases Finset.mem_map.mp hxS with ⟨z, hz, rfl⟩
        have hbin_v := witPB_sub perm bij π c v hvw
        have hne_vx : v ≠ (π.1, z) := fun h => by
          have := (binOfPB_none_iff perm bij π (π.1, z)).mpr ⟨rfl, hz⟩
          rw [h] at hbin_v; change binOfPB perm bij π (π.1, z) = some c at hbin_v; rw [this] at hbin_v; cases hbin_v
        have hadj : F0.Adj v (π.1, z) := ⟨hne_vx, fun π' c' ⟨h1, h2⟩ => by
          by_cases hπ' : π' = π
          · subst hπ'; change binOfPB perm bij π' (π'.1, z) = some c' at h2
            rw [(binOfPB_none_iff perm bij π' (π'.1, z)).mpr ⟨rfl, hz⟩] at h2; cases h2
          · have hblk : v.1 ∈ witBlocks π ((perm π π.1.1).symm c) := by
              rw [← witPB_blocks perm bij π c]; exact Finset.mem_image.mpr ⟨v, hvw, rfl⟩
            have hr_eq : v.1.1 = π.1.1 := (witBlocks_mem_assign π _ hblk).1
            have hdisj := witBlocks_disj_other_phase hπ' ((perm π π.1.1).symm c) hblk
            unfold bin0 binOfPB at h1 h2; dsimp only at h1 h2
            by_cases h1o : v.2 ∈ ordFinset π' v.1
            · rw [dif_pos h1o] at h1
              by_cases h2o : z ∈ ordFinset π' π.1
              · rw [dif_pos h2o] at h2
                have heq0 : perm π' v.1.1 (palEquiv π' v.1 (bij π' v.1 (ordEquiv π' v.1 ⟨v.2, h1o⟩))).1 =
                    perm π' π.1.1 (palEquiv π' π.1 (bij π' π.1 (ordEquiv π' π.1 ⟨z, h2o⟩))).1 :=
                  (Option.some.inj h1).trans (Option.some.inj h2).symm
                rw [hr_eq] at heq0
                have hval := (perm π' π.1.1).injective heq0
                exact Finset.disjoint_left.mp hdisj (palEquiv π' π.1 _).2
                  (hval ▸ (palEquiv π' v.1 _).2)
              · rw [dif_neg h2o] at h2; cases h2
            · rw [dif_neg h1o] at h1; cases h1⟩
        exact (col.valid hadj hcolx.symm).elim
    · exact col.valid (hadj_same_blk x y hne (hx1.trans hy1.symm))
    · have hb := hLπ_bin c x heq
      have hn := (binOfPB_none_iff perm bij π x).mpr ⟨hx1, hx2⟩
      rw [show bin0 π x = none from hn] at hb; cases hb
  -- Assemble PhaseData d0 m0 d0_ge4 by transporting along blockEquiv!
  let F : SimpleGraph (Fin m0 × BlockV d0) := {
    Adj := fun u v => F0.Adj (vOf u) (vOf v)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => F0.loopless.irrefl _ h⟩
  }
  let eG : F ≃g F0 := ⟨Equiv.ofBijective vOf hvBij, Iff.rfl⟩
  have hF0_crit : IsVtxCrit F0 (specT d0) := {
    two_le := by have := Nat.one_le_pow (d0 - 1) 3 (by decide); simp only [specT, specP]; omega
    col := hdisp_col (blockEquiv ⟨0, by simp only [m0, M0, D0, d0]; omega⟩, (Sum.inr (), 0))
    not_col := fun ⟨c⟩ => by
      have h := (hcount (by omega : specT d0 - 1 ≤ specT d0) c).1
      have : 2 ≤ specT d0 := by have := Nat.one_le_pow (d0 - 1) 3 (by decide); simp only [specT, specP]; omega
      omega
    del_vtx := fun z => by
      -- Choose a phase π rooted at z.1 with z.2 ∈ specSet (exists since any block z.1 has specSet covering BlockV!)
      have hσ : ∃ σ : SpecIdx d0, z.2 ∈ specSet d0 (by decide) σ := by
        refine ⟨(Sum.inr (), ∑ x, z.2 x), ?_⟩
        simp [specSet, formLin]
      rcases hσ with ⟨σ, hz⟩
      let π : PhaseId := (z.1, σ)
      have hs_le : specS d0 ≤ specT d0 := by simp [specS, specT]; omega
      let Sπ := specSet d0 (by decide) π.2
      let eS : Sπ ≃ Fin (specP d0) :=
        Sπ.equivFin.trans (Equiv.cast (congrArg Fin (specSet_card d0 (by decide) π.2)))
      let sz := eS ⟨z.2, hz⟩
      let f : ({z}ᶜ : Set FV0) → Fin (specT d0 - 1) := fun x =>
        if h : x.1.1 = π.1 ∧ x.1.2 ∈ Sπ then
          let sx := eS ⟨x.1.2, h.2⟩
          ⟨specS d0 + if sx.1 < sz.1 then sx.1 else sx.1 - 1, by
            have h1 := sx.2; have h2 := sz.2; have hsp : specS d0 + specP d0 = specT d0 := by simp only [specS, specT]; omega
            have hp1 : 2 ≤ specP d0 := (by norm_num : 2 ≤ 2 ^ 150).trans param_bounds.1.le
            split_ifs <;> omega⟩
        else
          match hb : bin0 π x.1 with
          | some c => ⟨c.1, by have := c.2; simp only [specT, specS] at this ⊢; omega⟩
          | none => absurd ((binOfPB_none_iff perm bij π x.1).mp hb) h
      have hf_spec : ∀ (x : ({z}ᶜ : Set FV0)) (hx : x.1.1 = π.1 ∧ x.1.2 ∈ Sπ),
          (f x).1 = specS d0 + if (eS ⟨x.1.2, hx.2⟩).1 < sz.1 then (eS ⟨x.1.2, hx.2⟩).1 else (eS ⟨x.1.2, hx.2⟩).1 - 1 := by
        intro x hx; dsimp only [f]; rw [dif_pos hx]
      have hf_ord : ∀ (x : ({z}ᶜ : Set FV0)), ¬ (x.1.1 = π.1 ∧ x.1.2 ∈ Sπ) →
          ∃ c : Fin (specS d0), bin0 π x.1 = some c ∧ (f x).1 = c.1 := by
        intro x hx
        have hval : f x = match hb : bin0 π x.1 with
            | some c => ⟨c.1, by have := c.2; simp only [specT, specS] at this ⊢; omega⟩
            | none => absurd ((binOfPB_none_iff perm bij π x.1).mp hb) hx := by
          dsimp only [f]; rw [dif_neg hx]
        cases hb : bin0 π x.1 with
        | none => exact absurd ((binOfPB_none_iff perm bij π x.1).mp hb) hx
        | some c =>
          refine ⟨c, rfl, ?_⟩
          have hfx := congrArg Fin.val hval
          have hrhs : (match h : bin0 π x.1 with
            | some c => (⟨c.1, by have := c.2; simp only [specT, specS] at this ⊢; omega⟩ : Fin (specT d0 - 1))
            | none => absurd ((binOfPB_none_iff perm bij π x.1).mp h) hx).1 = c.1 := by
            generalize_proofs at *; split <;> rename_i he <;> rw [hb] at he <;> cases he; rfl
          exact hfx.trans hrhs
      refine ⟨⟨f, fun {u v} huv heq => ?_⟩⟩
      have hfv : (f u).1 = (f v).1 := congrArg Fin.val heq
      by_cases hu : u.1.1 = π.1 ∧ u.1.2 ∈ Sπ <;> by_cases hv : v.1.1 = π.1 ∧ v.1.2 ∈ Sπ
      · rw [hf_spec u hu, hf_spec v hv] at hfv
        have hne_u : (eS ⟨u.1.2, hu.2⟩).1 ≠ sz.1 := fun h =>
          u.2 (Set.mem_singleton_iff.mpr (Prod.ext hu.1 (congrArg Subtype.val (eS.injective (Fin.ext h)))))
        have hne_v : (eS ⟨v.1.2, hv.2⟩).1 ≠ sz.1 := fun h =>
          v.2 (Set.mem_singleton_iff.mpr (Prod.ext hv.1 (congrArg Subtype.val (eS.injective (Fin.ext h)))))
        have heqs : eS ⟨u.1.2, hu.2⟩ = eS ⟨v.1.2, hv.2⟩ := Fin.ext (by split_ifs at hfv <;> omega)
        exact huv.1 (Prod.ext (hu.1.trans hv.1.symm) (congrArg Subtype.val (eS.injective heqs)))
      · rcases hf_ord v hv with ⟨c, _, hc⟩
        rw [hf_spec u hu, hc] at hfv; have := c.2; omega
      · rcases hf_ord u hu with ⟨c, _, hc⟩
        rw [hc, hf_spec v hv] at hfv; have := c.2; omega
      · rcases hf_ord u hu with ⟨ca, ha, hca⟩
        rcases hf_ord v hv with ⟨cb, hb, hcb⟩
        rw [hca, hcb] at hfv
        exact huv.2 π ca ⟨ha, (Fin.ext hfv : ca = cb) ▸ hb⟩
  }
  let eV : (Fin m0 × BlockV d0) ≃ FV0 := Equiv.prodCongr blockEquiv (Equiv.refl (BlockV d0))
  let eV_inv : FV0 ↪ Fin m0 × BlockV d0 := eV.symm.toEmbedding
  have hvOf_inv : ∀ x : FV0, vOf (eV_inv x) = x := fun x => eV.apply_symm_apply x
  have hinv_vOf : ∀ v : Fin m0 × BlockV d0, eV_inv (vOf v) = v := fun v => eV.symm_apply_apply v
  exact ⟨{
    F := F
    typeOf := fun i => tp (blockEquiv i)
    binOf := fun π v => bin0 (bOf π) (vOf v)
    wit := fun π c => (wit0 (bOf π) c).map eV_inv
    bin_none_iff := fun π v => by
      simp only [bin0, binOfPB_none_iff, bOf, vOf, blockEquiv.injective.eq_iff]
    bin_inj_block := fun π u v c hu hv hblk => by
      have := binOfPB_inj_block perm bij (bOf π) (vOf u) (vOf v) c hu hv (congrArg blockEquiv hblk)
      exact Prod.ext (blockEquiv.injective (Prod.mk.inj this).1) (Prod.mk.inj this).2
    adj_iff := fun u v => by
      simp only [F, F0]
      constructor
      · rintro ⟨hne, h⟩; refine ⟨fun he => hne (congrArg vOf he), fun π c ⟨h1, h2⟩ => h (bOf π) c ⟨h1, h2⟩⟩
      · rintro ⟨hne, h⟩; refine ⟨fun he => hne (hvBij.1 he), fun π c ⟨h1, h2⟩ => ?_⟩
        have hbp : bOf (blockEquiv.symm π.1, π.2) = π := Prod.ext (blockEquiv.apply_symm_apply π.1) rfl
        exact h (blockEquiv.symm π.1, π.2) c ⟨hbp.symm ▸ h1, hbp.symm ▸ h2⟩
    wit_sub := fun π c v hv => by
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      have hvx : vOf (eV_inv x) = x := Prod.ext (blockEquiv.apply_symm_apply x.1) rfl
      rw [hvx]
      exact witPB_sub perm bij (bOf π) c x hx
    wit_card := fun π c => by rw [Finset.card_map, witPB_card]
    wit_types := fun π c bt => by
      have hcard_eq : (((wit0 (bOf π) c).map eV_inv).filter
          (fun v => tp (blockEquiv v.1) = bt)).card =
          ((wit0 (bOf π) c).filter (fun v => tp v.1 = bt)).card := by
        rw [filter_card_eq_natCard_d, filter_card_eq_natCard_d]
        exact Nat.card_congr
          { toFun := fun v => ⟨vOf v.1, by
              rcases Finset.mem_map.mp v.2.1 with ⟨x, hx, hxv⟩
              have hvx : vOf v.1 = x := by rw [← hxv]; exact hvOf_inv x
              exact ⟨by rwa [hvx], v.2.2⟩⟩
            invFun := fun x => ⟨eV_inv x.1, by
              refine ⟨Finset.mem_map.mpr ⟨x.1, x.2.1, rfl⟩, ?_⟩
              change tp (vOf (eV_inv x.1)).1 = bt
              rw [hvOf_inv x.1]; exact x.2.2⟩
            left_inv := fun v => Subtype.ext (hinv_vOf v.1)
            right_inv := fun x => Subtype.ext (hvOf_inv x.1) }
      rw [hcard_eq]
      by_contra hlt; push Not at hlt
      exact hE1 ⟨bOf π, c, bt, (filter_card_indep_dec _ _).le.trans (Nat.le_of_lt_succ hlt)⟩
    bin_inter_le := fun π₁ π₂ c₁ c₂ hne => by
      have hle : (Finset.univ.filter (fun v : Fin m0 × BlockV d0 =>
            bin0 (bOf π₁) (vOf v) = some c₁ ∧ bin0 (bOf π₂) (vOf v) = some c₂)).card =
          Nat.card {x : FV0 // bin0 (bOf π₁) x = some c₁ ∧ bin0 (bOf π₂) x = some c₂} := by
        rw [univ_filter_card_eq_natCard_d]
        exact Nat.card_congr
          { toFun := fun v => ⟨vOf v.1, v.2⟩
            invFun := fun x => ⟨eV_inv x.1, by rw [hvOf_inv x.1]; exact x.2⟩
            left_inv := fun v => Subtype.ext (hinv_vOf v.1)
            right_inv := fun x => Subtype.ext (hvOf_inv x.1) }
      rw [hle]
      exact hbin_inter (bOf π₁) (bOf π₂) c₁ c₂ (fun h => hne (hbInj h))
    crit := {
      two_le := hF0_crit.two_le
      col := colorable_of_equiv eG.symm hF0_crit.col
      not_col := fun hc => hF0_crit.not_col (colorable_of_equiv eG hc)
      del_vtx := fun z => by
        rcases hF0_crit.del_vtx (vOf z) with ⟨c⟩
        refine ⟨⟨fun x => c ⟨vOf x.1, fun h => x.2 (Set.mem_singleton_iff.mpr (hvBij.1 (Set.mem_singleton_iff.mp h)))⟩,
          fun {a b} hab => c.valid hab⟩⟩
    }
    opt_phase := fun col => by
      let col0 : F0.Coloring (Fin (specT d0)) :=
        ⟨fun x => col (eG.symm x), fun {a b} hab => col.valid (eG.symm.map_rel_iff.mpr hab)⟩
      rcases hcount le_rfl col0 with ⟨_, π0, Lπ, h1, h2, h3, h4⟩
      let π : Fin m0 × SpecIdx d0 := (blockEquiv.symm π0.1, π0.2)
      have hbπ : bOf π = π0 := Prod.ext (blockEquiv.apply_symm_apply π0.1) rfl
      have hcol0_v : ∀ x : Fin m0 × BlockV d0, col0 (vOf x) = col x := fun x =>
        congrArg col (eG.symm_apply_apply x)
      have hcol0_e : ∀ x : FV0, col0 x = col (eV_inv x) := fun x =>
        congrArg col (hvBij.1 ((eG.apply_symm_apply x).trans (hvOf_inv x).symm))
      refine ⟨π, Lπ, fun c v hv => ?_, fun c v hv => ?_, fun u v hu1 hu2 hv1 hv2 hne => ?_, fun u c hu1 hu2 => ?_⟩
      · have hr := h1 c (vOf v) (by rw [hcol0_v]; exact hv)
        rwa [hbπ]
      · rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
        rw [hbπ] at hx
        have hr := h2 c x hx
        rwa [hcol0_e] at hr
      · have hu1' : (vOf u).1 = π0.1 := (congrArg blockEquiv hu1).trans (blockEquiv.apply_symm_apply π0.1)
        have hv1' : (vOf v).1 = π0.1 := (congrArg blockEquiv hv1).trans (blockEquiv.apply_symm_apply π0.1)
        have hr := h3 (vOf u) (vOf v) hu1' hu2 hv1' hv2 (fun h => hne (hvBij.1 h))
        rwa [hcol0_v, hcol0_v] at hr
      · have hu1' : (vOf u).1 = π0.1 := (congrArg blockEquiv hu1).trans (blockEquiv.apply_symm_apply π0.1)
        have hr := h4 (vOf u) c hu1' hu2
        rwa [hcol0_v] at hr
  }⟩

/-! ### Final assembly: Theorem 1.1 (disproof of Erdős–Lovász double-critical conjecture) -/

set_option maxRecDepth 2000 in
theorem exists_doubleCrit_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (T : ℕ),
      3 ≤ T ∧ IsDoubleCrit G T ∧ ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  have ⟨_, _, _, _, _, _, _, _, hQ_lo, hR_lo, hbound_w⟩ := param_bounds
  rcases exists_phaseData_d0 with ⟨pd⟩
  have hm0 : 0 < m0 := by simp only [m0, M0, D0, d0]; omega
  let J := joinPow R0 pd.F
  have hT_ge3 : 3 ≤ specT d0 := by have := Nat.one_le_pow (d0 - 1) 3 (by decide); simp only [specT, specP]; omega
  have hR0_ge1 : 1 ≤ R0 := by simp only [R0]; omega
  have hJ_crit : IsVtxCrit J (R0 * specT d0) := joinPow_vtxCrit hR0_ge1 pd.crit
  have hJT_ge3 : 3 ≤ R0 * specT d0 := (by rfl : 3 = 1 * 3).le.trans (Nat.mul_le_mul hR0_ge1 hT_ge3)
  let e2 := twoExtOfBitProp (pd.hasBitProp hm0) ⟨0, hR0_ge1⟩
  -- Enumerate all loss-1 edges (r, {u, v}) of J
  have hlem52 : ∀ (r : Fin R0) (u v : Fin m0 × BlockV d0), pd.F.Adj u v →
      ¬ (pd.F.induce ({u, v}ᶜ : Set (Fin m0 × BlockV d0))).Colorable (specT d0 - 2) →
      ∃ e : ExtOf J (R0 * specT d0),
        ((addStable J e.nbr).induce
          (Sum.inl '' (({(r, u), (r, v)} : Finset (Fin R0 × (Fin m0 × BlockV d0))) : Set _))ᶜ).Colorable
          (R0 * specT d0 - 1) := by
    intro r u v huv hloss1
    rcases lemma52_edge_ext (by decide : 7 ≤ d0) pd hm0 (by decide : 3 ≤ j0) (by decide : Odd j0) hQ_lo hR_lo r huv hloss1 with ⟨e, he⟩
    refine ⟨e, ?_⟩
    have hset : (Prod.mk r '' (({u, v} : Finset (Fin m0 × BlockV d0)) : Set (Fin m0 × BlockV d0))) =
        (({(r, u), (r, v)} : Finset (Fin R0 × (Fin m0 × BlockV d0))) : Set (Fin R0 × (Fin m0 × BlockV d0))) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rwa [hset] at he
  obtain ⟨allEdges, hallEdges_iff⟩ : ∃ allEdges : Finset (Fin R0 × (Fin m0 × BlockV d0) × (Fin m0 × BlockV d0)),
      ∀ t, t ∈ allEdges ↔ pd.F.Adj t.2.1 t.2.2 ∧
        ¬ (pd.F.induce ({t.2.1, t.2.2}ᶜ : Set (Fin m0 × BlockV d0))).Colorable (specT d0 - 2) :=
    ⟨Finset.univ.filter fun t => pd.F.Adj t.2.1 t.2.2 ∧
        ¬ (pd.F.induce ({t.2.1, t.2.2}ᶜ : Set (Fin m0 × BlockV d0))).Colorable (specT d0 - 2),
      fun t => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]⟩
  let targets : List (Finset (Fin R0 × (Fin m0 × BlockV d0)) × ExtOf J (R0 * specT d0)) :=
    allEdges.toList.attach.map fun ⟨t, ht⟩ =>
      let hmem := (hallEdges_iff t).mp (Finset.mem_toList.mp ht)
      ({(t.1, t.2.1), (t.1, t.2.2)}, Classical.choose (hlem52 t.1 t.2.1 t.2.2 hmem.1 hmem.2))
  have hlen : targets.length ≤ R0 * n0 ^ 2 := by
    rw [List.length_map, List.length_attach, Finset.length_toList]
    calc allEdges.card ≤ Fintype.card (Fin R0 × (Fin m0 × BlockV d0) × (Fin m0 × BlockV d0)) :=
          Finset.card_le_univ _
      _ = R0 * n0 ^ 2 := by
          simp only [Fintype.card_prod, Fintype.card_fin, card_blockV d0 (by decide : 1 ≤ d0), n0]; ring
  have htgt_col : ∀ p ∈ targets, ((addStable J p.2.nbr).induce (Sum.inl '' (p.1 : Set _))ᶜ).Colorable (R0 * specT d0 - 1) := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨t, ht⟩, _, rfl⟩
    have hmem := (hallEdges_iff t).mp (Finset.mem_toList.mp ht)
    exact Classical.choose_spec (hlem52 t.1 t.2.1 t.2.2 hmem.1 hmem.2)
  have hcover : ∀ q1 q2 : Fin R0 × (Fin m0 × BlockV d0), J.Adj q1 q2 →
      (J.induce ({q1, q2}ᶜ : Set _)).Colorable (R0 * specT d0 - 2) ∨
      ∃ p ∈ targets, p.1 = {q1, q2} := by
    rintro ⟨r1, u1⟩ ⟨r2, u2⟩ hadj
    by_cases hr : r1 = r2
    · subst hr
      have huv : pd.F.Adj u1 u2 := hadj.resolve_left (fun h => h rfl)
      by_cases hl : (pd.F.induce ({u1, u2}ᶜ : Set _)).Colorable (specT d0 - 2)
      · exact Or.inl (joinPow_del_same_two pd.crit r1 u1 u2 hl hT_ge3)
      · right
        have hmem : (r1, u1, u2) ∈ allEdges := (hallEdges_iff (r1, u1, u2)).mpr ⟨huv, hl⟩
        refine ⟨_, List.mem_map.mpr ⟨⟨(r1, u1, u2), Finset.mem_toList.mpr hmem⟩, List.mem_attach _ _, rfl⟩, rfl⟩
    · exact Or.inl (joinPow_del_cross_edge pd.crit hr u1 u2)
  have hbound : 2 * w0 * targets.length < 2 ^ (w0 - 1) :=
    (Nat.mul_le_mul_left (2 * w0) hlen).trans_lt hbound_w
  rcases simultaneous_extension hJ_crit hJT_ge3 (by decide : 2 ≤ w0) e2 rfl targets htgt_col hcover hbound with
    ⟨V, hfin, G, hGdc, x, y, hne, hna⟩
  exact ⟨V, hfin, G, w0 * (R0 * specT d0) + 1,
    (by decide : 3 ≤ 2 * 3 + 1).trans (Nat.add_le_add_right (Nat.mul_le_mul (by decide : 2 ≤ w0) hJT_ge3) 1),
    hGdc, x, y, hne, hna⟩

end MainConstruction

end Mod_MainD

end E628

theorem OMA.disproof : ¬ (type_of% @Erdos628.erdos_628) := by
  rcases E628.exists_doubleCrit_counterexample with ⟨V, hfin, G, T, hT, hG, hnc⟩
  exact E628.not_erdos628_prop_of_doubleCrit G hT hG hnc
