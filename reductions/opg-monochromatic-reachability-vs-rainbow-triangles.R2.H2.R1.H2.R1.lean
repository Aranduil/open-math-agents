import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1

/-!
Shen's minimum-counterexample argument gives a Hamilton cycle whose successor
reaches every other vertex monochromatically except its predecessor. See
Georgakopoulos and Sprüssel, arXiv:0904.1967v2, Lemma 2.1. Here the cycle is
encoded as a permutation with no nonempty proper invariant vertex set.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles
open Relation

/-- Exclude a four-vertex obstruction with a unique missed predecessor at each vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin 3),
    let reaches := fun u v => ∃ k : Fin 3,
      TransGen (fun x y => G.Adj x y ∧ col x y = k) u v
    Fintype.card V = 4 → IsTournament G →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      col a b = col b c ∨ col b c = col c a ∨ col a b = col c a) →
    ∀ next : Equiv.Perm V, (∀ v, G.Adj v (next v)) →
      (∀ u v, u ≠ next v → (reaches (next v) u ↔ u ≠ v)) → False

/-- Exclude larger obstructions in which the permutation is a single Hamilton cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin 3),
    let reaches := fun u v => ∃ k : Fin 3,
      TransGen (fun x y => G.Adj x y ∧ col x y = k) u v
    5 ≤ Fintype.card V → IsTournament G →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      col a b = col b c ∨ col b c = col c a ∨ col a b = col c a) →
    ∀ next : Equiv.Perm V, (∀ v, G.Adj v (next v)) →
      (∀ u v, u ≠ next v → (reaches (next v) u ↔ u ≠ v)) →
      (∀ S : Finset V, S.Nonempty → (∀ v ∈ S, next v ∈ S) → S = Finset.univ) → False

private theorem card_ge_four {V : Type} [Fintype V] [Nonempty V] (f : V → V)
    (hinj : Function.Injective f) (h₁ : ∀ v, f v ≠ v) (h₂ : ∀ v, f (f v) ≠ v)
    (h₃ : ∀ v, f (f (f v)) ≠ v) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  classical
  have h21 : f (f v) ≠ f v := fun h => h₁ v (hinj h)
  have h31 : f (f (f v)) ≠ f v := fun h => h₂ v (hinj h)
  have h32 : f (f (f v)) ≠ f (f v) := fun h => h21 (hinj h)
  have h0 : v ∉ ({f v, f (f v), f (f (f v))} : Finset V) := by
    simp [Ne.symm (h₁ v), Ne.symm (h₂ v), Ne.symm (h₃ v)]
  have h1 : f v ∉ ({f (f v), f (f (f v))} : Finset V) := by
    simp [h21.symm, h31.symm]
  have h2 : f (f v) ∉ ({f (f (f v))} : Finset V) := by simpa using h32.symm
  calc
    4 = ({v, f v, f (f v), f (f (f v))} : Finset V).card := by
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_singleton]
    _ ≤ Fintype.card V := Finset.card_le_univ _

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1.H2 := by
  classical
  intro four larger V _ _ G col _ hT _ _
  by_contra hno
  let Bad (n : ℕ) : Prop := ∃ (W : Type) (inst : Fintype W) (_ : Nonempty W)
      (D : Digraph W) (c : W → W → Fin 3),
    @Fintype.card W inst = n ∧ IsTournament D ∧
    ¬ ((∃ a b d : W, D.Adj a b ∧ D.Adj b d ∧ D.Adj d a ∧
        c a b ≠ c b d ∧ c b d ≠ c d a ∧ c a b ≠ c d a) ∨
      ∃ u : W, ∀ w : W, w ≠ u → ∃ k : Fin 3,
        TransGen (fun x y => D.Adj x y ∧ c x y = k) u w)
  have hex : ∃ n, Bad n := ⟨Fintype.card V, V, ‹Fintype V›, ‹Nonempty V›, G, col, rfl, hT, hno⟩
  obtain ⟨W, instW, nonemptyW, D, c, hcard, hD, hbad⟩ := Nat.find_spec hex
  let _ : Fintype W := instW
  let _ : Nonempty W := nonemptyW
  let reaches (a b : W) := ∃ k : Fin 3, TransGen (fun x y => D.Adj x y ∧ c x y = k) a b
  have htriangle (a b d : W) (hab : D.Adj a b) (hbd : D.Adj b d) (hda : D.Adj d a) :
      c a b = c b d ∨ c b d = c d a ∨ c a b = c d a := by
    by_contra! hcolors
    exact hbad (Or.inl ⟨a, b, d, hab, hbd, hda, hcolors⟩)
  have hproper (S : Finset W) (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
      ∃ u ∈ S, ∀ w ∈ S, w ≠ u → reaches u w := by
    let U := {u : W // u ∈ S}
    let _ : Fintype U := Finset.Subtype.fintype S
    let E : Digraph U := ⟨fun x y => D.Adj x.val y.val⟩
    let colors : U → U → Fin 3 := fun x y => c x.val y.val
    obtain ⟨u, hu⟩ := hne
    let _ : Nonempty U := ⟨⟨u, hu⟩⟩
    have hlt : Fintype.card U < Nat.find hex := by
      obtain ⟨w, hw⟩ : ∃ w : W, w ∉ S := by
        by_contra! hall
        exact hS (Finset.eq_univ_of_forall hall)
      rw [← hcard]
      exact Fintype.card_subtype_lt hw
    have hE : IsTournament E :=
      ⟨fun x => hD.1 x.val, fun x y hxy => hD.2 x.val y.val (fun h => hxy (Subtype.ext h))⟩
    have hgood : (∃ a b d : U, E.Adj a b ∧ E.Adj b d ∧ E.Adj d a ∧
          colors a b ≠ colors b d ∧ colors b d ≠ colors d a ∧ colors a b ≠ colors d a) ∨
        (∃ u : U, ∀ w : U, w ≠ u → ∃ k : Fin 3,
          TransGen (fun x y => E.Adj x y ∧ colors x y = k) u w) := by
      by_contra hnot
      exact Nat.find_min hex hlt ⟨U, ‹Fintype U›, ‹Nonempty U›, E, colors, rfl, hE, hnot⟩
    rcases hgood with ⟨a, b, d, hab, hbd, hda, hcol⟩ | ⟨a, ha⟩
    · exact (hbad (Or.inl ⟨a.val, b.val, d.val, hab, hbd, hda, hcol⟩)).elim
    · refine ⟨a.val, a.property, fun w hw hwa => ?_⟩
      obtain ⟨k, hk⟩ := ha ⟨w, hw⟩ (fun e => hwa (congrArg Subtype.val e))
      exact ⟨k, TransGen.lift Subtype.val (fun _ _ h => h) a ⟨w, hw⟩ hk⟩
  have herase (v : W) : ∃ u : W, u ≠ v ∧ ∀ w : W, w ≠ v → w ≠ u → reaches u w := by
    let S := (Finset.univ : Finset W).erase v
    have hne : S.Nonempty := by
      by_contra hnil
      apply hbad
      refine Or.inr ⟨v, fun w hw => ?_⟩
      exact (hnil ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩).elim
    have hS : S ≠ Finset.univ := fun e =>
      Finset.notMem_erase v _ (e ▸ Finset.mem_univ v)
    obtain ⟨u, hu, hall⟩ := hproper S hne hS
    exact ⟨u, Finset.ne_of_mem_erase hu, fun w hw =>
      hall w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)⟩
  choose f hfixed hreach using herase
  have hmiss (v : W) : ¬ reaches (f v) v := by
    intro hv
    apply hbad
    refine Or.inr ⟨f v, fun w hwu => ?_⟩
    by_cases hwv : w = v
    · exact hwv.symm ▸ hv
    · exact hreach v w hwv hwu
  have hinj : Function.Injective f := by
    intro v w hvw
    by_contra hne
    have hwf : w ≠ f v := fun h => hfixed w (hvw.symm.trans h.symm)
    apply hmiss w
    rw [← hvw]
    exact hreach v w (Ne.symm hne) hwf
  let next : Equiv.Perm W := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have harc (v : W) : D.Adj v (f v) := by
    apply (hD.2 v (f v) (hfixed v).symm).mpr
    intro h
    exact hmiss v ⟨c (f v) v, TransGen.single ⟨h, rfl⟩⟩
  have htwo (v : W) : f (f v) ≠ v := by
    intro h
    have hback : D.Adj (f v) v := by simpa only [h] using harc (f v)
    exact (hD.2 v (f v) (hfixed v).symm).mp (harc v) hback
  have hthree (v : W) : f (f (f v)) ≠ v := by
    intro h
    have hclose : D.Adj (f (f v)) v := by simpa only [h] using harc (f (f v))
    rcases htriangle v (f v) (f (f v)) (harc v) (harc (f v)) hclose with h₁ | h₂ | h₃
    · apply hmiss (f (f v))
      rw [h]
      exact ⟨c v (f v), TransGen.tail (TransGen.single ⟨harc v, rfl⟩) ⟨harc (f v), h₁.symm⟩⟩
    · exact hmiss v ⟨c (f v) (f (f v)),
        TransGen.tail (TransGen.single ⟨harc (f v), rfl⟩) ⟨hclose, h₂.symm⟩⟩
    · exact hmiss (f v) ⟨c (f (f v)) v,
        TransGen.tail (TransGen.single ⟨hclose, rfl⟩) ⟨harc v, h₃⟩⟩
  have hcharacter (u v : W) (h : u ≠ next v) : reaches (next v) u ↔ u ≠ v := by
    constructor
    · intro hr he
      subst u
      exact hmiss v hr
    · exact fun hu => hreach v u hu h
  have hge := card_ge_four f hinj hfixed htwo hthree
  by_cases heq : Fintype.card W = 4
  · exact four W D c heq hD htriangle next harc hcharacter
  · apply larger W D c (by omega) hD htriangle next harc hcharacter
    intro S hne hclosed
    by_contra hS
    obtain ⟨u, hu, hking⟩ := hproper S hne hS
    let U := {v : W // v ∈ S}
    let g : U → U := fun v => ⟨next v.val, hclosed v.val v.property⟩
    have hg : Function.Injective g := fun a b e => Subtype.ext (hinj (congrArg Subtype.val e))
    obtain ⟨v, hv⟩ := Finite.injective_iff_surjective.mp hg ⟨u, hu⟩
    have hvu : f v.val = u := congrArg Subtype.val hv
    exact hmiss v.val (hvu.symm ▸ hking v.val v.property (hvu ▸ (hfixed v.val).symm))

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1
