import OMAStatements.S_b2_tcs_0771
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- A tree layout counts distinct sources at a node, including sources located there.
-- The rooted-subtree argument for intersecting subtrees is classical.

namespace OMA.R_b2_tcs_0771_R1

open OMA.S_b2_tcs_0771 SimpleGraph Finset
open scoped Classical

private theorem insidePath {m : ℕ} {T : SimpleGraph (Fin m)} {S : Set (Fin m)}
    (hc : (T.induce S).Connected) {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p : T.Walk a b, p.IsPath ∧ ∀ x ∈ p.support, x ∈ S := by
  obtain ⟨p, hp⟩ := hc.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let f : T.induce S ↪g T := Embedding.induce S
  refine ⟨p.map f.toHom, (Walk.isPath_map_iff_of_injective f.injective).mpr hp, ?_⟩
  intro x hx
  change x ∈ (p.map f.toHom).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property

/-- A nearest node in a connected set lies on every path from the root to
the set. The part of such a path at or beyond this depth stays in the set. -/
def H1 : Prop :=
  ∀ (m : ℕ) (T : SimpleGraph (Fin m)), T.IsTree →
    ∀ (r : Fin m) (S : Set (Fin m)), (T.induce S).Connected →
    ∀ a ∈ S, (∀ y ∈ S, T.dist r a ≤ T.dist r y) →
    ∀ x ∈ S, ∀ p : T.Walk r x, p.IsPath →
      a ∈ p.support ∧ ∀ b ∈ p.support, T.dist r a ≤ T.dist r b → b ∈ S

/-- Optimize a placement on a rooted tree. A shallower vertex sends along
the path to its deeper neighbor (both ways on ties). A node counts distinct
senders, including those placed there. No bags or routes are supplied. -/
def H2 : Prop :=
  ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
    (∀ x : List Bool, (M.atClock C k x).state = none) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
      let load := fun (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (a : Fin n → Fin m)
          (t : Fin m) => univ.filter fun u =>
        t = a u ∨ ∃ v, G.Adj u v ∧ T.dist r (a u) ≤ T.dist r (a v) ∧
          ∃ p : T.Walk (a u) (a v), p.IsPath ∧ t ∈ p.support
      ∃ w : ℤ, IsLeast {z | ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m)
        (a : Fin n → Fin m), T.IsTree ∧
          Int.ofNat (univ.sup fun t => (load m T r a t).card) - 1 = z} w ∧
            Writes (M.atClock C k (encode G)) (signedBinary w)

theorem main : H1 → H2 → type_of% @OMA.S_b2_tcs_0771.main := by
  rintro gate ⟨M, C, k, hc, hk, halt, run⟩
  refine ⟨M, C, k, hc, hk, halt, ?_⟩
  intro n G hG
  let load := fun (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (a : Fin n → Fin m)
      (t : Fin m) => univ.filter fun u =>
    t = a u ∨ ∃ v, G.Adj u v ∧ T.dist r (a u) ≤ T.dist r (a v) ∧
      ∃ p : T.Walk (a u) (a v), p.IsPath ∧ t ∈ p.support
  obtain ⟨w, ⟨placement, best⟩, writes⟩ := run n G hG
  refine ⟨w, ⟨?_, ?_⟩, writes⟩
  · -- Every placement yields a decomposition by taking the senders as bags.
    obtain ⟨m, T, r, a, ht, hw⟩ := placement
    let B := load m T r a
    have self (u : Fin n) : u ∈ B (a u) := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
    refine ⟨m, T, B, ⟨ht, fun u => ⟨a u, self u⟩, ?_, ?_⟩, hw⟩
    · have send (u v : Fin n) (huv : G.Adj u v) (hle : T.dist r (a u) ≤ T.dist r (a v)) :
          u ∈ B (a v) := by
        obtain ⟨p, hp⟩ := ht.connected.exists_isPath (a u) (a v)
        exact mem_filter.mpr ⟨mem_univ _, .inr ⟨v, huv, hle, p, hp, p.end_mem_support⟩⟩
      intro u v huv
      rcases le_total (T.dist r (a u)) (T.dist r (a v)) with h | h
      · exact ⟨a v, send u v huv h, self v⟩
      · exact ⟨a u, self u, send v u huv.symm h⟩
    · intro u
      apply induce_connected_of_patches (a u) (self u)
      intro t ht'
      change u ∈ B t at ht'
      rcases (mem_filter.mp ht').2 with he | ⟨v, huv, hle, p, hp, hpt⟩
      · subst t
        exact ⟨_, Set.Subset.rfl, self u, self u, Reachable.rfl⟩
      · refine ⟨{x | x ∈ p.support}, ?_, p.start_mem_support, hpt,
          p.connected_induce_support.preconnected _ _⟩
        intro x hx
        change u ∈ B x
        exact mem_filter.mpr ⟨mem_univ _, .inr ⟨v, huv, hle, p, hp, hx⟩⟩
  · -- Root any decomposition. Pick each vertex's highest occurrence.
    rintro z ⟨m, T, B, ⟨ht, cover, edge, conn⟩, rfl⟩
    obtain ⟨r⟩ := ht.connected.nonempty
    let S (v : Fin n) := {t | v ∈ B t}
    have nearest (v : Fin n) : ∃ t ∈ S v, ∀ y ∈ S v, T.dist r t ≤ T.dist r y := by
      obtain ⟨b, hb⟩ := cover v
      obtain ⟨t, h, lo⟩ := exists_min_image (univ.filter fun t => v ∈ B t) (T.dist r)
        ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
      exact ⟨t, (mem_filter.mp h).2, fun y hy => lo y (mem_filter.mpr ⟨mem_univ y, hy⟩)⟩
    choose a ha low using nearest
    have tops (v : Fin n) := gate m T ht r (S v) (conn v) (a v) (ha v) (low v)
    have sub (t : Fin m) : load m T r a t ⊆ B t := by
      intro u hu
      rcases (mem_filter.mp hu).2 with he | ⟨v, huv, hle, p, hp, hpt⟩
      · subst t
        exact ha u
      · obtain ⟨x, hxu, hxv⟩ := edge u v huv
        obtain ⟨q, hq⟩ := ht.connected.exists_isPath r x
        have hav := (tops u x hxu q hq).2 (a v) (tops v x hxv q hq).1 hle
        obtain ⟨p', hp', hin⟩ := insidePath (conn u) (ha u) hav
        have he : p = p' := (ht.existsUnique_path _ _).unique hp hp'
        exact hin t (he ▸ hpt)
    have hbest : w ≤ width (load m T r a) := best ⟨m, T, r, a, ht, rfl⟩
    apply hbest.trans
    unfold width
    refine sub_le_sub (Int.ofNat_le.mpr ?_) le_rfl
    exact Finset.sup_le fun t ht' => (card_le_card (sub t)).trans (Finset.le_sup
      (f := fun t => (B t).card) ht')

end OMA.R_b2_tcs_0771_R1
