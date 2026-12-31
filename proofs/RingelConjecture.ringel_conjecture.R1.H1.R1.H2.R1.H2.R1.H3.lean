import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Broersma and Hoede (1999) perfect-matching contraction lift, adapted from @meat-daemon-404.

namespace OMA.P_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1_H3

open SimpleGraph Finset

-- Broersma and Hoede's construction, as described by Luiz, Campos and Richter,
-- Theorem 13 and Figure 10, https://ic.unicamp.br/~reltech/2017/17-14.pdfpage 12.
-- We use a spanning tree on the pairs since only witnesses for differences are needed.
theorem pairParity {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (hT : T.IsTree) (P : V → V) (hp : Function.Involutive P) (ha : ∀ x, T.Adj x (P x)) :
    ∃ b : V → Bool, (∀ x, b (P x) ≠ b x) ∧ ∀ x y, T.Adj x y → y ≠ P x → b x = b y := by
  classical
  -- Each edge is a bridge. Flipping one side of its cut changes only that edge.
  have color (A : Finset (Sym2 V)) :
      ∃ b : V → Bool, ∀ x y, T.Adj x y → (b x = b y ↔ s(x, y) ∉ A) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => false, by simp⟩
    | @insert e A he ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨u, v⟩ := e
      let R (x : V) := (T.deleteEdges {s(u, v)}).Reachable u x
      let f (x : V) := if R x then !(b x) else b x
      refine ⟨f, fun x y hxy => ?_⟩
      by_cases h : s(x, y) = s(u, v)
      · have huv : T.Adj u v := by
          rwa [← mem_edgeSet, ← h, mem_edgeSet]
        have hu : R u := SimpleGraph.Reachable.refl _
        have hv : ¬ R v := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
        have hdiff : f u ≠ f v := by
          simp only [f, if_pos hu, if_neg hv, (hb u v huv).mpr he]
          exact Bool.not_ne_self _
        refine iff_of_false ?_ (fun hn => hn (mem_insert.mpr (.inl h)))
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdiff
        · exact hdiff.symm
      · have adj : (T.deleteEdges {s(u, v)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, h⟩
        have r := adj.reachable
        have hr : R x ↔ R y := ⟨fun p => p.trans r, fun p => p.trans r.symm⟩
        have neg : ∀ a b : Bool, (!a) = (!b) ↔ a = b := by decide
        simp only [mem_insert, h, false_or]
        by_cases hy : R y
        · simpa only [f, if_pos hy, if_pos (hr.mpr hy), neg] using hb x y hxy
        · simpa only [f, if_neg hy, if_neg (mt hr.mp hy)] using hb x y hxy
  obtain ⟨b, hb⟩ := color (univ.image fun x => s(x, P x))
  refine ⟨b, fun x he => (hb x (P x) (ha x)).mp he.symm (mem_image_of_mem _ (mem_univ x)), ?_⟩
  intro x y hxy hne
  apply (hb x y hxy).mpr
  intro h
  obtain ⟨z, _, hz⟩ := mem_image.mp h
  apply hne
  rcases Sym2.eq_iff.mp hz with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [← h', h]
  · rw [← h, ← h', hp z]

theorem pairTree {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (T : SimpleGraph V) (ht : T.Connected) (π : V → W) (hs : Function.Surjective π) :
    ∃ S : SimpleGraph W, S.IsTree ∧ ∀ a b, S.Adj a b →
      ∃ x y, T.Adj x y ∧ π x = a ∧ π y = b := by
  let R (a b : W) := ∃ x y, T.Adj x y ∧ π x = a ∧ π y = b
  let H := SimpleGraph.fromRel R
  have step {x y : V} (h : T.Adj x y) : H.Reachable (π x) (π y) := by
    by_cases e : π x = π y
    · rw [e]
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj R _ _).2
        ⟨e, Or.inl ⟨x, y, h, rfl, rfl⟩⟩)
  have liftPath (x y : V) : H.Reachable (π x) (π y) := by
    have h := ht x y
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ hxy ih => exact ih.trans (step hxy)
  have hH : H.Connected := by
    obtain ⟨x⟩ := ht.nonempty
    refine H.connected_iff_exists_forall_reachable.mpr ⟨π x, fun b => ?_⟩
    obtain ⟨y, rfl⟩ := hs b
    exact liftPath x y
  obtain ⟨S, hle, hS⟩ := hH.exists_isTree_le
  refine ⟨S, hS, fun a b hab => ?_⟩
  rcases ((SimpleGraph.fromRel_adj R a b).mp (hle hab)).2 with h | h
  · exact h
  · obtain ⟨x, y, hxy, hx, hy⟩ := h
    exact ⟨y, x, hxy.symm, hy, hx⟩

theorem pairLift {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (T : SimpleGraph V) (S : SimpleGraph W) [DecidableRel S.Adj]
    (P : V → V) (b : V → Bool) (π : V → W) (ha : ∀ x, T.Adj x (P x))
    (hb : ∀ x, b (P x) ≠ b x) (he : ∀ x y, T.Adj x y → y ≠ P x → b x = b y)
    (hp : ∀ x, π (P x) = π x) (hi : ∀ x y, π x = π y → b x = b y → x = y)
    (hs : Function.Surjective π)
    (hl : ∀ a c, S.Adj a c → ∃ x y, T.Adj x y ∧ π x = a ∧ π y = c)
    (g : W → ℕ) (hg : Function.Injective g) (hgB : ∀ w, g w ≤ S.edgeFinset.card)
    (hgD : ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d)
    (M : ℕ) (hM : M = 2 * S.edgeFinset.card + 1) (hc : Fintype.card W = S.edgeFinset.card + 1) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ M) ∧ (∀ x, f x + f (P x) = M) ∧
      ∀ d ∈ Finset.Icc 1 M, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  let f (x : V) := if b x then 2 * g (π x) else M - 2 * g (π x)
  have pair (x : V) : f x + f (P x) = M := by
    have h := hb x
    have bound := hgB (π x)
    cases ex : b x <;> cases ep : b (P x) <;>
      simp [f, ex, ep, hp] at h ⊢ <;> omega
  refine ⟨f, ?_, ?_, pair, ?_⟩
  · intro x y h
    have hx := hgB (π x)
    have hy := hgB (π y)
    have key : g (π x) = g (π y) ∧ b x = b y := by
      cases ex : b x <;> cases ey : b y <;>
        simp [f, ex, ey] at h ⊢ <;> omega
    exact hi x y (hg key.1) key.2
  · intro x
    exact (Nat.le_add_right _ _).trans_eq (pair x)
  intro d hd
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  by_cases even : d % 2 = 0
  · -- Lift an edge of difference d/2. Its two ends lift to the same parity.
    obtain ⟨a, c, hac, hdist⟩ := hgD (d / 2) (Finset.mem_Icc.mpr (by omega))
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hl a c hac
    have same := he x y hxy (fun e => hac.ne ((hp x).symm.trans (congrArg π e.symm)))
    have hx := hgB (π x)
    have hy := hgB (π y)
    refine ⟨x, y, hxy, ?_⟩
    unfold Nat.dist at hdist ⊢
    dsimp only [f]
    rw [same]
    split <;> omega
  · -- The matching edges realize all odd differences as |M - 4k|.
    obtain ⟨k, hk, heq⟩ : ∃ k ≤ S.edgeFinset.card, 4 * k + d = M ∨ 4 * k = M + d := by
      let r := S.edgeFinset.card - d / 2
      have hr : M = 2 * r + d := by dsimp [r]; omega
      by_cases h : r % 2 = 0
      · exact ⟨r / 2, by omega, Or.inl (by omega)⟩
      · exact ⟨S.edgeFinset.card - r / 2, by omega, Or.inr (by omega)⟩
    let G : W → Fin (S.edgeFinset.card + 1) := fun w => ⟨g w, Nat.lt_succ_of_le (hgB w)⟩
    have inj : Function.Injective G := fun _ _ e => hg (congrArg Fin.val e)
    have onto := ((Fintype.bijective_iff_injective_and_card G).mpr
      ⟨inj, by rw [Fintype.card_fin, hc]⟩).2
    obtain ⟨w, hw⟩ := onto ⟨k, Nat.lt_succ_of_le hk⟩
    obtain ⟨x, rfl⟩ := hs w
    have hx : g (π x) = k := congrArg Fin.val hw
    have fx : f x = 2 * k ∨ f x = M - 2 * k := by
      dsimp only [f]
      rw [hx]
      split <;> simp
    refine ⟨x, P x, ha x, ?_⟩
    have sum := pair x
    unfold Nat.dist
    omega


end OMA.P_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1_H3

open SimpleGraph Finset OMA.P_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro V _ _ T _ hT ih P hp ha
  classical
  obtain ⟨b, hb, he⟩ := pairParity T hT P hp ha
  have flip (x : V) : b (P x) = !(b x) := by
    have h := hb x
    cases e : b x <;> cases f : b (P x) <;> simp [e, f] at h ⊢
  -- Pick the true endpoint of each matching edge.
  let W := {x : V // b x = true}
  let r (x : V) := if b x then x else P x
  have rep (x : V) : b (r x) = true := by
    cases e : b x <;> simp [r, e, flip]
  let π : V → W := fun x => ⟨r x, rep x⟩
  have hπ (x : V) : π (P x) = π x := by
    apply Subtype.ext
    change r (P x) = r x
    cases e : b x <;> simp [r, flip, e, hp x]
  have hi (x y : V) (e : π x = π y) (h : b x = b y) : x = y := by
    have eq : r x = r y := congrArg Subtype.val e
    cases f : b y
    · apply hp.injective
      simpa [r, h, f] using eq
    · simpa [r, h, f] using eq
  have fixed (w : W) : π w.val = w := by
    apply Subtype.ext
    change r w.val = w.val
    simp [r, w.property]
  have hs : Function.Surjective π := fun w => ⟨w.val, fixed w⟩
  have hbij : Function.Bijective (fun x => (π x, b x)) := by
    constructor
    · exact fun x y h => hi x y (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨w, _ | _⟩
      · exact ⟨P w.val, Prod.ext ((hπ w.val).trans (fixed w)) (by
          change b (P w.val) = false
          rw [flip, w.property]; rfl)⟩
      · exact ⟨w.val, Prod.ext (fixed w) w.property⟩
  have size : Fintype.card V = Fintype.card W * 2 := by
    rw [Fintype.card_congr (Equiv.ofBijective _ hbij), Fintype.card_prod, Fintype.card_bool]
  obtain ⟨S, hS, hl⟩ := pairTree T hT.connected π hs
  have hc := hS.card_edgeFinset
  have ht := hT.card_edgeFinset
  obtain ⟨g, hg, hgB, hgD⟩ := ih S hS (by omega)
  exact pairLift T S P b π ha hb he hπ hi hs hl g hg hgB hgD T.edgeFinset.card
    (by omega) hc.symm
