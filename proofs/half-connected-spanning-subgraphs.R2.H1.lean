import OMAReductions.R_half_connected_spanning_subgraphs_R2
import Mathlib

-- Credit: @Magicalliuning
-- Source: https://mathoverflow.net/questions/516850
-- Lean proof with OpenAI Codex and Antigravity/Gemini assistance, adapted from
-- https://github.com/Magicalliuning/math-research-supplements/tree/cf18be0/increments/half

/-!
# Proof of half-connected-spanning-subgraphs.R2.H1

Given `n > 0`, a finite set `E` of off-diagonal unordered pairs on `Fin n`, and a
multiplicity function `u : Finset (Fin n) → ℕ` with `∑ S, u S = k`, we realize `u`
as an independent set of `k` new vertices attached to `G₀ = SimpleGraph.fromEdgeSet E`
with neighborhood multiplicities `u`, verify `|E(G)| = |E| + ∑ S, u S * |S|`, and
prove the exact signed Potts-inversion formula for `n! * connectingCount G`.
-/

namespace HalfR2H1

open OMA.S_half_connected_spanning_subgraphs
open SimpleGraph Finset
open scoped Classical

section EdgeCount

private lemma all_count {n : ℕ} (G : SimpleGraph (Fin n)) :
    {K : SimpleGraph (Fin n) | K ≤ G}.ncard = 2 ^ G.edgeSet.ncard := by
  rw [← Set.ncard_powerset G.edgeSet]
  apply Set.ncard_congr (fun K _ => K.edgeSet)
  · exact fun _ h => edgeSet_mono h
  · exact fun _ _ _ _ h => edgeSet_injective h
  · intro S h
    have hs : S ⊆ G.edgeSet := h
    have he : (fromEdgeSet S).edgeSet = S := by
      rw [edgeSet_fromEdgeSet]
      exact Set.ext fun _ =>
        ⟨fun ha => ha.1, fun ha => ⟨ha, G.not_isDiag_of_mem_edgeSet (hs ha)⟩⟩
    refine ⟨fromEdgeSet S, ?_, he⟩
    exact edgeSet_subset_edgeSet.mp (he.symm ▸ hs : (fromEdgeSet S).edgeSet ⊆ G.edgeSet)

private def link {k : ℕ} (a b : Fin k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun x y => x = a ∧ y = b

private lemma link_edge {k : ℕ} {a b : Fin k} (h : a ≠ b) : (link a b).Adj a b :=
  ⟨h, Or.inl ⟨rfl, rfl⟩⟩

private lemma avoid {k : ℕ} {a b : Fin k} {H : SimpleGraph (Fin k)} (h : ¬H.Adj a b) :
    Disjoint (link a b) H := by
  rw [disjoint_iff_inf_le]
  intro i j he
  have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := he.1.2
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h he.2).elim
  · exact (h he.2.symm).elim

private lemma forget {k : ℕ} {a b : Fin k} {H A : SimpleGraph (Fin k)}
    (h : A ≤ H ⊔ link a b) (hn : ¬A.Adj a b) : A ≤ H := by
  have hd := avoid hn
  calc
    A = (H ⊔ link a b) ⊓ A := (inf_eq_right.mpr h).symm
    _ ≤ H := by rw [inf_sup_right, hd.eq_bot, sup_bot_eq]; exact inf_le_left

private noncomputable def ways {n : ℕ} (H : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) : ℕ :=
  {G | G ≤ H ∧ P G}.ncard

private lemma branch {n : ℕ} {a b : Fin n} {H : SimpleGraph (Fin n)}
    (h : a ≠ b) (hn : ¬H.Adj a b) (P : SimpleGraph (Fin n) → Prop) :
    ways (H ⊔ link a b) P = ways H (fun G => P (G ⊔ link a b)) + ways H P := by
  let C := {G : SimpleGraph (Fin n) | G ≤ H ∧ P G}
  let D := {G : SimpleGraph (Fin n) | G ≤ H ⊔ link a b ∧ P G}
  have hsub : C ⊆ D := fun _ hg => ⟨hg.1.trans le_sup_left, hg.2⟩
  have he : ways H (fun G => P (G ⊔ link a b)) = (D \ C).ncard := by
    refine Set.ncard_congr (fun A _ => A ⊔ link a b) ?_ ?_ ?_
    · rintro G ⟨hG, ht⟩
      refine ⟨⟨sup_le_sup hG le_rfl, ht⟩, ?_⟩
      intro hh
      exact hn (hh.1 (Or.inr (link_edge h)))
    · intro A B hA hB he
      have ht := congrArg (fun G => G ⊓ H) he
      rwa [inf_sup_right, inf_sup_right, (avoid hn).eq_bot, sup_bot_eq, sup_bot_eq,
        inf_eq_left.mpr hA.1, inf_eq_left.mpr hB.1] at ht
    · rintro G ⟨⟨hG, hc⟩, hno⟩
      have hab : G.Adj a b := by
        by_contra he
        exact hno ⟨forget hG he, hc⟩
      have hl : link a b ≤ G := by
        intro i j e
        have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := e.2
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      have he : (G ⊓ H) ⊔ link a b = G := by
        calc
          _ = (G ⊓ H) ⊔ (G ⊓ link a b) := by rw [inf_eq_right.mpr hl]
          _ = G := by rw [← inf_sup_left, inf_eq_left.mpr hG]
      refine ⟨G ⊓ H, ⟨inf_le_right, ?_⟩, he⟩
      change P ((G ⊓ H) ⊔ link a b)
      rwa [he]
  rw [he]
  exact (Set.ncard_sdiff_add_ncard_of_subset hsub).symm

private def links {n : ℕ} {ι : Type} (u v : ι → Fin n) (S : Finset ι) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ i ∈ S, x = u i ∧ y = v i

private structure Fresh {n : ℕ} {ι : Type} (H : SimpleGraph (Fin n)) (u v : ι → Fin n) : Prop where
  distinct : ∀ i, u i ≠ v i
  separate : ∀ i j, u i = u j → v i = v j → i = j
  noFlip : ∀ i j, u i = v j → v i ≠ u j
  absent : ∀ i, ¬H.Adj (u i) (v i)

private lemma at_link {n : ℕ} {ι : Type} {u v : ι → Fin n} {x y : Fin n} {S : Finset ι}
    (h : (links u v S).Adj x y) :
    ∃ i ∈ S, (x = u i ∧ y = v i) ∨ (y = u i ∧ x = v i) := by
  rcases h.2 with ⟨i, hi, hx, hy⟩ | ⟨i, hi, hy, hx⟩
  · exact ⟨i, hi, .inl ⟨hx, hy⟩⟩
  · exact ⟨i, hi, .inr ⟨hy, hx⟩⟩

private lemma present {n : ℕ} {ι : Type} {u v : ι → Fin n} {S : Finset ι} {i : ι}
    (h : i ∈ S) (hne : u i ≠ v i) : (links u v S).Adj (u i) (v i) :=
  ⟨hne, Or.inl ⟨i, h, rfl, rfl⟩⟩

private lemma empty_links {n : ℕ} {ι : Type} (u v : ι → Fin n) : links u v ∅ = ⊥ := by
  ext x y
  simp [links]

private lemma grow {n : ℕ} {ι : Type} [DecidableEq ι] (u v : ι → Fin n) (i : ι) (S : Finset ι) :
    links u v (insert i S) = links u v S ⊔ link (u i) (v i) := by
  ext x y
  simp only [links, link, fromRel_adj, sup_adj, Finset.exists_mem_insert]
  rw [← and_or_left]
  apply and_congr_right
  intro _
  apply Iff.of_eq
  ac_rfl

private lemma fresh_add {n : ℕ} {ι : Type} {H : SimpleGraph (Fin n)} {u v : ι → Fin n}
    (h : Fresh H u v) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    ¬(H ⊔ links u v S).Adj (u i) (v i) := by
  rintro (he | he)
  · exact h.absent _ he
  obtain ⟨j, hj, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := at_link he
  · exact hi ((h.separate i j ha hb).symm ▸ hj)
  exact h.noFlip i j hb ha

private lemma bundle_count {n : ℕ} {ι : Type} {H : SimpleGraph (Fin n)} {u v : ι → Fin n}
    (h : Fresh H u v) (S : Finset ι) (P : SimpleGraph (Fin n) → Prop) :
    ways (H ⊔ links u v S) P =
      ∑ J ∈ S.powerset, ways H (fun A => P (A ⊔ links u v J)) := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp [empty_links]
  | @insert i S hi ih =>
    rw [grow, ← sup_assoc, branch (h.distinct i) (fresh_add h hi), ih, ih,
      Finset.sum_powerset_insert hi, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro J _
    rw [grow]
    simp only [sup_assoc]

private lemma bundle_total {n : ℕ} {ι : Type} {H : SimpleGraph (Fin n)} {u v : ι → Fin n}
    (h : Fresh H u v) (S : Finset ι) :
    2 ^ (H ⊔ links u v S).edgeSet.ncard = 2 ^ S.card * 2 ^ H.edgeSet.ncard := by
  have he := bundle_count h S (fun _ => True)
  unfold ways at he
  simpa only [and_true, all_count, Finset.sum_const, Finset.card_powerset, smul_eq_mul] using he

end EdgeCount

section Potts

private abbrev Partition (n : ℕ) := Setoid (Fin n)

private noncomputable instance partsFintype (n : ℕ) : Fintype (Partition n) :=
  Fintype.ofInjective (fun p : Partition n => fun i j => decide (p.r i j)) (by
    intro p q h
    apply Setoid.ext
    intro i j
    have := congrFun (congrFun h i) j
    simpa using this)

private noncomputable def blocks {n : ℕ} (p : Partition n) : ℕ := Nat.card (Quotient p)

private lemma pos_blocks {n : ℕ} (p : Partition n) (r : Fin n) : 0 < blocks p := by
  let : Nonempty (Quotient p) := ⟨Quotient.mk p r⟩
  exact Nat.card_pos

private def samePart {n : ℕ} (G : SimpleGraph (Fin n)) (p : Partition n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ p.r i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, p.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private noncomputable def internal {n : ℕ} (G : SimpleGraph (Fin n)) (p : Partition n) :=
  (samePart G p).edgeSet.ncard

private def Respects {n q : ℕ} (F : SimpleGraph (Fin n)) (c : Fin n → Fin q) :=
  ∀ i j, F.Adj i j → c i = c j

private lemma respect_reach {n q : ℕ} {H : SimpleGraph (Fin n)} {c : Fin n → Fin q}
    (h : Respects H c) {x y : Fin n} (r : H.Reachable x y) : c x = c y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

private noncomputable def components {n : ℕ} (G : SimpleGraph (Fin n)) :=
  Nat.card G.ConnectedComponent

private lemma respects_count {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) :
    {c : Fin n → Fin q | Respects G c}.ncard = q ^ components G := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hh : q ^ components G = (Set.univ : Set (G.ConnectedComponent → Fin q)).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    unfold components
    rw [Nat.card_eq_fintype_card]
  rw [hh]
  symm
  refine Set.ncard_congr (fun c _ => c ∘ G.connectedComponentMk) ?_ ?_ ?_
  · intro c _ i j h
    exact congrArg c (ConnectedComponent.sound h.reachable)
  · intro c d _ _ he
    funext z
    exact ConnectedComponent.ind (fun v => congrFun he v) z
  · intro c h
    exact ⟨ConnectedComponent.lift c (fun _ _ w _ => respect_reach h ⟨w⟩), Set.mem_univ _, rfl⟩

private lemma partition_count {n : ℕ} (p : Partition n) (q : ℕ) :
    {c : Fin n → Fin q | Setoid.ker c = p}.ncard = q.descFactorial (blocks p) := by
  let : Fintype (Quotient p) := Fintype.ofFinite _
  have he : q.descFactorial (blocks p) = (Set.univ : Set (Quotient p ↪ Fin q)).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
    unfold blocks
    rw [Nat.card_eq_fintype_card]
  rw [he]
  symm
  refine Set.ncard_congr (fun f _ => fun i => f (Quotient.mk p i)) ?_ ?_ ?_
  · intro f _
    apply Setoid.ext
    intro i j
    change f (Quotient.mk p i) = f (Quotient.mk p j) ↔ p.r i j
    rw [f.injective.eq_iff]
    exact ⟨Quotient.exact, Quotient.sound⟩
  · intro f g _ _ he
    apply Function.Embedding.ext
    intro z
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective z
    exact congrFun he i
  · intro c hc
    have eq : Setoid.ker c = p := hc
    have eqv (i j) : p.r i j ↔ c i = c j := by rw [← eq]; rfl
    let f : Quotient p → Fin q := Quotient.lift c (fun i j => (eqv i j).mp)
    have hf : Function.Injective f := by
      intro x y h
      obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
      exact Quotient.sound ((eqv i j).mpr h)
    exact ⟨⟨f, hf⟩, Set.mem_univ _, rfl⟩

private lemma subset_iff {n q : ℕ} (c : Fin n → Fin q) (F G : SimpleGraph (Fin n)) :
    F ≤ G ∧ Respects F c ↔ F ≤ samePart G (Setoid.ker c) :=
  ⟨fun h _ _ e => ⟨h.1 e, h.2 _ _ e⟩, fun h => ⟨fun _ _ e => (h e).1, fun _ _ e => (h e).2⟩⟩

private lemma potts {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) :
    (∑ F ∈ (Set.toFinset {F | F ≤ G}), q ^ components F) =
      ∑ p : Partition n, q.descFactorial (blocks p) * 2 ^ internal G p := by
  calc
    _ = ∑ F : SimpleGraph (Fin n), ∑ c : Fin n → Fin q,
        if F ≤ G ∧ Respects F c then (1 : ℕ) else 0 := by
      rw [Set.toFinset_ofPred, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro F _
      by_cases he : F ≤ G
      · simp only [he, if_true, true_and, Finset.sum_boole, Nat.cast_id]
        rw [← respects_count, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      · simp [he]
    _ = ∑ c : Fin n → Fin q, 2 ^ internal G (Setoid.ker c) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      unfold internal
      rw [← all_count, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      simp only [subset_iff, Finset.sum_boole, Nat.cast_id]
    _ = _ := by
      rw [← Finset.sum_fiberwise univ (fun c : Fin n → Fin q => Setoid.ker c)]
      apply sum_congr rfl
      intro p _
      have isConst (c : Fin n → Fin q) (h : c ∈ univ.filter (fun c => Setoid.ker c = p)) :
          2 ^ internal G (Setoid.ker c) = (2 : ℕ) ^ internal G p := by rw [(mem_filter.mp h).2]
      rw [sum_congr rfl isConst, Finset.sum_const, smul_eq_mul, ← partition_count p q,
        Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private lemma component_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    components G = 1 ↔ G.Connected := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold components
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨i⟩ := ConnectedComponent.ind (β := fun _ => Nonempty (Fin n)) (fun i => ⟨i⟩) z
    exact (connected_iff_exists_forall_reachable G).mpr ⟨i, fun j =>
      ConnectedComponent.exact ((h (G.connectedComponentMk i)).trans (h (G.connectedComponentMk j)).symm)⟩
  intro hc
  obtain ⟨i⟩ := hc.nonempty
  exact ⟨G.connectedComponentMk i, fun z => ConnectedComponent.ind
    (β := fun w => w = G.connectedComponentMk i) (fun j => ConnectedComponent.sound (hc j i)) z⟩

private lemma sum_mod {ι : Type} {q : ℕ} {f g : ι → ℕ} (s : Finset ι)
    (he : ∀ i, f i ≡ g i [MOD q]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD q] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i t hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (he i).add ih

private lemma small_residue {n : ℕ} (q : ℕ) (r : Fin n) (F : SimpleGraph (Fin n)) :
    q ^ components F ≡ (if F.Connected then q * 1 else q * 0) [MOD q * q] := by
  split
  next h => rw [(component_one F).mpr h, pow_one, mul_one]
  next h =>
    rw [mul_zero, Nat.modEq_zero_iff_dvd, ← sq]
    have he := mt (component_one F).mp h
    let : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk r⟩
    have hp : 0 < components F := Nat.card_pos
    exact pow_dvd_pow _ (by omega)

private lemma residue {n : ℕ} (r : Fin n) (G : SimpleGraph (Fin n)) (q : ℕ) :
    connectingCount G ≡
      ∑ p : Partition n, q.descFactorial (blocks p - 1) * 2 ^ internal G p [MOD q + 1] := by
  have h := sum_mod (Set.toFinset {F | F ≤ G}) (small_residue (q + 1) r)
  have f : (∑ F ∈ Set.toFinset {A | A ≤ G},
      if F.Connected then (q + 1) * 1 else (q + 1) * 0) = (q + 1) * connectingCount G := by
    have he : (∑ F ∈ Set.toFinset {A | A ≤ G}, if F.Connected then (1 : ℕ) else 0) =
        connectingCount G := by
      unfold connectingCount
      rw [sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card']
      apply congrArg Finset.card
      ext F
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_filter]
    rw [← he, mul_sum]
    apply sum_congr rfl
    intro F _
    split <;> rfl
  have g :
      (∑ p : Partition n, (q + 1).descFactorial (blocks p) * 2 ^ internal G p) =
      (q + 1) * (∑ p : Partition n, q.descFactorial (blocks p - 1) * 2 ^ internal G p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    have hpos := pos_blocks p r
    have he : (q + 1).descFactorial (blocks p) = (q + 1) * q.descFactorial (blocks p - 1) := by
      have := Nat.succ_descFactorial_succ q (blocks p - 1)
      rwa [Nat.sub_add_cancel hpos] at this
    rw [he, mul_assoc]
  rw [f, potts, g] at h
  exact Nat.ModEq.mul_left_cancel' (by omega : q + 1 ≠ 0) h.symm

end Potts

section StarAttach

private abbrev Fans (n k : ℕ) := Fin k → Finset (Fin n)
private abbrev Arm (n k : ℕ) := Σ _ : Fin k, Fin n

private def old (n k : ℕ) : Fin n ↪ Fin (n + k) :=
  ⟨Fin.castAdd k, fun _ _ h => Fin.ext (congrArg (@Fin.val (n + k)) h)⟩

private def tip (n k : ℕ) : Fin k ↪ Fin (n + k) :=
  ⟨Fin.natAdd n, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (n + k)) h))⟩

private lemma apart {n k : ℕ} (i : Fin n) (j : Fin k) : old n k i ≠ tip n k j := by
  intro h
  have he : i.val = n + j.val := congrArg Fin.val h
  omega

private def base {n k : ℕ} (z : Arm n k) := old n k z.2
private def apex {n k : ℕ} (z : Arm n k) := tip n k z.1

private def attach {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k) : SimpleGraph (Fin (n + k)) :=
  G.map (old n k) ⊔ links base apex (univ.sigma S)

private lemma fresh {n k : ℕ} (G : SimpleGraph (Fin n)) :
    Fresh (G.map (old n k)) (@base n k) apex where
  distinct z := apart _ _
  separate := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h g
    have hx : x = y := (old n k).injective h
    have hi : i = j := (tip n k).injective g
    subst y j
    rfl
  noFlip _ _ h := (apart _ _ h).elim
  absent := by
    intro z h
    obtain ⟨x, y, _, _, he⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    exact apart _ _ he

private lemma total {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k) :
    2 ^ (attach G S).edgeSet.ncard = 2 ^ G.edgeSet.ncard * ∏ i, (2 : ℕ) ^ (S i).card := by
  unfold attach
  rw [bundle_total (fresh G), edgeSet_map, Set.ncard_image_of_injective _ (old n k).sym2Map.injective,
    card_sigma, Finset.prod_pow_eq_pow_sum, mul_comm]

private def restrictFans {n k q : ℕ} (S : Fans n k) (c : Fin n → Fin q) (d : Fin k → Fin q) : Fans n k :=
  fun i => (S i).filter (fun x => c x = d i)

private lemma mono {n k q : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k) (u : Fin (n + k) → Fin q) :
    samePart (attach G S) (Setoid.ker u) =
      attach (samePart G (Setoid.ker (u ∘ old n k)))
        (restrictFans S (u ∘ old n k) (u ∘ tip n k)) := by
  ext x y
  constructor
  · rintro ⟨he, hu⟩
    change u x = u y at hu
    rcases he with he | he
    · obtain ⟨i, j, e, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp he
      exact Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨i, j, ⟨e, hu⟩, rfl, rfl⟩)
    obtain ⟨z, hz, h | h⟩ := at_link he
    · rw [h.1, h.2] at hu ⊢
      exact Or.inr (present (mem_sigma.mpr ⟨mem_univ z.1,
        mem_filter.mpr ⟨(mem_sigma.mp hz).2, hu⟩⟩) (apart _ _))
    rw [h.1, h.2] at hu ⊢
    exact Or.inr (present (mem_sigma.mpr ⟨mem_univ z.1,
      mem_filter.mpr ⟨(mem_sigma.mp hz).2, hu.symm⟩⟩) (apart _ _)).symm
  · rintro (he | he)
    · obtain ⟨i, j, e, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp he
      exact ⟨Or.inl (SimpleGraph.map_adj_apply.mpr e.1), e.2⟩
    obtain ⟨z, hz, h⟩ := at_link he
    have h0 := mem_filter.mp (mem_sigma.mp hz).2
    have hb : (links base apex (univ.sigma S)).Adj (base z) (apex z) :=
      present (mem_sigma.mpr ⟨mem_univ _, h0.1⟩) (apart _ _)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inr hb, h0.2⟩
    exact ⟨Or.inr hb.symm, h0.2.symm⟩

private def splitColors (n k q : ℕ) : (Fin (n + k) → Fin q) ≃ (Fin n → Fin q) × (Fin k → Fin q) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private lemma colored {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k) (q : ℕ) :
    (∑ u : Fin (n + k) → Fin q, (2 : ℕ) ^ internal (attach G S) (Setoid.ker u)) =
      ∑ c : Fin n → Fin q, 2 ^ internal G (Setoid.ker c) *
        ∏ i, ∑ b : Fin q, 2 ^ ((S i).filter (fun v => c v = b)).card := by
  let f := fun z : (Fin n → Fin q) × (Fin k → Fin q) =>
    2 ^ internal G (Setoid.ker z.1) * ∏ i, (2 : ℕ) ^ (restrictFans S z.1 z.2 i).card
  calc
    _ = ∑ u : Fin (n + k) → Fin q, f (splitColors n k q u) := by
      apply sum_congr rfl
      intro u _
      unfold internal
      rw [mono, total]
      rfl
    _ = ∑ z, f z := Equiv.sum_comp (splitColors n k q) f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      rw [Fintype.prod_sum, mul_sum]
      rfl

private noncomputable def weight {n : ℕ} (p : Partition n) (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, (2 : ℕ) ^ ((s.filter (fun y => y < x ∧ p.r y x)).card)

private lemma collapse {n q : ℕ} (c : Fin n → Fin q) (s : Finset (Fin n)) :
    ∑ b : Fin q, (2 : ℕ) ^ ((s.filter (fun x => c x = b)).card) = q + weight (Setoid.ker c) s := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight]
  | insert a s h ih =>
    have hnot : a ∉ s := fun h0 => (lt_irrefl a) (h a h0)
    have hd (b : Fin q) :
        (2 : ℕ) ^ (((insert a s).filter (fun x => c x = b)).card) =
          2 ^ ((s.filter (fun x => c x = b)).card) +
          if c a = b then 2 ^ ((s.filter (fun x => c x = b)).card) else 0 := by
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem (fun h0 => hnot (mem_filter.mp h0).1), pow_succ, Nat.mul_two]
      simp
    have ha : (insert a s).filter (fun y => y < a ∧ (Setoid.ker c).r y a) =
        s.filter (fun y => c y = c a) := by
      ext y
      simp only [mem_filter, mem_insert, Setoid.ker_def]
      exact ⟨fun hu => ⟨hu.1.resolve_left hu.2.1.ne, hu.2.2⟩,
        fun hu => ⟨.inr hu.1, h _ hu.1, hu.2⟩⟩
    have he (x) (hx : x ∈ s) :
        (insert a s).filter (fun y => y < x ∧ (Setoid.ker c).r y x) =
          s.filter (fun y => y < x ∧ (Setoid.ker c).r y x) := by
      rw [filter_insert, if_neg (fun h' => (not_lt_of_ge (h x hx).le) h'.1)]
    rw [sum_congr rfl (fun b _ => hd b), sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), ih]
    unfold weight
    rw [sum_insert hnot, ha]
    rw [sum_congr rfl (show ∀ x ∈ s,
      (2 : ℕ) ^ (((insert a s).filter (fun y => y < x ∧ (Setoid.ker c).r y x)).card) =
      2 ^ ((s.filter (fun y => y < x ∧ (Setoid.ker c).r y x)).card) from
      fun x hx => by rw [he x hx])]
    omega

private lemma group_parts {n : ℕ} (q : ℕ) (f : Partition n → ℕ) :
    (∑ c : Fin n → Fin q, f (Setoid.ker c)) =
      ∑ p : Partition n, q.descFactorial (blocks p) * f p := by
  rw [← Finset.sum_fiberwise univ (fun c : Fin n → Fin q => Setoid.ker c)]
  apply sum_congr rfl
  intro p _
  have he (c : Fin n → Fin q) (h : c ∈ univ.filter (fun c => Setoid.ker c = p)) :
      f (Setoid.ker c) = f p := by rw [(mem_filter.mp h).2]
  rw [sum_congr rfl he, Finset.sum_const, smul_eq_mul, ← partition_count p q,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private lemma divide {n : ℕ} (r : Fin n) (q : ℕ) (f : Partition n → ℕ) :
    (∑ c : Fin n → Fin (q + 1), f (Setoid.ker c)) =
      (q + 1) * ∑ p : Partition n, q.descFactorial (blocks p - 1) * f p := by
  rw [group_parts, mul_sum]
  apply sum_congr rfl
  intro p _
  have he := Nat.succ_descFactorial_succ q (blocks p - 1)
  rw [Nat.sub_add_cancel (pos_blocks p r)] at he
  rw [he, mul_assoc]

private lemma reduced {n k : ℕ} (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) (q : ℕ) :
    connectingCount (attach G S) ≡ ∑ p : Partition n,
      q.descFactorial (blocks p - 1) * 2 ^ internal G p *
        (∏ i, (q + 1 + weight p (S i))) [MOD q + 1] := by
  have he := colored G S (q + 1)
  simp only [collapse] at he
  have h₁ := divide (old n k r) q (fun p => 2 ^ internal (attach G S) p)
  have h₂ := divide r q (fun p => 2 ^ internal G p * ∏ i, (q + 1 + weight p (S i)))
  have h := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (h₁.symm.trans (he.trans h₂))
  simp only [← mul_assoc] at h
  rw [← h]
  exact residue (old n k r) _ _

private lemma falling (q t : ℕ) (ht : t ≤ q) :
    q.descFactorial t ≡ q ^ t * t.factorial [MOD q + 1] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    have ha : q - t ≡ q * (t + 1) [MOD q + 1] := by
      have h : q * (t + 1) = (q + 1) * t + (q - t) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
      rw [h]
      exact Nat.ModEq.modulus_mul_add.symm
    rw [Nat.descFactorial_succ, Nat.factorial_succ, pow_succ]
    have h := ha.mul (ih (by omega))
    convert h using 1
    ring

private noncomputable def term {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Fans n k) (p : Partition n) : ℤ :=
  (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial * 2 ^ internal G p * ∏ i, (weight p (S i) : ℤ)

private lemma int_sum {ι : Type} {f g : ι → ℤ} {m : ℤ} (s : Finset ι)
    (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).add ih

private lemma int_prod {ι : Type} {f g : ι → ℤ} {m : ℤ} (s : Finset ι)
    (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i).mul ih

private lemma to_sign {q t : ℕ} (h : t ≤ q) :
    (q.descFactorial t : ℤ) ≡ (-1 : ℤ) ^ t * t.factorial [ZMOD (q : ℤ) + 1] := by
  have hh := Int.natCast_modEq_iff.mpr (falling q t h)
  push_cast at hh
  have he : (q : ℤ) ≡ -1 [ZMOD (q : ℤ) + 1] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  exact hh.trans ((he.pow t).mul_right _)

private lemma residue_signed {n k : ℕ} (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k)
    {q : ℕ} (hq : n ≤ q) :
    (connectingCount (attach G S) : ℤ) ≡ ∑ p, term G S p [ZMOD (q : ℤ) + 1] := by
  have h := Int.natCast_modEq_iff.mpr (reduced r G S q)
  push_cast at h
  apply h.trans
  apply int_sum
  intro p
  have hb : blocks p ≤ n := by
    unfold blocks
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_quotient_le p
  apply Int.ModEq.mul ((to_sign (show blocks p - 1 ≤ q by omega)).mul_right _)
  apply int_prod
  intro i
  exact Int.add_modEq_left

private lemma formula {n k : ℕ} (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) :
    (connectingCount (attach G S) : ℤ) = ∑ p, term G S p := by
  let z := (∑ p, term G S p) - (connectingCount (attach G S) : ℤ)
  let q := n + z.natAbs
  have h : (q : ℤ) + 1 ∣ z :=
    (residue_signed r G S (show n ≤ q by unfold q; omega)).dvd
  by_contra hn
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have := Int.natAbs_le_of_dvd_ne_zero h hz
  unfold q at this
  omega

end StarAttach

section BagFactory

private abbrev Bag (n : ℕ) := Finset (Fin n) → ℕ
private abbrev Pairs (n : ℕ) := Finset (Sym2 (Fin n))

private def freq {n k : ℕ} (T : Fans n k) : Bag n :=
  fun S => (univ.filter (fun i => T i = S)).card

private def count {n : ℕ} (u : Bag n) := ∑ S, u S

private def edges {n : ℕ} (u : Bag n) := ∑ S, u S * S.card

private lemma aggregate {n k : ℕ} (T : Fans n k) (f : Finset (Fin n) → ℕ) :
    ∑ i, f (T i) = ∑ S, freq T S * f S := by
  symm
  simpa only [freq, sum_const, smul_eq_mul] using sum_fiberwise' univ T f

private lemma aggregate_prod {n k : ℕ} {R : Type} [CommMonoid R] (T : Fans n k)
    (f : Finset (Fin n) → R) :
    ∏ i, f (T i) = ∏ S, f S ^ freq T S := by
  symm
  simpa only [freq, prod_const] using prod_fiberwise' univ T f

private lemma realize {n k : ℕ} (u : Bag n) (hu : count u = k) : ∃ T : Fans n k, freq T = u := by
  let e : Fin k ≃ (Σ S : Finset (Fin n), Fin (u S)) :=
    Fintype.equivOfCardEq (by simp [← hu, count])
  let T := fun i => (e i).1
  have hform (f : Finset (Fin n) → ℕ) : ∑ i, f (T i) = ∑ S, u S * f S := by
    have he := Equiv.sum_comp e (fun p => f p.1)
    rw [Fintype.sum_sigma] at he
    simpa only [T, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using he
  refine ⟨T, ?_⟩
  funext S
  have h := hform (fun U => if U = S then 1 else 0)
  simpa only [freq, sum_boole, Nat.cast_id, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true] using h

private noncomputable def score {n : ℕ} (G : SimpleGraph (Fin n)) (u : Bag n) : ℤ :=
  ∑ p : Partition n, (-1 : ℤ) ^ (blocks p - 1) * (blocks p - 1).factorial * 2 ^ internal G p *
    ∏ S, (weight p S : ℤ) ^ u S

private lemma count_value {n k : ℕ} (o : Fin n) (G : SimpleGraph (Fin n)) (T : Fans n k) :
    (connectingCount (attach G T) : ℤ) = score G (freq T) := by
  rw [formula o]
  apply sum_congr rfl
  intro p _
  unfold term
  rw [aggregate_prod T (fun S => (weight p S : ℤ))]

private lemma size_value {n k : ℕ} (G : SimpleGraph (Fin n)) (T : Fans n k) :
    (attach G T).edgeSet.ncard = G.edgeSet.ncard + edges (freq T) := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  dsimp only
  rw [total, prod_pow_eq_pow_sum, aggregate T Finset.card, pow_add]
  rfl

private def length {n : ℕ} (c : Fin n → Fin n) := (univ.image c).card

private def equalPairs {n : ℕ} (E : Pairs n) (c : Fin n → Fin n) :=
  (E.filter (fun e => (e.map c).IsDiag)).card

private def load {n : ℕ} (c : Fin n → Fin n) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (2 : ℕ) ^ (S.filter (fun y => y < x ∧ c y = c x)).card

private def test {n : ℕ} (E : Pairs n) (u : Bag n) : ℤ :=
  ∑ c : Fin n → Fin n, ((n - length c).factorial : ℤ) *
    ((-1 : ℤ) ^ (length c - 1) * (length c - 1).factorial * 2 ^ equalPairs E c *
      ∏ S, (load c S : ℤ) ^ u S)

private lemma length_eq {n : ℕ} (c : Fin n → Fin n) : blocks (Setoid.ker c) = length c := by
  let p := Setoid.ker c
  let R := univ.image c
  let g : Fin n → R := fun i => ⟨c i, mem_image_of_mem _ (mem_univ i)⟩
  let f : Quotient p → R := Quotient.lift g (fun _ _ e => Subtype.ext e)
  have hi : Function.Bijective f := by
    constructor
    · intro x y he
      obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
      exact Quotient.sound (show c i = c j from congrArg (fun u : R => u.val) he)
    rintro ⟨x, hx⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨Quotient.mk p i, Subtype.ext rfl⟩
  unfold blocks
  rw [Nat.card_congr (Equiv.ofBijective f hi), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private lemma group_all {n : ℕ} (f : Partition n → ℤ) :
    (∑ c : Fin n → Fin n, ((n - blocks (Setoid.ker c)).factorial : ℤ) * f (Setoid.ker c)) =
      (n.factorial : ℤ) * ∑ p, f p := by
  rw [← Finset.sum_fiberwise univ (fun c : Fin n → Fin n => Setoid.ker c), mul_sum]
  apply sum_congr rfl
  intro p _
  have hb : blocks p ≤ n := by
    unfold blocks
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_quotient_le p
  have he (c : Fin n → Fin n) (hc : c ∈ univ.filter (fun c => Setoid.ker c = p)) :
      ((n - blocks (Setoid.ker c)).factorial : ℤ) * f (Setoid.ker c) =
      ((n - blocks p).factorial : ℤ) * f p := by rw [(mem_filter.mp hc).2]
  have hh := partition_count p n
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hh
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, hh, ← mul_assoc,
    mul_comm (↑(n.descFactorial (blocks p)) : ℤ), ← Nat.cast_mul,
    Nat.factorial_mul_descFactorial hb]

private lemma equal_pairs {n : ℕ} (G : SimpleGraph (Fin n)) (E : Pairs n)
    (h : G.edgeSet = (E : Set (Sym2 (Fin n)))) (c : Fin n → Fin n) :
    internal G (Setoid.ker c) = equalPairs E c := by
  have he : (samePart G (Setoid.ker c)).edgeSet =
      ↑(E.filter (fun e => (e.map c).IsDiag)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeSet, mem_coe, mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff,
        ← mem_coe, ← h, mem_edgeSet]
      rfl
  unfold internal equalPairs
  rw [he, Set.ncard_coe_finset]

private lemma test_eq {n : ℕ} (G : SimpleGraph (Fin n)) (E : Pairs n)
    (h : G.edgeSet = (E : Set (Sym2 (Fin n)))) (u : Bag n) :
    test E u = (n.factorial : ℤ) * score G u := by
  unfold score test
  rw [← group_all]
  apply sum_congr rfl
  intro c _
  have hl (S) : load c S = weight (Setoid.ker c) S := by
    unfold load weight
    apply sum_congr rfl
    intro x _
    apply congrArg (fun V : Finset (Fin n) => (2 : ℕ) ^ V.card)
    ext y
    simp only [mem_filter, Setoid.ker_def]
  rw [length_eq, equal_pairs G E h]
  simp only [hl]

private def oldGraph {n : ℕ} (E : Pairs n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

private lemma actual {n : ℕ} {E : Pairs n} (h : ∀ e ∈ E, ¬e.IsDiag) :
    (oldGraph E).edgeSet = (E : Set (Sym2 (Fin n))) := by
  unfold oldGraph
  rw [edgeSet_fromEdgeSet]
  exact Set.ext fun e => ⟨fun h => h.1, fun he => ⟨he, h e he⟩⟩

private theorem r2_h1 : OMA.R_half_connected_spanning_subgraphs_R2.H1 := by
  intro n k E u hn hloopless hu
  obtain ⟨T, rfl⟩ := realize u hu
  refine ⟨attach (oldGraph E) T, ?_, ?_⟩
  · rw [size_value, actual hloopless, Set.ncard_coe_finset]
    rfl
  · rw [count_value ⟨0, hn⟩, ← test_eq (oldGraph E) E (actual hloopless)]
    rfl

end BagFactory

end HalfR2H1

theorem OMA.solution : OMA.R_half_connected_spanning_subgraphs_R2.H1 := HalfR2H1.r2_h1
