import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2
import Mathlib

-- Reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R2.H2.R1 of step Erdos1182.erdos_1182.variants.small_values.R1.H2.R2.H2
-- Credit: @artnoage
-- Adapted from @benfavre (R2.H1) and @bigdegenenergy (R3.H2.R1, R3.H2.R1.H2).

/-
Discharges the upper-bound cases (n, q) ∈ {(5, 8), (6, 12), (7, 16), (8, 20)} directly
using explicit maximal triangle-free host graphs on 2n - 1 vertices with independence
number < n, and splits the remaining four orders n = 9, 10, 11, 12 into H1..H4.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 9), G.Connected → G.edgeSet.ncard = 28 →
    ∃ C : SimpleGraph (Fin 17), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 9)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 10), G.Connected → G.edgeSet.ncard = 34 →
    ∃ C : SimpleGraph (Fin 19), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 10)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 11), G.Connected → G.edgeSet.ncard = 42 →
    ∃ C : SimpleGraph (Fin 21), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 11)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

def H4 : Prop :=
  ∀ G : SimpleGraph (Fin 12), G.Connected → G.edgeSet.ncard = 50 →
    ∃ C : SimpleGraph (Fin 23), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 12)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

section Helpers

private def maskHost (h : ℕ) (m : ℕ) : SimpleGraph (Fin h) where
  Adj i j := i ≠ j ∧ m.testBit ((min i j).val * h + (max i j).val) = true
  symm := ⟨fun _ _ v => ⟨v.1.symm, by simpa [min_comm, max_comm] using v.2⟩⟩
  loopless := ⟨by simp⟩

private instance (h m : ℕ) : DecidableRel (maskHost h m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private lemma ncard_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

private lemma top_of_triangle {V : Type*} (D : SimpleGraph V) {a b c : V}
    (hab : D.Adj a b) (hac : D.Adj a c) (hbc : D.Adj b c) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ D := by
  classical
  exact (not_cliqueFree_iff_top_isContained 3).mp
    (fun hf => hf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩))

private lemma no_triangle {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False) :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ C) := by
  classical
  intro hc
  apply IsContained.not_cliqueFree hc
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ht
  exact h a b c hab hac hbc

private lemma maximal_of {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False)
    (hc : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) :
    Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C := by
  refine ⟨no_triangle C h, fun D hD hle u v huv => ?_⟩
  by_contra hn
  obtain ⟨w, hu, hv⟩ := hc u v huv.ne hn
  exact hD (top_of_triangle D huv (hle hu) (hle hv))

private lemma density {n h q : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin h))
    [DecidableRel C.Adj]
    (bounds : ∀ S ∈ (univ : Finset (Fin h)).powersetCard n,
      (Cᶜ.edgeFinset ∩ S.sym2).card ≤ q)
    (count : q < G.edgeSet.ncard) : ¬ G ⊑ Cᶜ := by
  classical
  rintro ⟨e⟩
  let f := e.toEmbedding
  let S := (univ : Finset (Fin n)).map f
  have hs : S ∈ (univ : Finset (Fin h)).powersetCard n := by simp [S]
  have inc : G.edgeFinset.map f.sym2Map ⊆ Cᶜ.edgeFinset ∩ S.sym2 := by
    apply Finset.subset_inter
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact SimpleGraph.mem_edgeFinset.mpr
        (e.mapEdgeSet ⟨y, SimpleGraph.mem_edgeFinset.mp hy⟩).property
    · change G.edgeFinset.map f.sym2Map ⊆ (univ.map f).sym2
      rw [Finset.sym2_map]
      exact Finset.map_subset_map.mpr (by simp)
  have bound := (Finset.card_le_card inc).trans (bounds S hs)
  rw [Finset.card_map] at bound
  rw [edgeNumber] at count
  omega

private lemma saturated {n h q : ℕ} (G : SimpleGraph (Fin n)) (B : SimpleGraph (Fin h))
    [DecidableRel B.Adj] (e : G.Copy B) (gsize : G.edgeSet.ncard = q)
    (bound : ∀ S ∈ (univ : Finset (Fin h)).powersetCard n, (B.edgeFinset ∩ S.sym2).card ≤ q) :
    ∃ S ∈ (univ : Finset (Fin h)).powersetCard n, (B.edgeFinset ∩ S.sym2).card = q ∧
      Nonempty (G ≃g B.induce (S : Set (Fin h))) := by
  classical
  let f := e.toEmbedding
  let S := (univ : Finset (Fin n)).map f
  have hs : S ∈ (univ : Finset (Fin h)).powersetCard n := by simp [S]
  let fn (i : Fin n) : (S : Set (Fin h)) := ⟨f i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  have fb : Function.Bijective fn := by
    constructor
    · intro i j eq
      exact f.injective (congrArg Subtype.val eq)
    · intro v
      obtain ⟨i, _, eq⟩ := mem_map.mp v.prop
      exact ⟨i, Subtype.ext eq⟩
  let σ := Equiv.ofBijective fn fb
  let T := B.induce (S : Set (Fin h))
  let D := T.comap σ
  let iso : D ≃g T := SimpleGraph.Iso.comap σ T
  have dcard : D.edgeFinset.card = (B.edgeFinset ∩ S.sym2).card := by
    calc
      _ = T.edgeFinset.card := iso.card_edgeFinset_eq
      _ = _ := by rw [← B.filter_edgeFinset_toFinset_subset, B.card_filter_edgeFinset_toFinset_subset]
  have sub : G ≤ D := fun _ _ h => e.toHom.map_rel' h
  have gc : G.edgeFinset.card = q := by rw [← edgeNumber]; exact gsize
  have eql : G = D := SimpleGraph.edgeFinset_inj.mp <| Finset.eq_of_subset_of_card_le
    (edgeFinset_mono sub) (by rw [gc, dcard]; exact bound S hs)
  refine ⟨S, hs, ?_, ?_⟩
  · exact le_antisymm (bound S hs) (gc ▸ ((Finset.card_le_card (edgeFinset_mono sub)).trans_eq dcard))
  · exact ⟨eql ▸ iso⟩

private lemma sq_eq {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (B : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel B.Adj] (e : G ≃g B) :
    (∑ v, G.degree v ^ 2) = ∑ w, B.degree w ^ 2 := by
  calc
    _ = ∑ i, B.degree (e i) ^ 2 := by simp
    _ = _ := e.toEquiv.sum_comp (fun i => B.degree i ^ 2)

private lemma measures {h : ℕ} (B : SimpleGraph (Fin h)) [DecidableRel B.Adj] (S : Finset (Fin h)) :
    (∑ v ∈ S, (S.filter (B.Adj v)).card) = 2 * (B.edgeFinset ∩ S.sym2).card ∧
    (∑ v ∈ S, (S.filter (B.Adj v)).card ^ 2) = ∑ v : S, (B.induce (S : Set (Fin h))).degree v ^ 2 := by
  let D := B.induce (S : Set (Fin h))
  have degree (v : S) : D.degree v = (S.filter (B.Adj v.val)).card := by
    let eqv : D.neighborSet v ≃ {x // x ∈ S.filter (B.Adj v.val)} :=
      { toFun := fun w => ⟨w.1.1, Finset.mem_filter.mpr ⟨w.1.2, w.2⟩⟩
        invFun := fun w => ⟨⟨w.1, (Finset.mem_filter.mp w.2).1⟩, (Finset.mem_filter.mp w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (D.card_neighborSet_eq_degree v).symm.trans ((Fintype.card_congr eqv).trans (Fintype.card_coe _))
  constructor
  · calc
      _ = ∑ v : S, (S.filter (B.Adj v.val)).card := (Finset.sum_coe_sort S _).symm
      _ = ∑ v : S, D.degree v := Finset.sum_congr rfl (fun v _ => (degree v).symm)
      _ = 2 * D.edgeFinset.card := D.sum_degrees_eq_twice_card_edges
      _ = _ := by rw [← B.filter_edgeFinset_toFinset_subset, B.card_filter_edgeFinset_toFinset_subset]
  · calc
      _ = ∑ v : S, (S.filter (B.Adj v.val)).card ^ 2 := (Finset.sum_coe_sort S _).symm
      _ = _ := Finset.sum_congr rfl (fun v _ => congrArg (· ^ 2) (degree v).symm)

/- ## Case n = 5, q = 8 -/

private def mask5 : ℕ := 2365794947265971925092

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private lemma case5 (G : SimpleGraph (Fin 5)) (hG : G.edgeSet.ncard = 9) :
    ∃ C : SimpleGraph (Fin 9), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 5)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ) := by
  let C := maskHost 9 mask5
  have bounds : ∀ S ∈ (univ : Finset (Fin 9)).powersetCard 5,
      (Cᶜ.edgeFinset ∩ S.sym2).card ≤ 8 := by
    let candidates := (univ : Finset (Fin 9)).powersetCard 5
    have check : candidates.filter (fun S => 8 < (Cᶜ.edgeFinset ∩ S.sym2).card) = ∅ := by decide +kernel
    intro S hs
    exact le_of_not_gt fun bad => by
      have hmem : S ∈ candidates.filter (fun T => 8 < (Cᶜ.edgeFinset ∩ T.sym2).card) :=
        Finset.mem_filter.mpr ⟨hs, bad⟩
      simp [check] at hmem
  exact ⟨C, maximal_of C (by decide) (by decide),
    density (⊤ : SimpleGraph (Fin 5)) C bounds (by rw [ncard_top]; decide),
    density G C bounds (by omega)⟩

/- ## Case n = 6, q = 12 -/

private def mask6 : ℕ := 649195563651347488628968623064480

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private lemma case6 (G : SimpleGraph (Fin 6)) (hG : G.edgeSet.ncard = 13) :
    ∃ C : SimpleGraph (Fin 11), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 6)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ) := by
  let C := maskHost 11 mask6
  have bounds : ∀ S ∈ (univ : Finset (Fin 11)).powersetCard 6,
      (Cᶜ.edgeFinset ∩ S.sym2).card ≤ 12 := by
    let candidates := (univ : Finset (Fin 11)).powersetCard 6
    have check : candidates.filter (fun S => 12 < (Cᶜ.edgeFinset ∩ S.sym2).card) = ∅ := by decide +kernel
    intro S hs
    exact le_of_not_gt fun bad => by
      have hmem : S ∈ candidates.filter (fun T => 12 < (Cᶜ.edgeFinset ∩ T.sym2).card) :=
        Finset.mem_filter.mpr ⟨hs, bad⟩
      simp [check] at hmem
  exact ⟨C, maximal_of C (by decide) (by decide),
    density (⊤ : SimpleGraph (Fin 6)) C bounds (by rw [ncard_top]; decide),
    density G C bounds (by omega)⟩

/- ## Case n = 7, q = 16 -/

private def mask7L : ℕ := 45674714610467219645711623535978988764196899492
private def mask7R : ℕ := 45677501523083455278743916298545253931614405028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private lemma leftData7 :
  let B := (maskHost 13 mask7L)ᶜ
  let bad (S : Finset (Fin 13)) :=
    let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
    !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) = 172)))
  ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private lemma rightData7 :
  let B := (maskHost 13 mask7R)ᶜ
  let bad (S : Finset (Fin 13)) :=
    let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
    !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) ≤ 170)))
  ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private lemma case7 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 17) :
    ∃ C : SimpleGraph (Fin 13), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 7)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ) := by
  let leftHost := maskHost 13 mask7L
  let rightHost := maskHost 13 mask7R
  have leftBound : ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 7,
      let B := leftHostᶜ
      let v := (B.edgeFinset ∩ S.sym2).card
      v < 17 ∨ (v = 17 ∧ (∑ v, (B.induce (S : Set (Fin 13))).degree v ^ 2) = 172) := by
    let B := leftHostᶜ
    let bad (S : Finset (Fin 13)) :=
      let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
      !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) = 172)))
    have check : ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := leftData7
    intro S hs
    have allowed : bad S = false := by
      by_contra! hy
      have hx : S ∈ ((univ : Finset (Fin 13)).powersetCard 7).filter (fun T => bad T = true) :=
        Finset.mem_filter.mpr ⟨hs, by simpa using hy⟩
      simp [check] at hx
    have ⟨total, moment⟩ := measures B S
    simp only [bad, Bool.not_eq_false', decide_eq_true_eq, total, moment] at allowed
    rcases allowed with small | ⟨tight, hval⟩
    · left; change (B.edgeFinset ∩ S.sym2).card < 17; omega
    · right; exact ⟨by change (B.edgeFinset ∩ S.sym2).card = 17; omega, hval⟩
  have rightBound : ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 7,
      let B := rightHostᶜ
      let v := (B.edgeFinset ∩ S.sym2).card
      v < 17 ∨ (v = 17 ∧ (∑ v, (B.induce (S : Set (Fin 13))).degree v ^ 2) ≤ 170) := by
    let B := rightHostᶜ
    let bad (S : Finset (Fin 13)) :=
      let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
      !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card ^ 2) ≤ 170)))
    have check : ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := rightData7
    intro S hs
    have allowed : bad S = false := by
      by_contra! hy
      have hx : S ∈ ((univ : Finset (Fin 13)).powersetCard 7).filter (fun T => bad T = true) :=
        Finset.mem_filter.mpr ⟨hs, by simpa using hy⟩
      simp [check] at hx
    have ⟨total, moment⟩ := measures B S
    simp only [bad, Bool.not_eq_false', decide_eq_true_eq, total, moment] at allowed
    rcases allowed with small | ⟨tight, hval⟩
    · left; change (B.edgeFinset ∩ S.sym2).card < 17; omega
    · right; exact ⟨by change (B.edgeFinset ∩ S.sym2).card = 17; omega, hval⟩
  by_cases hl : G ⊑ leftHostᶜ
  · refine ⟨rightHost, maximal_of rightHost (by decide) (by decide),
      density (⊤ : SimpleGraph (Fin 7)) rightHost
        (fun s h => (rightBound s h).elim Nat.le_of_lt (fun z => z.1.le))
        (by rw [ncard_top]; decide), ?_⟩
    rintro ⟨r⟩
    classical
    obtain ⟨l⟩ := hl
    obtain ⟨S, hs, _, ⟨iso⟩⟩ := saturated G leftHostᶜ l hG
      (fun s h => (leftBound s h).elim Nat.le_of_lt (fun z => z.1.le))
    obtain ⟨T, ht, _, ⟨iso'⟩⟩ := saturated G rightHostᶜ r hG
      (fun s h => (rightBound s h).elim Nat.le_of_lt (fun z => z.1.le))
    have h₁ := ((leftBound S hs).resolve_left (by omega)).2
    have h₂ := ((rightBound T ht).resolve_left (by omega)).2
    have x := sq_eq _ _ iso
    have y := sq_eq _ _ iso'
    omega
  · exact ⟨leftHost, maximal_of leftHost (by decide) (by decide),
      density (⊤ : SimpleGraph (Fin 7)) leftHost
        (fun s h => (leftBound s h).elim Nat.le_of_lt (fun z => z.1.le))
        (by rw [ncard_top]; decide), hl⟩

/- ## Case n = 8, q = 20 -/

private def mask8_0 : ℕ := 822777387642256703234551838076830900798754331299012273175546532
private def mask8_1 : ℕ := 822764833055638660808762661315316885505752648441781026290401700

private def adj8_0 (i j : ℕ) : Bool :=
  match i with
  | 0 => match j with | 1 | 3 | 4 | 6 | 8 | 10 | 12 | 13 => true | _ => false
  | 1 => match j with | 0 | 2 | 3 | 5 | 7 | 10 | 12 | 13 => true | _ => false
  | 2 => match j with | 1 | 5 | 7 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 3 => match j with | 0 | 1 | 4 | 6 | 8 | 10 | 12 | 13 => true | _ => false
  | 4 => match j with | 0 | 3 | 6 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 5 => match j with | 1 | 2 | 7 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 6 => match j with | 0 | 3 | 4 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 7 => match j with | 1 | 2 | 5 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 8 => match j with | 0 | 3 | 4 | 6 | 9 | 11 | 12 | 14 => true | _ => false
  | 9 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 11 | 14 => true | _ => false
  | 10 => match j with | 0 | 1 | 2 | 3 | 5 | 7 | 12 | 13 => true | _ => false
  | 11 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 14 => true | _ => false
  | 12 => match j with | 0 | 1 | 3 | 4 | 6 | 8 | 10 | 13 => true | _ => false
  | 13 => match j with | 0 | 1 | 2 | 3 | 5 | 7 | 10 | 12 => true | _ => false
  | 14 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 11 => true | _ => false
  | _ => false

private def adj8_1 (i j : ℕ) : Bool :=
  match i with
  | 0 => match j with | 1 | 3 | 4 | 6 | 9 | 10 | 11 | 12 | 13 | 14 => true | _ => false
  | 1 => match j with | 0 | 2 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 => true | _ => false
  | 2 => match j with | 1 | 3 | 5 | 7 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 3 => match j with | 0 | 2 | 4 | 6 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 4 => match j with | 0 | 3 | 5 | 6 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 5 => match j with | 1 | 2 | 4 | 7 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 6 => match j with | 0 | 3 | 4 | 7 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 7 => match j with | 1 | 2 | 5 | 6 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 8 => match j with | 2 | 3 | 4 | 5 | 6 | 7 | 10 | 12 | 14 => true | _ => false
  | 9 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 11 | 12 | 13 => true | _ => false
  | 10 => match j with | 0 | 1 | 2 | 3 | 6 | 7 | 8 | 12 | 13 | 14 => true | _ => false
  | 11 => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 9 | 13 | 14 => true | _ => false
  | 12 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 14 => true | _ => false
  | 13 => match j with | 0 | 1 | 2 | 3 | 6 | 7 | 9 | 10 | 11 => true | _ => false
  | 14 => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 8 | 10 | 11 | 12 => true | _ => false
  | _ => false

private def k6List0 : List (List ℕ) :=
  [[0, 1, 3, 10, 12, 13], [0, 3, 4, 6, 8, 12], [1, 2, 5, 7, 10, 13],
   [2, 5, 7, 9, 11, 14], [4, 6, 8, 9, 11, 14]]

private def k5List1 : List (List ℕ) :=
  [[0, 1, 9, 11, 13], [0, 1, 10, 12, 14], [0, 3, 4, 11, 14], [0, 3, 6, 10, 13],
   [0, 4, 6, 9, 12], [1, 2, 5, 11, 14], [1, 2, 7, 10, 13], [1, 5, 7, 9, 12],
   [2, 3, 8, 10, 14], [4, 5, 8, 12, 14], [6, 7, 8, 10, 12]]

private def countAdj (adj : ℕ → ℕ → Bool) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if adj v w then 1 else 0) + countAdj adj v ws

private def edgeCount (adj : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | v :: vs => countAdj adj v vs + edgeCount adj vs

private def checkB0 : ℕ → ℕ → List ℕ → ℕ → Bool
  | _, 0, sel, edges =>
    decide (edges < 21) ||
      (decide (edges ≤ 22) && k6List0.any (fun K => K.all (fun v => sel.contains v)))
  | 0, _ + 1, _, _ => true
  | n + 1, k + 1, sel, edges =>
    checkB0 n (k + 1) sel edges && checkB0 n k (n :: sel) (edges + countAdj adj8_0 n sel)

private def checkB1 : ℕ → ℕ → List ℕ → Bool
  | _, 0, sel => k5List1.contains sel
  | 0, _ + 1, _ => true
  | n + 1, k + 1, sel =>
    checkB1 n (k + 1) sel &&
      (if sel.all (fun v => adj8_1 n v) then checkB1 n k (n :: sel) else true)

private lemma check_adj0 :
    ∀ i j : Fin 15,
      (i ≠ j ∧ !(mask8_0.testBit ((min i j).val * 15 + (max i j).val))) ↔
        adj8_0 i.val j.val = true := by decide

private lemma check_adj1 :
    ∀ i j : Fin 15,
      (i ≠ j ∧ !(mask8_1.testBit ((min i j).val * 15 + (max i j).val))) ↔
        adj8_1 i.val j.val = true := by decide

private lemma adj0_of_ge_left {i j : ℕ} (hi : 15 ≤ i) : adj8_0 i j = false := by
  unfold adj8_0
  split <;> first | omega | rfl

private lemma adj0_of_ge_right {i j : ℕ} (hj : 15 ≤ j) : adj8_0 i j = false := by
  unfold adj8_0
  split <;> first | rfl | (split <;> first | omega | rfl)

private lemma adj0_symm : ∀ i j : ℕ, adj8_0 i j = adj8_0 j i := by
  intro i j
  by_cases hi : i < 15
  · by_cases hj : j < 15
    · have h : ∀ a b : Fin 15, adj8_0 a.val b.val = adj8_0 b.val a.val := by decide
      exact h ⟨i, hi⟩ ⟨j, hj⟩
    · rw [adj0_of_ge_right (by omega), adj0_of_ge_left (by omega)]
  · rw [adj0_of_ge_left (by omega), adj0_of_ge_right (by omega)]

private lemma adj0_irrefl : ∀ i : ℕ, adj8_0 i i = false := by
  intro i
  by_cases hi : i < 15
  · have h : ∀ a : Fin 15, adj8_0 a.val a.val = false := by decide
    exact h ⟨i, hi⟩
  · exact adj0_of_ge_left (by omega)

private lemma check_k6List0 :
    k6List0.all (fun K =>
      K.length == 6 && K.Nodup && K.all (fun v => decide (v < 15)) &&
        K.all (fun u => K.all (fun w => u == w || adj8_0 u w))) = true := by decide

private lemma check_k5Pairs1 :
    k5List1.all (fun t₁ =>
      k5List1.all (fun t₂ =>
        (t₁ == t₂) || decide (t₁.countP (fun x => t₂.contains x) ≤ 2))) = true := by decide

private lemma check_k5Nodup :
    k5List1.all (fun t => decide t.Nodup) = true := by decide

set_option maxHeartbeats 4000000 in
private lemma check_B0_dense8 : checkB0 15 8 [] 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma check_B1_k5 : checkB1 15 5 [] = true := by decide +kernel

private lemma countAdj_eq_card_filter (adj : ℕ → ℕ → Bool) (v : ℕ) (L : List ℕ)
    (hnd : L.Nodup) :
    countAdj adj v L = (L.toFinset.filter (fun w => adj v w = true)).card := by
  induction L with
  | nil => simp [countAdj]
  | cons a as ih =>
    have hnd_as := (List.nodup_cons.1 hnd).2
    have hnot : a ∉ as := (List.nodup_cons.1 hnd).1
    have ih' := ih hnd_as
    simp only [countAdj, List.toFinset_cons, Finset.filter_insert]
    by_cases ha : adj v a = true
    · have hnotin : a ∉ as.toFinset.filter (fun w => adj v w = true) := by
        intro hmem
        exact hnot (List.mem_toFinset.1 (Finset.mem_filter.1 hmem).1)
      rw [if_pos ha, if_pos ha, Finset.card_insert_of_notMem hnotin, ih']
      omega
    · have haf : adj v a = false := Bool.eq_false_iff.2 ha
      rw [if_neg ha, haf, if_neg (by decide : ¬ (false = true)), ih']
      omega

private lemma two_mul_edgeCount_eq_degSum (L : List ℕ) (hnd : L.Nodup) :
    2 * edgeCount adj8_0 L =
      ∑ v ∈ L.toFinset, (L.toFinset.filter (fun w => adj8_0 v w = true)).card := by
  induction L with
  | nil => simp [edgeCount]
  | cons a as ih =>
    have hnd_as := (List.nodup_cons.1 hnd).2
    have hnot : a ∉ as := (List.nodup_cons.1 hnd).1
    have ih' := ih hnd_as
    have hca : countAdj adj8_0 a as =
        (as.toFinset.filter (fun w => adj8_0 a w = true)).card :=
      countAdj_eq_card_filter adj8_0 a as hnd_as
    have hca_symm : countAdj adj8_0 a as =
        ∑ w ∈ as.toFinset, if adj8_0 w a = true then 1 else 0 := by
      rw [hca, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro w _
      rw [adj0_symm a w]
    have ha_self : (a ∈ as.toFinset.filter (fun w => adj8_0 a w = true)) ↔ False := by
      simp [adj0_irrefl]
    have hsum_cons :
        ∑ v ∈ (a :: as).toFinset, ((a :: as).toFinset.filter (fun w => adj8_0 v w = true)).card =
          (as.toFinset.filter (fun w => adj8_0 a w = true)).card +
            ∑ v ∈ as.toFinset, ((insert a as.toFinset).filter (fun w => adj8_0 v w = true)).card := by
      rw [List.toFinset_cons, Finset.sum_insert (by simp [hnot])]
      congr 1
      rw [Finset.filter_insert, if_neg (by simp [adj0_irrefl])]
    have hsum_split :
        ∑ v ∈ as.toFinset, ((insert a as.toFinset).filter (fun w => adj8_0 v w = true)).card =
          (∑ v ∈ as.toFinset, (as.toFinset.filter (fun w => adj8_0 v w = true)).card) +
            ∑ v ∈ as.toFinset, if adj8_0 v a = true then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.filter_insert]
      by_cases hva : adj8_0 v a = true
      · have hvnot : a ∉ as.toFinset.filter (fun w => adj8_0 v w = true) := by
          intro hm; exact hnot (List.mem_toFinset.1 (Finset.mem_filter.1 hm).1)
        rw [if_pos hva, if_pos hva, Finset.card_insert_of_notMem hvnot]
      · rw [if_neg hva, if_neg hva, add_zero]
    simp only [edgeCount]
    rw [hsum_cons, hsum_split, ← ih', ← hca, ← hca_symm]
    omega

private lemma checkB0_spec (n : ℕ) : ∀ (k : ℕ) (sel : List ℕ),
    checkB0 n k sel (edgeCount adj8_0 sel) = true →
    sel.Nodup →
    (∀ w ∈ sel, n ≤ w) →
    ∀ S : Finset (Fin 15), (∀ v ∈ S, v.val < n) → S.card = k →
      ∃ L : List ℕ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ sel ∨ ∃ v ∈ S, v.val = x) ∧
        (edgeCount adj8_0 L < 21 ∨
          (edgeCount adj8_0 L ≤ 22 ∧ ∃ K ∈ k6List0, ∀ v ∈ K, v ∈ L)) := by
  induction n with
  | zero =>
    intro k sel h hnd _ S hS hcard
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      simp only [checkB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, List.elem_iff] at h
      refine ⟨sel, hnd, by simp, ?_⟩
      rcases h with hlt | ⟨hle, K, hK, hsub⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, K, hK, hsub⟩
    | succ k =>
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hS v hv
      omega
  | succ n ih =>
    intro k sel h hnd hge S hS hcard
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      simp only [checkB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, List.elem_iff] at h
      refine ⟨sel, hnd, by simp, ?_⟩
      rcases h with hlt | ⟨hle, K, hK, hsub⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, K, hK, hsub⟩
    | succ k =>
      dsimp [checkB0] at h
      rw [Bool.and_eq_true] at h
      by_cases hn15 : n < 15
      · let v₀ : Fin 15 := ⟨n, hn15⟩
        by_cases hv₀ : v₀ ∈ S
        · let S' := S.erase v₀
          have hS' : ∀ v ∈ S', v.val < n := by
            intro v hv
            obtain ⟨hne, hvS⟩ := mem_erase.1 hv
            have hvlt := hS v hvS
            have hne' : v.val ≠ n := fun heq => hne (Fin.ext heq)
            omega
          have hS'card : S'.card = k := by
            rw [card_erase_of_mem hv₀, hcard]
            omega
          have hn_not_sel : n ∉ sel := fun hmem => by have := hge n hmem; omega
          have hnd' : (n :: sel).Nodup := List.nodup_cons.2 ⟨hn_not_sel, hnd⟩
          have hge' : ∀ w ∈ n :: sel, n ≤ w := by
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hws
            · exact le_rfl
            · have := hge w hws; omega
          have hedge : edgeCount adj8_0 sel + countAdj adj8_0 n sel = edgeCount adj8_0 (n :: sel) := by
            rw [edgeCount, add_comm]
          have h2 := h.2
          rw [hedge] at h2
          obtain ⟨L, hLnd, hLmem, hLprop⟩ := ih k (n :: sel) h2 hnd' hge' S' hS' hS'card
          refine ⟨L, hLnd, fun x => ?_, hLprop⟩
          rw [hLmem]
          constructor
          · rintro (hcons | ⟨v, hv, rfl⟩)
            · rcases List.mem_cons.1 hcons with rfl | hxsel
              · exact Or.inr ⟨v₀, hv₀, rfl⟩
              · exact Or.inl hxsel
            · exact Or.inr ⟨v, mem_of_mem_erase hv, rfl⟩
          · rintro (hxsel | ⟨v, hv, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem n hxsel)
            · by_cases hveq : v = v₀
              · subst hveq
                exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨v, mem_erase.2 ⟨hveq, hv⟩, rfl⟩
        · have hS' : ∀ v ∈ S, v.val < n := by
            intro v hv
            have hvlt := hS v hv
            have hne' : v.val ≠ n := fun heq => hv₀ (by convert hv using 1; exact Fin.ext heq.symm)
            omega
          have hge' : ∀ w ∈ sel, n ≤ w := fun w hw => by have := hge w hw; omega
          exact ih (k + 1) sel h.1 hnd hge' S hS' hcard
      · have hS' : ∀ v ∈ S, v.val < n := fun v _ => lt_of_lt_of_le v.isLt (by omega)
        have hge' : ∀ w ∈ sel, n ≤ w := fun w hw => by have := hge w hw; omega
        exact ih (k + 1) sel h.1 hnd hge' S hS' hcard

private lemma checkB1_spec (n : ℕ) : ∀ (k : ℕ) (sel : List ℕ),
    checkB1 n k sel = true →
    ∀ S : Finset (Fin 15), (∀ v ∈ S, v.val < n) → S.card = k →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj8_1 u.val v.val = true) →
      (∀ u ∈ S, ∀ w ∈ sel, adj8_1 u.val w = true) →
      ∃ L ∈ k5List1, ∀ x, x ∈ L ↔ x ∈ sel ∨ ∃ v ∈ S, v.val = x := by
  induction n with
  | zero =>
    intro k sel h S hS hcard _ _
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      exact ⟨sel, List.elem_iff.1 h, by simp⟩
    | succ k =>
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hS v hv
      omega
  | succ n ih =>
    intro k sel h S hS hcard hclq hcross
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      exact ⟨sel, List.elem_iff.1 h, by simp⟩
    | succ k =>
      dsimp [checkB1] at h
      rw [Bool.and_eq_true] at h
      by_cases hn15 : n < 15
      · let v₀ : Fin 15 := ⟨n, hn15⟩
        by_cases hv₀ : v₀ ∈ S
        · let S' := S.erase v₀
          have hS' : ∀ v ∈ S', v.val < n := by
            intro v hv
            obtain ⟨hne, hvS⟩ := mem_erase.1 hv
            have hvlt := hS v hvS
            have hne' : v.val ≠ n := fun heq => hne (Fin.ext heq)
            omega
          have hS'card : S'.card = k := by
            rw [card_erase_of_mem hv₀, hcard]
            omega
          have hall_n : sel.all (fun v => adj8_1 n v) = true :=
            List.all_eq_true.2 fun w hw => hcross v₀ hv₀ w hw
          have h2 : checkB1 n k (n :: sel) = true := by
            simpa [hall_n] using h.2
          have hclq' : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → adj8_1 u.val v.val = true := fun u hu v hv =>
            hclq u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
          have hcross' : ∀ u ∈ S', ∀ w ∈ n :: sel, adj8_1 u.val w = true := by
            intro u hu w hw
            rcases List.mem_cons.1 hw with rfl | hws
            · exact hclq u (mem_of_mem_erase hu) v₀ hv₀ (mem_erase.1 hu).1
            · exact hcross u (mem_of_mem_erase hu) w hws
          obtain ⟨L, hLmem, hLiff⟩ := ih k (n :: sel) h2 S' hS' hS'card hclq' hcross'
          refine ⟨L, hLmem, fun x => ?_⟩
          rw [hLiff]
          constructor
          · rintro (hcons | ⟨v, hv, rfl⟩)
            · rcases List.mem_cons.1 hcons with rfl | hxsel
              · exact Or.inr ⟨v₀, hv₀, rfl⟩
              · exact Or.inl hxsel
            · exact Or.inr ⟨v, mem_of_mem_erase hv, rfl⟩
          · rintro (hxsel | ⟨v, hv, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem n hxsel)
            · by_cases hveq : v = v₀
              · subst hveq
                exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨v, mem_erase.2 ⟨hveq, hv⟩, rfl⟩
        · have hS' : ∀ v ∈ S, v.val < n := by
            intro v hv
            have hvlt := hS v hv
            have hne' : v.val ≠ n := fun heq => hv₀ (by convert hv using 1; exact Fin.ext heq.symm)
            omega
          exact ih (k + 1) sel h.1 S hS' hcard hclq hcross
      · have hS' : ∀ v ∈ S, v.val < n := fun v _ => lt_of_lt_of_le v.isLt (by omega)
        exact ih (k + 1) sel h.1 S hS' hcard hclq hcross

private lemma hB0_adj : ∀ i j : Fin 15,
    (maskHost 15 mask8_0)ᶜ.Adj i j ↔ adj8_0 i.val j.val = true := by
  intro i j
  rw [← check_adj0 i j]
  simp only [maskHost, SimpleGraph.compl_adj, Bool.not_eq_true']
  constructor
  · intro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    cases h : mask8_0.testBit ((min i j).val * 15 + (max i j).val)
    · rfl
    · exact absurd ⟨hne, h⟩ hnot
  · intro ⟨hne, hfalse⟩
    refine ⟨hne, fun h => ?_⟩
    rw [h.2] at hfalse
    exact Bool.noConfusion hfalse

private lemma hB1_adj : ∀ i j : Fin 15,
    (maskHost 15 mask8_1)ᶜ.Adj i j ↔ adj8_1 i.val j.val = true := by
  intro i j
  rw [← check_adj1 i j]
  simp only [maskHost, SimpleGraph.compl_adj, Bool.not_eq_true']
  constructor
  · intro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    cases h : mask8_1.testBit ((min i j).val * 15 + (max i j).val)
    · rfl
    · exact absurd ⟨hne, h⟩ hnot
  · intro ⟨hne, hfalse⟩
    refine ⟨hne, fun h => ?_⟩
    rw [h.2] at hfalse
    exact Bool.noConfusion hfalse

private lemma hC0_adj : ∀ i j : Fin 15,
    (maskHost 15 mask8_0).Adj i j ↔ i ≠ j ∧ adj8_0 i.val j.val = false := by
  intro i j
  have hb := hB0_adj i j
  simp only [SimpleGraph.compl_adj] at hb
  constructor
  · intro hadj
    refine ⟨hadj.ne, Bool.eq_false_iff.2 fun h => ?_⟩
    exact (hb.2 h).2 hadj
  · intro ⟨hne, hf⟩
    by_contra hnot
    have htrue := hb.1 ⟨hne, hnot⟩
    rw [htrue] at hf
    exact Bool.noConfusion hf

private lemma hC1_adj : ∀ i j : Fin 15,
    (maskHost 15 mask8_1).Adj i j ↔ i ≠ j ∧ adj8_1 i.val j.val = false := by
  intro i j
  have hb := hB1_adj i j
  simp only [SimpleGraph.compl_adj] at hb
  constructor
  · intro hadj
    refine ⟨hadj.ne, Bool.eq_false_iff.2 fun h => ?_⟩
    exact (hb.2 h).2 hadj
  · intro ⟨hne, hf⟩
    by_contra hnot
    have htrue := hb.1 ⟨hne, hnot⟩
    rw [htrue] at hf
    exact Bool.noConfusion hf

private lemma tri0_adj8 : ∀ a b c : Fin 15,
    a ≠ b → adj8_0 a.val b.val = false →
    a ≠ c → adj8_0 a.val c.val = false →
    b ≠ c → adj8_0 b.val c.val = false → False := by decide

private lemma max0_adj8 : ∀ u v : Fin 15, u ≠ v →
    ¬ (u ≠ v ∧ adj8_0 u.val v.val = false) →
    ∃ w : Fin 15, (u ≠ w ∧ adj8_0 u.val w.val = false) ∧
      (v ≠ w ∧ adj8_0 v.val w.val = false) := by decide

private lemma tri1_adj8 : ∀ a b c : Fin 15,
    a ≠ b → adj8_1 a.val b.val = false →
    a ≠ c → adj8_1 a.val c.val = false →
    b ≠ c → adj8_1 b.val c.val = false → False := by decide

private lemma max1_adj8 : ∀ u v : Fin 15, u ≠ v →
    ¬ (u ≠ v ∧ adj8_1 u.val v.val = false) →
    ∃ w : Fin 15, (u ≠ w ∧ adj8_1 u.val w.val = false) ∧
      (v ≠ w ∧ adj8_1 v.val w.val = false) := by decide

private lemma maximal_C0 :
    Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) (maskHost 15 mask8_0) := by
  refine maximal_of (maskHost 15 mask8_0) ?_ ?_
  · intro a b c hab hac hbc
    rw [hC0_adj] at hab hac hbc
    exact tri0_adj8 a b c hab.1 hab.2 hac.1 hac.2 hbc.1 hbc.2
  · intro u v huv hnot
    rw [hC0_adj] at hnot
    obtain ⟨w, hw1, hw2⟩ := max0_adj8 u v huv hnot
    exact ⟨w, (hC0_adj u w).2 hw1, (hC0_adj v w).2 hw2⟩

private lemma maximal_C1 :
    Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) (maskHost 15 mask8_1) := by
  refine maximal_of (maskHost 15 mask8_1) ?_ ?_
  · intro a b c hab hac hbc
    rw [hC1_adj] at hab hac hbc
    exact tri1_adj8 a b c hab.1 hab.2 hac.1 hac.2 hbc.1 hbc.2
  · intro u v huv hnot
    rw [hC1_adj] at hnot
    obtain ⟨w, hw1, hw2⟩ := max1_adj8 u v huv hnot
    exact ⟨w, (hC1_adj u w).2 hw1, (hC1_adj v w).2 hw2⟩

private lemma edgeCount_comap_B0 (f0 : Fin 8 ↪ Fin 15) :
    ((maskHost 15 mask8_0)ᶜ.comap f0).edgeSet.ncard ≤ 22 ∧
      (((maskHost 15 mask8_0)ᶜ.comap f0).edgeSet.ncard < 21 ∨
        (((maskHost 15 mask8_0)ᶜ.comap f0).edgeSet.ncard ≤ 22 ∧
          ∃ K ∈ k6List0, ∀ x ∈ K, ∃ u : Fin 8, (f0 u).val = x)) := by
  classical
  let B0 := (maskHost 15 mask8_0)ᶜ
  let G0 := B0.comap f0
  let S0 : Finset (Fin 15) := univ.map f0
  have hS0_card : S0.card = 8 := by simp [S0]
  obtain ⟨L0, hL0_nd, hL0_mem, hL0_prop⟩ :=
    checkB0_spec 15 8 [] check_B0_dense8 List.nodup_nil (by simp) S0 (fun v _ => v.isLt) hS0_card
  have hL0_toFinset : L0.toFinset = S0.image Fin.val := by
    ext x
    simp only [List.mem_toFinset, mem_image, hL0_mem, List.not_mem_nil, false_or]
  have hedge_G0 : edgeCount adj8_0 L0 = G0.edgeFinset.card := by
    have h2 : 2 * edgeCount adj8_0 L0 = 2 * G0.edgeFinset.card := by
      rw [two_mul_edgeCount_eq_degSum L0 hL0_nd, hL0_toFinset, ← G0.sum_degrees_eq_twice_card_edges]
      have hsum_img :
          ∑ x ∈ S0.image Fin.val, ((S0.image Fin.val).filter (fun w => adj8_0 x w = true)).card =
            ∑ v ∈ S0, (S0.filter (B0.Adj v)).card := by
        rw [sum_image (fun a _ b _ h => Fin.ext h)]
        apply sum_congr rfl
        intro v _
        refine card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
        · obtain ⟨u, _, rfl⟩ := mem_image.1 (mem_filter.1 hw).1
          exact u.isLt
        · intro w hw
          obtain ⟨hwimg, hadj⟩ := mem_filter.1 hw
          obtain ⟨u, huS0, rfl⟩ := mem_image.1 hwimg
          exact mem_filter.2 ⟨huS0, (hB0_adj v u).2 hadj⟩
        · intro w₁ _ w₂ _ h
          exact congrArg Fin.val h
        · intro u hu
          obtain ⟨huS0, hadj⟩ := mem_filter.1 hu
          exact ⟨u.val, mem_filter.2 ⟨mem_image_of_mem _ huS0, (hB0_adj v u).1 hadj⟩, rfl⟩
      rw [hsum_img]
      dsimp [S0]
      rw [sum_map]
      apply sum_congr rfl
      intro u _
      rw [← G0.card_neighborFinset_eq_degree]
      symm
      refine card_bij (fun w _ => f0 w) ?_ ?_ ?_
      · intro w hw
        have hadj : G0.Adj u w := (G0.mem_neighborFinset u w).1 hw
        exact mem_filter.2 ⟨mem_map.2 ⟨w, mem_univ _, rfl⟩, hadj⟩
      · intro w₁ _ w₂ _ h
        exact f0.injective h
      · intro y hy
        obtain ⟨hyS0, hadj⟩ := mem_filter.1 hy
        obtain ⟨w, _, rfl⟩ := mem_map.1 hyS0
        exact ⟨w, (G0.mem_neighborFinset u w).2 hadj, rfl⟩
    omega
  have hncard_G0 : G0.edgeSet.ncard = G0.edgeFinset.card := edgeNumber G0
  change G0.edgeSet.ncard ≤ 22 ∧ (G0.edgeSet.ncard < 21 ∨
      (G0.edgeSet.ncard ≤ 22 ∧ ∃ K ∈ k6List0, ∀ x ∈ K, ∃ u : Fin 8, (f0 u).val = x))
  constructor
  · rcases hL0_prop with hlt | ⟨hle, _⟩ <;> omega
  · rcases hL0_prop with hlt | ⟨hle, K, hKmem, hKsub⟩
    · left; omega
    · right
      refine ⟨by omega, K, hKmem, fun x hx => ?_⟩
      have hxL0 := hKsub x hx
      have hmem := (hL0_mem x).1 hxL0
      simp only [List.not_mem_nil, false_or] at hmem
      obtain ⟨v, hvS0, hvx⟩ := hmem
      obtain ⟨u, _, rfl⟩ := mem_map.1 hvS0
      exact ⟨u, hvx⟩

private lemma noK8_C0 : ¬ ((⊤ : SimpleGraph (Fin 8)) ⊑ (maskHost 15 mask8_0)ᶜ) := by
  classical
  rintro ⟨e⟩
  let f0 := e.toEmbedding
  have htop_le : (⊤ : SimpleGraph (Fin 8)) ≤ (maskHost 15 mask8_0)ᶜ.comap f0 :=
    fun _ _ h => e.toHom.map_rel' h
  have hcard_le : (⊤ : SimpleGraph (Fin 8)).edgeSet.ncard ≤
      ((maskHost 15 mask8_0)ᶜ.comap f0).edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_mono htop_le)
  have htop_card : (⊤ : SimpleGraph (Fin 8)).edgeSet.ncard = 28 := by
    rw [ncard_top]; decide
  have hbound := (edgeCount_comap_B0 f0).1
  omega

private lemma noK8_C1 : ¬ ((⊤ : SimpleGraph (Fin 8)) ⊑ (maskHost 15 mask8_1)ᶜ) := by
  classical
  rintro ⟨e⟩
  let f1 := e.toEmbedding
  let K : Finset (Fin 8) := univ.filter (fun x : Fin 8 => x.val < 6)
  have hK_card : K.card = 6 := by decide
  let u : Fin 8 := 0
  let v : Fin 8 := 1
  have huK : u ∈ K := by decide
  have hvK : v ∈ K := by decide
  have huv : u ≠ v := by decide
  let T1 : Finset (Fin 15) := (K.erase u).map f1
  let T2 : Finset (Fin 15) := (K.erase v).map f1
  have hT1_card : T1.card = 5 := by rw [card_map, card_erase_of_mem huK, hK_card]
  have hT2_card : T2.card = 5 := by rw [card_map, card_erase_of_mem hvK, hK_card]
  have hclq : ∀ x ∈ univ.map f1, ∀ y ∈ univ.map f1, x ≠ y → adj8_1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := mem_map.1 hx
    obtain ⟨b, _, rfl⟩ := mem_map.1 hy
    have hab : a ≠ b := fun h => hxy (congrArg f1 h)
    exact (hB1_adj _ _).1 (e.toHom.map_rel' hab)
  have hT1_clq : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → adj8_1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := mem_map.1 hx
    obtain ⟨b, _, rfl⟩ := mem_map.1 hy
    exact hclq _ (mem_map.2 ⟨a, mem_univ _, rfl⟩) _ (mem_map.2 ⟨b, mem_univ _, rfl⟩) hxy
  have hT2_clq : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → adj8_1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := mem_map.1 hx
    obtain ⟨b, _, rfl⟩ := mem_map.1 hy
    exact hclq _ (mem_map.2 ⟨a, mem_univ _, rfl⟩) _ (mem_map.2 ⟨b, mem_univ _, rfl⟩) hxy
  obtain ⟨L1, hL1_mem, hL1_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T1 (fun w _ => w.isLt) hT1_card hT1_clq (by simp)
  obtain ⟨L2, hL2_mem, hL2_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T2 (fun w _ => w.isLt) hT2_card hT2_clq (by simp)
  have hL1_ne_L2 : L1 ≠ L2 := by
    intro heq
    have hv_in : (f1 v).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f1 v, mem_map.2 ⟨v, mem_erase.2 ⟨huv.symm, hvK⟩, rfl⟩, rfl⟩)
    rw [heq] at hv_in
    rcases (hL2_iff _).1 hv_in with hnil | ⟨w, hwT2, hwval⟩
    · simp at hnil
    · have hw_eq : w = f1 v := Fin.ext hwval
      subst hw_eq
      obtain ⟨z, hz, hzv⟩ := mem_map.1 hwT2
      have hzv' : z = v := f1.injective hzv
      exact (mem_erase.1 hz).1 hzv'
  have hpair := List.all_eq_true.1 (List.all_eq_true.1 check_k5Pairs1 L1 hL1_mem) L2 hL2_mem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
  have hcount_le : L1.countP (fun x => L2.contains x) ≤ 2 := hpair.resolve_left hL1_ne_L2
  have hL1_nd : L1.Nodup := of_decide_eq_true (List.all_eq_true.1 check_k5Nodup L1 hL1_mem)
  let I4 : Finset (Fin 15) := ((K.erase u).erase v).map f1
  have hI4_card : I4.card = 4 := by
    have hv_in_Ku : v ∈ K.erase u := mem_erase.2 ⟨huv.symm, hvK⟩
    rw [card_map, card_erase_of_mem hv_in_Ku, card_erase_of_mem huK, hK_card]
  have hI4_le : I4.card ≤ L1.countP (fun x => L2.contains x) := by
    have hcount_eq : L1.countP (fun x => L2.contains x) =
        (L1.filter (fun x => L2.contains x)).toFinset.card := by
      rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (hL1_nd.filter _)]
    rw [hcount_eq]
    refine card_le_card_of_injOn Fin.val ?_ (fun a _ b _ h => Fin.ext h)
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hw
    have hz_u : z ∈ K.erase u := mem_of_mem_erase hz
    have hz_v : z ∈ K.erase v :=
      mem_erase.2 ⟨(mem_erase.1 hz).1, mem_of_mem_erase hz_u⟩
    have h1 : (f1 z).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f1 z, mem_map.2 ⟨z, hz_u, rfl⟩, rfl⟩)
    have h2 : (f1 z).val ∈ L2 :=
      (hL2_iff _).2 (Or.inr ⟨f1 z, mem_map.2 ⟨z, hz_v, rfl⟩, rfl⟩)
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨h1, List.elem_iff.2 h2⟩)
  omega

private lemma cap8 (f0 f1 : Fin 8 ↪ Fin 15) :
    let G0 := (maskHost 15 mask8_0)ᶜ.comap f0
    let G1 := (maskHost 15 mask8_1)ᶜ.comap f1
    (G0 ⊓ G1).edgeSet.ncard ≤ 20 := by
  classical
  let B0 := (maskHost 15 mask8_0)ᶜ
  let B1 := (maskHost 15 mask8_1)ᶜ
  let G0 := B0.comap f0
  let G1 := B1.comap f1
  let D := G0 ⊓ G1
  change D.edgeSet.ncard ≤ 20
  by_contra hgt
  have hD_ge : 21 ≤ D.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hD_le_G0 : D ≤ G0 := inf_le_left
  have hD_le_G1 : D ≤ G1 := inf_le_right
  have hDe_sub_G0 : D.edgeFinset ⊆ G0.edgeFinset := SimpleGraph.edgeFinset_mono hD_le_G0
  have hG0_ge : 21 ≤ G0.edgeFinset.card := le_trans hD_ge (card_le_card hDe_sub_G0)
  have hG0_bound := edgeCount_comap_B0 f0
  change G0.edgeSet.ncard ≤ 22 ∧ (G0.edgeSet.ncard < 21 ∨
      (G0.edgeSet.ncard ≤ 22 ∧ ∃ K ∈ k6List0, ∀ x ∈ K, ∃ u : Fin 8, (f0 u).val = x)) at hG0_bound
  rw [edgeNumber G0] at hG0_bound
  obtain ⟨hG0_le, hG0_cases⟩ := hG0_bound
  rcases hG0_cases with hlt21 | ⟨_, KL, hKL_mem, hKL_sub⟩
  · omega
  have hKL_ok := List.all_eq_true.1 check_k6List0 KL hKL_mem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hKL_ok
  obtain ⟨⟨⟨hKL_len, hKL_nd⟩, hKL_lt⟩, hKL_clq⟩ := hKL_ok
  let K0 : Finset (Fin 15) := univ.filter (fun v => v.val ∈ KL)
  have hK0_card : K0.card = 6 := by
    have hbij : K0.card = KL.toFinset.card := by
      refine card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        exact List.mem_toFinset.2 (mem_filter.1 hv).2
      · intro v₁ _ v₂ _ h
        exact Fin.ext h
      · intro x hx
        have hxKL : x ∈ KL := List.mem_toFinset.1 hx
        exact ⟨⟨x, hKL_lt x hxKL⟩, mem_filter.2 ⟨mem_univ _, hxKL⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hKL_nd, hKL_len]
  have hK0_clq : ∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → B0.Adj x y := by
    intro x hx y hy hxy
    have hxKL : x.val ∈ KL := (mem_filter.1 hx).2
    have hyKL : y.val ∈ KL := (mem_filter.1 hy).2
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    exact (hB0_adj x y).2 ((hKL_clq x.val hxKL y.val hyKL).resolve_left hne)
  let K : Finset (Fin 8) := univ.filter (fun u => f0 u ∈ K0)
  have hK_map : K.map f0 = K0 := by
    ext v
    simp only [K, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hv
      obtain ⟨u, hu⟩ := hKL_sub v.val (mem_filter.1 hv).2
      exact ⟨u, (Fin.ext hu) ▸ hv, Fin.ext hu⟩
  have hK_card : K.card = 6 := by
    have := card_map (s := K) f0
    rw [hK_map, hK0_card] at this
    exact this.symm
  have hK_clq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G0.Adj x y := fun x hx y hy hxy =>
    hK0_clq (f0 x) (mem_filter.1 hx).2 (f0 y) (mem_filter.1 hy).2 (f0.injective.ne hxy)
  have hdiff_le : (G0.edgeFinset \ D.edgeFinset).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hDe_sub_G0
    omega
  have hexists_uv : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧
      (∀ x ∈ K.erase u, ∀ y ∈ K.erase u, x ≠ y → D.Adj x y) ∧
      (∀ x ∈ K.erase v, ∀ y ∈ K.erase v, x ≠ y → D.Adj x y) := by
    have hK_two : ∃ u ∈ K, ∃ v ∈ K, u ≠ v := by
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < K.card)
      obtain ⟨v, hv⟩ := card_pos.1
        (by rw [card_erase_of_mem hu]; omega : 0 < (K.erase u).card)
      exact ⟨u, hu, v, (mem_erase.1 hv).2, (mem_erase.1 hv).1.symm⟩
    by_cases h0 : (G0.edgeFinset \ D.edgeFinset).card = 0
    · have hempty : G0.edgeFinset \ D.edgeFinset = ∅ := card_eq_zero.1 h0
      have hall : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → D.Adj x y := by
        intro x hx y hy hxy
        have hG0e : s(x, y) ∈ G0.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hK_clq x hx y hy hxy)
        by_contra hnotD
        have hmem : s(x, y) ∈ G0.edgeFinset \ D.edgeFinset :=
          mem_sdiff.2 ⟨hG0e, fun hD => hnotD (SimpleGraph.mem_edgeFinset.1 hD)⟩
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      obtain ⟨u, hu, v, hv, huv⟩ := hK_two
      exact ⟨u, hu, v, hv, huv,
        fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy,
        fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
    · have h1 : (G0.edgeFinset \ D.edgeFinset).card = 1 := by omega
      obtain ⟨e₀, he₀⟩ := card_eq_one.1 h1
      induction e₀ using Sym2.ind with
      | _ p q =>
        have hpq_mem : s(p, q) ∈ G0.edgeFinset := by
          have : s(p, q) ∈ G0.edgeFinset \ D.edgeFinset := by
            rw [he₀]; exact mem_singleton_self _
          exact (mem_sdiff.1 this).1
        have hpq_ne : p ≠ q := G0.ne_of_adj (SimpleGraph.mem_edgeFinset.1 hpq_mem)
        have hD_of_ne : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s(x, y) ≠ s(p, q) → D.Adj x y := by
          intro x hx y hy hxy hne
          have hG0e : s(x, y) ∈ G0.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hK_clq x hx y hy hxy)
          by_contra hnotD
          have hmem : s(x, y) ∈ G0.edgeFinset \ D.edgeFinset :=
            mem_sdiff.2 ⟨hG0e, fun hD => hnotD (SimpleGraph.mem_edgeFinset.1 hD)⟩
          rw [he₀, mem_singleton] at hmem
          exact hne hmem
        by_cases hboth : p ∈ K ∧ q ∈ K
        · refine ⟨p, hboth.1, q, hboth.2, hpq_ne, ?_, ?_⟩
          · intro x hx y hy hxy
            refine hD_of_ne x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy ?_
            intro heq
            have hp_in : p ∈ s(x, y) := heq ▸ Sym2.mem_mk_left p q
            rcases Sym2.mem_iff.1 hp_in with rfl | rfl
            · exact (mem_erase.1 hx).1 rfl
            · exact (mem_erase.1 hy).1 rfl
          · intro x hx y hy hxy
            refine hD_of_ne x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy ?_
            intro heq
            have hq_in : q ∈ s(x, y) := heq ▸ Sym2.mem_mk_right p q
            rcases Sym2.mem_iff.1 hq_in with rfl | rfl
            · exact (mem_erase.1 hx).1 rfl
            · exact (mem_erase.1 hy).1 rfl
        · obtain ⟨u, hu, v, hv, huv⟩ := hK_two
          have hall : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → D.Adj x y := by
            intro x hx y hy hxy
            refine hD_of_ne x hx y hy hxy ?_
            intro heq
            have hp_in : p ∈ s(x, y) := heq ▸ Sym2.mem_mk_left p q
            have hq_in : q ∈ s(x, y) := heq ▸ Sym2.mem_mk_right p q
            have hpK : p ∈ K := by rcases Sym2.mem_iff.1 hp_in with rfl | rfl <;> assumption
            have hqK : q ∈ K := by rcases Sym2.mem_iff.1 hq_in with rfl | rfl <;> assumption
            exact hboth ⟨hpK, hqK⟩
          exact ⟨u, hu, v, hv, huv,
            fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy,
            fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
  obtain ⟨u, huK, v, hvK, huv, hclq_u, hclq_v⟩ := hexists_uv
  let T1 : Finset (Fin 15) := (K.erase u).map f1
  let T2 : Finset (Fin 15) := (K.erase v).map f1
  have hT1_card : T1.card = 5 := by rw [card_map, card_erase_of_mem huK, hK_card]
  have hT2_card : T2.card = 5 := by rw [card_map, card_erase_of_mem hvK, hK_card]
  have hT1_clq : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → adj8_1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact (hB1_adj _ _).1 (hD_le_G1 (hclq_u a ha b hb fun h => hxy (congrArg f1 h)))
  have hT2_clq : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → adj8_1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact (hB1_adj _ _).1 (hD_le_G1 (hclq_v a ha b hb fun h => hxy (congrArg f1 h)))
  obtain ⟨L1, hL1_mem, hL1_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T1 (fun w _ => w.isLt) hT1_card hT1_clq (by simp)
  obtain ⟨L2, hL2_mem, hL2_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T2 (fun w _ => w.isLt) hT2_card hT2_clq (by simp)
  have hL1_ne_L2 : L1 ≠ L2 := by
    intro heq
    have hv_in : (f1 v).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f1 v, mem_map.2 ⟨v, mem_erase.2 ⟨huv.symm, hvK⟩, rfl⟩, rfl⟩)
    rw [heq] at hv_in
    rcases (hL2_iff _).1 hv_in with hnil | ⟨w, hwT2, hwval⟩
    · simp at hnil
    · have hw_eq : w = f1 v := Fin.ext hwval
      subst hw_eq
      obtain ⟨z, hz, hzv⟩ := mem_map.1 hwT2
      have hzv' : z = v := f1.injective hzv
      exact (mem_erase.1 hz).1 hzv'
  have hpair := List.all_eq_true.1 (List.all_eq_true.1 check_k5Pairs1 L1 hL1_mem) L2 hL2_mem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
  have hcount_le : L1.countP (fun x => L2.contains x) ≤ 2 := hpair.resolve_left hL1_ne_L2
  have hL1_nd : L1.Nodup := of_decide_eq_true (List.all_eq_true.1 check_k5Nodup L1 hL1_mem)
  let I4 : Finset (Fin 15) := ((K.erase u).erase v).map f1
  have hI4_card : I4.card = 4 := by
    have hv_in_Ku : v ∈ K.erase u := mem_erase.2 ⟨huv.symm, hvK⟩
    rw [card_map, card_erase_of_mem hv_in_Ku, card_erase_of_mem huK, hK_card]
  have hI4_le : I4.card ≤ L1.countP (fun x => L2.contains x) := by
    have hcount_eq : L1.countP (fun x => L2.contains x) =
        (L1.filter (fun x => L2.contains x)).toFinset.card := by
      rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (hL1_nd.filter _)]
    rw [hcount_eq]
    refine card_le_card_of_injOn Fin.val ?_ (fun a _ b _ h => Fin.ext h)
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hw
    have hz_u : z ∈ K.erase u := mem_of_mem_erase hz
    have hz_v : z ∈ K.erase v :=
      mem_erase.2 ⟨(mem_erase.1 hz).1, mem_of_mem_erase hz_u⟩
    have h1 : (f1 z).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f1 z, mem_map.2 ⟨z, hz_u, rfl⟩, rfl⟩)
    have h2 : (f1 z).val ∈ L2 :=
      (hL2_iff _).2 (Or.inr ⟨f1 z, mem_map.2 ⟨z, hz_v, rfl⟩, rfl⟩)
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨h1, List.elem_iff.2 h2⟩)
  omega

private lemma case8 (G : SimpleGraph (Fin 8)) (hG : G.edgeSet.ncard = 21) :
    ∃ C : SimpleGraph (Fin 15), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧
      ¬ ((⊤ : SimpleGraph (Fin 8)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ) := by
  classical
  by_cases h0 : G ⊑ (maskHost 15 mask8_0)ᶜ
  · refine ⟨maskHost 15 mask8_1, maximal_C1, noK8_C1, ?_⟩
    intro h1
    obtain ⟨e0⟩ := h0
    obtain ⟨e1⟩ := h1
    have hG_le : G ≤ (maskHost 15 mask8_0)ᶜ.comap e0.toEmbedding ⊓
        (maskHost 15 mask8_1)ᶜ.comap e1.toEmbedding :=
      le_inf (fun _ _ h => e0.toHom.map_rel' h) (fun _ _ h => e1.toHom.map_rel' h)
    have hcard_le : G.edgeSet.ncard ≤
        ((maskHost 15 mask8_0)ᶜ.comap e0.toEmbedding ⊓
          (maskHost 15 mask8_1)ᶜ.comap e1.toEmbedding).edgeSet.ncard :=
      Set.ncard_le_ncard (edgeSet_mono hG_le)
    have hcap := cap8 e0.toEmbedding e1.toEmbedding
    omega
  · exact ⟨maskHost 15 mask8_0, maximal_C0, noK8_C0, h0⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2.H2 := by
  intro h9 h10 h11 h12 n q hnq G hGc hGe
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnq
  rcases hnq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact case5 G hGe
  · exact case6 G hGe
  · exact case7 G hGe
  · exact case8 G hGe
  · exact h9 G hGc hGe
  · exact h10 G hGc hGe
  · exact h11 G hGc hGe
  · exact h12 G hGc hGe

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2_H2_R1
