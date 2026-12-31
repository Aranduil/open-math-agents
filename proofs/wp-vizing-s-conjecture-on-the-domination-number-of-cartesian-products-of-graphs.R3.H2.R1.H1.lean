import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3_H2_R1
import Mathlib

-- Step wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R3.H2.R1.H1
-- Credit: @CainMinami
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/proofs/wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6542ddc8d1c44a9bcea36ae8ae2258db60517103/reductions/wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6542ddc8d1c44a9bcea36ae8ae2258db60517103/proofs/wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R2.H1.lean (via LTS Wiki)

/-!
Vizing domination conjecture for all finite graphs G with at most 10 vertices
and all finite graphs H:
  dominationNumber G * dominationNumber H <= dominationNumber (G □ H).

Proof outline (strong induction on |V(G)| <= 10):
1. gamma(G) <= 1: trivial.
2. gamma(G) = 2: Barcalkin-German clique decomposition via a maximal clique.
3. gamma(G) = 3: reused accepted VizingThreeExtension.lift_three proof
   (adapted from @drdedge, @chenran818, @Cameron-Lyons, @mht77,
    @shunendo181-boop, and @YevhenDiachenko0 via LTS Wiki).
4. Disconnected G: split along a proper nonempty cut into smaller induced
   subgraphs and apply the strong induction hypothesis.
5. Connected G with gamma(G) >= 4:
   - Bollobas-Cockayne (1979) yields a minimum dominating set D with external
     private neighbors, hence 2 * gamma(G) <= |V(G)|.
   - When 2 * gamma(G) = |V(G)| (covering (8,4) and (10,5)), pairing each u in D
     with its external private neighbor gives a gamma(G)-clique partition and
     Barcalkin-German applies.
   - Remaining cases are (|V(G)|, gamma(G)) in {(9, 4), (10, 4)}. Replace G by
     an edge-maximal supergraph K with gamma(K) = 4 (still connected and
     4-edge-critical).
   - If some vertex v has |V(K)| <= |N_K[v]| + 3, then V(K) \ N_K[v] is a
     2-packing of size 3, and the 1-color swap theorem (Hartnell-Rall / Traverso)
     gives 4 * gamma(H) <= gamma(K □ H).
   - Otherwise max closed neighborhood size is <= 5 (n = 9) or <= 6 (n = 10).
     Symmetry on the Bollobas-Cockayne frame reduces to 4 orbits (n = 9) and
     22 orbits (n = 10). Kernel-checked binary branch-and-bound certificates
     prove every remaining graph has a 2-packing of size 3, a 4-clique
     partition, or (for n = 10) is isomorphic to the unique exceptional
     4-edge-critical 10-vertex graph g1Graph, handled directly via a
     pendant-pair split and 3-color projection with 2 exceptional states.
-/

namespace VizingThreeExtension
open SimpleGraph OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

private theorem exists_min {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = dominationNumber G ∧ IsDominatingSet G (S : Set V) := by
  classical
  exact Nat.sInf_mem (s := {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G (S : Set V)})
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩

private theorem le_card {V : Type} (G : SimpleGraph V) (S : Finset V)
    (hS : IsDominatingSet G (S : Set V)) : dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

private theorem gamma_anti {V : Type} [Fintype V] {G K : SimpleGraph V} (h : G ≤ K) :
    dominationNumber K ≤ dominationNumber G := by
  obtain ⟨D, hc, hd⟩ := exists_min G
  rw [←hc]
  apply le_card
  intro v
  rcases hd v with hv | ⟨s,hs,hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨s,hs,h hadj⟩

theorem extension {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ K : SimpleGraph V, G≤K ∧ dominationNumber K = dominationNumber G ∧
      ∀ L : SimpleGraph V, K < L → dominationNumber L < dominationNumber K := by
  classical
  let s : Set (SimpleGraph V) := {K | G ≤ K ∧ dominationNumber K = dominationNumber G}
  obtain ⟨K,hK⟩ := (Set.toFinite s).exists_maximal ⟨G,le_rfl,rfl⟩
  obtain ⟨hGK, he⟩ := hK.1
  refine ⟨K, hGK, he, ?_⟩
  intro L hKL
  have ha := gamma_anti hKL.le
  by_contra! hnot
  have hs : L ∈ s := ⟨hGK.trans hKL.le, (le_antisymm ha hnot).trans he⟩
  exact not_le_of_gt hKL (hK.2 hs hKL.le)

private theorem prod_mono {V W : Type} {G K : SimpleGraph V} {H L : SimpleGraph W}
    (h : G≤K) (h' : H≤L) : (G □ H) ≤ (K □ L) := by
  intro v w hadj
  rw [boxProd_adj] at hadj ⊢
  rcases hadj with ⟨ha,he⟩ | ⟨ha,he⟩
  · exact Or.inl ⟨h ha,he⟩
  · exact Or.inr ⟨h' ha,he⟩

theorem nonedge_certificate {V : Type} [Fintype V] (K : SimpleGraph V)
    (hK : ∀ L : SimpleGraph V, K < L → dominationNumber L < dominationNumber K)
    (v w : V) (hne : v≠w) (hnadj : ¬ K.Adj v w) :
    ∃ D : Finset V, D.card+1=dominationNumber K ∧
      ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, K.Adj x d) ∨
       (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, K.Adj x d)) := by
  classical
  let L := K ⊔ SimpleGraph.edge v w
  have hKL : K < L := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    apply hnadj
    rw [he]
    exact (sup_adj _ _ _ _).2 (Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩, hne⟩))
  obtain ⟨D,hD,hd⟩ := exists_min L
  have hlt : D.card < dominationNumber K := hD ▸ hK L hKL
  have hnD : ¬ IsDominatingSet K (D : Set V) := by
    intro h
    exact (not_le_of_gt hlt) (le_card K D h)
  unfold IsDominatingSet at hnD
  push Not at hnD
  obtain ⟨x,hx,hxad⟩ := hnD
  have hx' : x∉D := hx
  rcases hd x with hm | ⟨y,hy,hadj⟩
  · exact False.elim (hx hm)
  have hadj' := (sup_adj _ _ _ _).1 hadj
  rcases hadj' with h | h
  · exact False.elim (hxad y hy h)
  · have hh := ((edge_adj _ _ _ _).1 h).1
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hrest : ∀ z : V, z≠x → z ∈ D ∨ ∃ d ∈ D, K.Adj z d := by
        intro z hzx
        rcases hd z with hm | ⟨d,hdm,hzd⟩
        · left; exact hm
        rcases (sup_adj _ _ _ _).1 hzd with h | h
        · exact Or.inr ⟨d,hdm,h⟩
        rcases ((edge_adj _ _ _ _).1 h).1 with ⟨e,_⟩ | ⟨_,e⟩
        · contradiction
        · exact False.elim (hx' (e ▸ hdm))
      have hplus : IsDominatingSet K (↑(insert x D) : Set V) := by
        intro z
        by_cases hzx : z=x
        · left; simp [hzx]
        rcases hrest z hzx with hm | ⟨d, hdm, hadj⟩
        · left; simpa using Finset.mem_insert_of_mem hm
        · right; exact ⟨d,Finset.mem_insert_of_mem hdm,hadj⟩
      have hu := le_card K (insert x D) hplus
      rw [Finset.card_insert_of_notMem hx'] at hu
      exact ⟨D, by omega, Or.inl ⟨hy,hrest⟩⟩
    · have hrest : ∀ z : V, z≠x → z ∈ D ∨ ∃ d ∈ D, K.Adj z d := by
        intro z hzx
        rcases hd z with hm | ⟨d,hdm,hzd⟩
        · left; exact hm
        rcases (sup_adj _ _ _ _).1 hzd with h | h
        · exact Or.inr ⟨d,hdm,h⟩
        rcases ((edge_adj _ _ _ _).1 h).1 with ⟨_,e⟩ | ⟨e,_⟩
        · exact False.elim (hx' (e ▸ hdm))
        · contradiction
      have hplus : IsDominatingSet K (↑(insert x D) : Set V) := by
        intro z
        by_cases hzx : z=x
        · left; simp [hzx]
        rcases hrest z hzx with hm | ⟨d, hdm, hadj⟩
        · left; simpa using Finset.mem_insert_of_mem hm
        · right; exact ⟨d,Finset.mem_insert_of_mem hdm,hadj⟩
      have hu := le_card K (insert x D) hplus
      rw [Finset.card_insert_of_notMem hx'] at hu
      exact ⟨D, by omega, Or.inr ⟨hy,hrest⟩⟩

namespace WP_Vizing_R2_H1

open SimpleGraph Finset
open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

private lemma wp_exists_min {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset V, IsDominatingSet G (D : Set V) ∧ D.card = dominationNumber G := by
  classical
  have h := Nat.sInf_mem
    (s := {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G (S : Set V)})
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩
  rcases h with ⟨S, hSc, hSd⟩
  exact ⟨S, hSd, hSc⟩

private lemma wp_le_card {V : Type} (G : SimpleGraph V) (S : Finset V)
    (hS : IsDominatingSet G (S : Set V)) : dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

private lemma boxProd_comm_le {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    dominationNumber (H □ G) ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hD, hDc⟩ := wp_exists_min (G □ H)
  refine (wp_le_card (H □ G) (D.image Prod.swap) fun v => ?_).trans (hDc ▸ Finset.card_image_le)
  rcases hD v.swap with h | ⟨w, hw, hadj⟩
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_coe.mp h, Prod.swap_swap v⟩))
  · refine Or.inr ⟨w.swap, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw)), ?_⟩
    simpa [boxProd_adj, or_comm, and_comm] using hadj

section GammaThree
namespace Vz3Red
open SimpleGraph Finset
def H1 : Prop :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β) (m : β → ℕ)
    (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
    (∀ y, ∀ s ∈ L y, s.card ≤ m y) →
    (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) →
    (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) →
    (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
      (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) →
    (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
      ∃ s : Finset (Fin 3), s.card ≤ m y ∧
        (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
        (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
          i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) →
    ∃ C : β → Finset (Fin 3), (∀ y, (C y).card ≤ m y) ∧
      ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y'

/-- Local lemma (Brešar's case analysis): for `G` with `γ(G) = 3` in normal form and the fibres
`W` of a dominating set of `G □ H`, the data of `H1` exist with `m y = |W y|`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α),
    dominationNumber G = 3 →
    (∃ a b c : α, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c) →
    (∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y') →
    ∃ (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
      (∀ y, ∀ s ∈ L y, s.card ≤ (W y).card) ∧
      (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) ∧
      (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) ∧
      (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
        (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) ∧
      (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
        ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
          (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
          (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
            i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y''))

/-- The counting: colour sets on the fibres of a dominating set, of sizes at most the fibre
sizes and seeing every colour in each closed neighbourhood, give `3 γ(H) ≤ |D|`. -/
lemma three_mul_le_of_colouring {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β)
    (n : β → ℕ) (C : β → Finset (Fin 3)) (hc : ∀ y, (C y).card ≤ n y)
    (hcov : ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y') :
    3 * dominationNumber H ≤ ∑ y, n y := by
  have hS : ∀ i : Fin 3, dominationNumber H ≤ (univ.filter fun y => i ∈ C y).card := by
    intro i
    refine wp_le_card H _ fun v => ?_
    rcases hcov v i with h | ⟨y', hy', h⟩
    · exact .inl (by simpa using h)
    · exact .inr ⟨y', by simpa using h, hy'⟩
  have hsum : ∑ i : Fin 3, (univ.filter fun y => i ∈ C y).card = ∑ y, (C y).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_boole]
    simp
  have h3 := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => hS i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum] at h3
  exact h3.trans (sum_le_sum fun y _ => hc y)

theorem main (hB : H1) (hC : H2) {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hG : dominationNumber G = 3)
    (habc : ∃ a b c : α, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c) :
    3 * dominationNumber H ≤ dominationNumber (G □ H) := by
  obtain ⟨D, hD, hDc⟩ := wp_exists_min (G □ H)
  set W : β → Finset α := fun y => (D.filter fun p => p.2 = y).image Prod.fst with hW
  have hdom : ∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y' := by
    intro y x
    rcases hD (x, y) with h | ⟨⟨x', y'⟩, hw, hadj⟩
    · exact .inl (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)
    · rcases boxProd_adj.1 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr (.inl ⟨x', mem_image.2 ⟨(x', y'), mem_filter.2 ⟨mem_coe.1 hw, h2.symm⟩, rfl⟩,
          h1⟩)
      · exact .inr (.inr ⟨y', h1, mem_image.2 ⟨(x', y'), mem_filter.2 ⟨mem_coe.1 hw, rfl⟩,
          h2.symm⟩⟩)
  obtain ⟨L, U, k, w, h1, h2, h3, h4, h5⟩ := hC G H W hG habc hdom
  obtain ⟨C, hCc, hcov⟩ := hB H (fun y => (W y).card) L U k w h1 h2 h3 h4 h5
  have hWc : ∀ y, (W y).card = (D.filter fun p => p.2 = y).card := fun y =>
    card_image_of_injOn fun p hp q hq hpq => Prod.ext hpq
      ((mem_filter.1 (mem_coe.1 hp)).2.trans (mem_filter.1 (mem_coe.1 hq)).2.symm)
  have hsum : ∑ y, (W y).card = D.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) fun p _ => mem_univ p.2]
    exact sum_congr rfl fun y _ => hWc y
  rw [← hDc, ← hsum]
  exact three_mul_le_of_colouring H _ C hCc hcov

end Vz3Red

namespace ChildH1
/-
# The global lemma: scheduling the fibres

Credit: @mht77

Step H1 of the reduction for Vizing's inequality when `γ(G) = 3` (Sun 2004; shorter proof by
Brešar 2015). The ordering argument here (witness scheduling) is our repair of a step the
published proof leaves unjustified.

`vz3_schedule` (Lemma A): a fibre with a coloured witness adapts to it, and when no uncoloured
fibre has a coloured witness, an uncoloured fibre is coloured together with its (uncoloured)
witness. Colours once chosen never change, so every certificate stays valid. Then every late
fibre is finished against the colouring of the non-late fibres, and coverage is checked colour by
colour.
-/

open Finset

namespace VzInner

theorem vz3_schedule {β σ : Type} [Fintype β] [DecidableEq β] [Inhabited σ] (A : Finset β)
    (St : β → Set σ) (w : β → β) (R : β → β → σ → σ → Prop)
    (hA1 : ∀ y, y ∉ A → ∃ s, s ∈ St y)
    (hA2 : ∀ y ∈ A, w y ≠ y ∧ ∀ s' ∈ St (w y), ∃ s ∈ St y, R y (w y) s s')
    (hA3 : ∀ y ∈ A, w y ∈ A → ∃ s ∈ St y, ∃ s' ∈ St (w y), R y (w y) s s' ∧ R (w y) y s' s) :
    ∃ f : β → σ, (∀ y, f y ∈ St y) ∧ ∀ y ∈ A, ∃ y', R y y' (f y) (f y') := by
  classical
  let P : Finset β → Prop := fun S => ∃ f : β → σ, (∀ y ∈ S, f y ∈ St y) ∧
    ∀ y ∈ S, y ∈ A → ∃ y' ∈ S, R y y' (f y) (f y')
  have step : ∀ n, ∀ S : Finset β, (univ \ S).card = n → (∀ y, y ∉ A → y ∈ S) → P S → P univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro S hn hSA hP
    by_cases hS : S = univ
    · exact hS ▸ hP
    obtain ⟨y0, hy0⟩ : ∃ y, y ∉ S := by
      by_contra h
      push Not at h
      exact hS (eq_univ_of_forall h)
    obtain ⟨f, hf, hcert⟩ := hP
    have hlt : ∀ T : Finset β, S ⊂ T → (univ \ T).card < n := fun T hT => by
      have h1 := card_lt_card hT
      have h2 := card_le_univ T
      rw [← hn, card_univ_sdiff, card_univ_sdiff]
      omega
    by_cases hc1 : ∃ y, y ∉ S ∧ w y ∈ S
    · obtain ⟨y, hyS, hwS⟩ := hc1
      have hyA : y ∈ A := by
        by_contra h
        exact hyS (hSA y h)
      obtain ⟨hwy, hadapt⟩ := hA2 y hyA
      obtain ⟨s, hs, hR⟩ := hadapt (f (w y)) (hf _ hwS)
      refine ih _ (hlt (insert y S) (ssubset_insert hyS)) (insert y S) rfl
        (fun z hz => mem_insert_of_mem (hSA z hz)) ⟨Function.update f y s, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · simpa using hs
        · have hzy : z ≠ y := fun h => hyS (h ▸ hz)
          rw [Function.update_of_ne hzy]
          exact hf z hz
      · intro z hz hzA
        rcases mem_insert.1 hz with rfl | hz
        · refine ⟨w z, mem_insert_of_mem hwS, ?_⟩
          rw [Function.update_self, Function.update_of_ne hwy]
          exact hR
        · have hzy : z ≠ y := fun h => hyS (h ▸ hz)
          obtain ⟨z', hz', hRz⟩ := hcert z hz hzA
          have hz'y : z' ≠ y := fun h => hyS (h ▸ hz')
          refine ⟨z', mem_insert_of_mem hz', ?_⟩
          rw [Function.update_of_ne hzy, Function.update_of_ne hz'y]
          exact hRz
    · push Not at hc1
      have hyA : y0 ∈ A := by
        by_contra h
        exact hy0 (hSA y0 h)
      have hwS : w y0 ∉ S := hc1 y0 hy0
      have hwA : w y0 ∈ A := by
        by_contra h
        exact hwS (hSA _ h)
      have hwy : w y0 ≠ y0 := (hA2 y0 hyA).1
      obtain ⟨s, hs, s', hs', hR1, hR2⟩ := hA3 y0 hyA hwA
      set y1 := w y0 with hy1
      let f' := Function.update (Function.update f y0 s) y1 s'
      have e0 : f' y0 = s := by
        simp only [f']
        rw [Function.update_of_ne hwy.symm, Function.update_self]
      have e1 : f' y1 = s' := by simp [f']
      have eo : ∀ z, z ∈ S → f' z = f z := fun z hz => by
        have h0 : z ≠ y0 := fun h => hy0 (h ▸ hz)
        have h1 : z ≠ y1 := fun h => hwS (h ▸ hz)
        simp only [f']
        rw [Function.update_of_ne h1, Function.update_of_ne h0]
      have hsub : S ⊂ insert y1 (insert y0 S) :=
        (ssubset_insert hy0).trans_subset (subset_insert _ _)
      refine ih _ (hlt _ hsub) (insert y1 (insert y0 S)) rfl
        (fun z hz => mem_insert_of_mem (mem_insert_of_mem (hSA z hz))) ⟨f', ?_, ?_⟩
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · rw [e1]; exact hs'
        rcases mem_insert.1 hz with rfl | hz
        · rw [e0]; exact hs
        · rw [eo z hz]; exact hf z hz
      · intro z hz hzA
        rcases mem_insert.1 hz with rfl | hz
        · refine ⟨y0, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
          rw [e0, e1]; exact hR2
        rcases mem_insert.1 hz with rfl | hz
        · refine ⟨y1, mem_insert_self _ _, ?_⟩
          rw [e0, e1]; exact hR1
        · obtain ⟨z', hz', hRz⟩ := hcert z hz hzA
          refine ⟨z', mem_insert_of_mem (mem_insert_of_mem hz'), ?_⟩
          rw [eo z hz, eo z' hz']
          exact hRz
  have base : P (univ.filter fun y => y ∉ A) := by
    refine ⟨fun y => if h : y ∉ A then (hA1 y h).choose else default, ?_, ?_⟩
    · intro y hy
      have h := (mem_filter.1 hy).2
      simp only [dif_pos h]
      exact (hA1 y h).choose_spec
    · intro y hy hyA
      exact ((mem_filter.1 hy).2 hyA).elim
  obtain ⟨f, hf, hcert⟩ := step _ _ rfl (fun y hy => mem_filter.2 ⟨mem_univ _, hy⟩) base
  exact ⟨f, fun y => hf y (mem_univ _), fun y hy => (hcert y (mem_univ _) hy).imp
    fun y' h => h.2⟩


theorem vz3_lemB_aux : ∀ {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β) (m : β → ℕ)
    (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
    (∀ y, ∀ s ∈ L y, s.card ≤ m y) →
    (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) →
    (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) →
    (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
      (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) →
    (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
      ∃ s : Finset (Fin 3), s.card ≤ m y ∧
        (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
        (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
          i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) →
    ∃ C : β → Finset (Fin 3), (∀ y, (C y).card ≤ m y) ∧
      ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y' := by
  intro β _ _ H m L U k w hi hii hiii hiv hv
  have k3 : ∀ y, k y = 0 ∨ k y = 1 ∨ k y = 2 := fun y => by
    rcases k y with ⟨_ | _ | _ | n, hn⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · omega
  let St : β → Set (Finset (Fin 3)) := fun y =>
    if k y = 0 then {s | s ∈ L y ∧ U y ⊆ s} else if k y = 1 then {s | s ∈ L y} else {∅}
  let R : β → β → Finset (Fin 3) → Finset (Fin 3) → Prop := fun y y' s s' =>
    H.Adj y y' ∧ k y' ≠ 2 ∧ U y ⊆ s ∪ s'
  have hStL : ∀ y, k y ≠ 2 → ∀ s ∈ St y, s ∈ L y := by
    intro y hy s hs
    rcases k3 y with h | h | h
    · simp only [St, h, if_true, Set.mem_ofPred_eq] at hs
      exact hs.1
    · simp only [St, h, if_true] at hs
      simpa [St, h] using hs
    · exact (hy h).elim
  have hSt1 : ∀ y, k y = 1 → ∀ s ∈ L y, s ∈ St y := fun y hy s hs => by
    simp only [St, hy, if_true]
    simpa using hs
  obtain ⟨f, hf, hcert⟩ := vz3_schedule (univ.filter fun y => k y = 1) St w R
    (by
      intro y hy
      have hy : k y ≠ 1 := fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
      rcases k3 y with h | h | h
      · obtain ⟨s, hs, hU⟩ := hiii y h
        exact ⟨s, by simp only [St, h, if_true]; exact ⟨hs, hU⟩⟩
      · exact (hy h).elim
      · exact ⟨∅, by simp [St, h]⟩)
    (by
      intro y hy
      have hy := (mem_filter.1 hy).2
      obtain ⟨hadj, hk, had, -⟩ := hiv y hy
      refine ⟨fun h => hadj.ne h.symm, fun s' hs' => ?_⟩
      obtain ⟨s, hs, hU⟩ := had s' (hStL _ hk s' hs')
      exact ⟨s, hSt1 y hy s hs, hadj, hk, hU⟩)
    (by
      intro y hy hwy
      have hy := (mem_filter.1 hy).2
      have hwy := (mem_filter.1 hwy).2
      obtain ⟨hadj, hk, -, hpair⟩ := hiv y hy
      obtain ⟨s, hs, s', hs', hU⟩ := hpair hwy
      refine ⟨s, hSt1 y hy s hs, s', hSt1 _ hwy s' hs', ⟨hadj, hk, ?_⟩, ⟨hadj.symm, ?_, ?_⟩⟩
      · exact subset_union_left.trans hU
      · rw [hy]; decide
      · rw [union_comm]; exact subset_union_right.trans hU)
  have hfL : ∀ y, k y ≠ 2 → f y ∈ L y := fun y hy => hStL y hy _ (hf y)
  have hlate : ∀ y, k y = 2 → ∃ s : Finset (Fin 3), s.card ≤ m y ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ f y') ∧
      (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ f y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ f y'') :=
    fun y hy => hv y hy f hfL
  classical
  let C : β → Finset (Fin 3) := fun y => if h : k y = 2 then (hlate y h).choose else f y
  have hCl : ∀ y (h : k y = 2), C y = (hlate y h).choose := fun y h => by simp [C, h]
  have hCn : ∀ y, k y ≠ 2 → C y = f y := fun y h => by simp [C, h]
  refine ⟨C, fun y => ?_, fun y i => ?_⟩
  · by_cases h : k y = 2
    · rw [hCl y h]; exact (hlate y h).choose_spec.1
    · rw [hCn y h]; exact hi y _ (hfL y h)
  by_cases h : k y = 2
  · rcases (hlate y h).choose_spec.2.1 i with h1 | ⟨y', hy', hk', hi'⟩
    · exact .inl (by rw [hCl y h]; exact h1)
    · exact .inr ⟨y', hy', by rw [hCn y' hk']; exact hi'⟩
  by_cases hU : i ∈ U y
  · rcases k3 y with h0 | h1 | h2
    · have : f y ∈ St y := hf y
      simp only [St, h0, if_true, Set.mem_ofPred_eq] at this
      exact .inl (by rw [hCn y h]; exact this.2 hU)
    · obtain ⟨y', hadj, hk', hU'⟩ := hcert y (mem_filter.2 ⟨mem_univ _, h1⟩)
      rcases mem_union.1 (hU' hU) with h3 | h3
      · exact .inl (by rw [hCn y h]; exact h3)
      · exact .inr ⟨y', hadj, by rw [hCn y' hk']; exact h3⟩
    · exact (h h2).elim
  obtain ⟨y', hy', hall⟩ := hii y i hU
  by_cases hk' : k y' = 2
  · have hyy : y' ≠ y := fun e => h (e ▸ hk')
    have hadj : H.Adj y y' := hy'.resolve_left hyy
    rcases (hlate y' hk').choose_spec.2.2 with hL | hsec
    · exact .inr ⟨y', hadj, by rw [hCl y' hk']; exact hall _ hL⟩
    · rcases hsec y hadj.symm i with h1 | h1 | ⟨y'', hy'', hk'', h1⟩
      · exact .inr ⟨y', hadj, by rw [hCl y' hk']; exact h1⟩
      · exact .inl (by rw [hCn y h]; exact h1)
      · exact .inr ⟨y'', hy'', by rw [hCn y'' hk'']; exact h1⟩
  · have hi' : i ∈ C y' := by rw [hCn y' hk']; exact hall _ (hfL y' hk')
    rcases hy' with rfl | hadj
    · exact .inl hi'
    · exact .inr ⟨y', hadj, hi'⟩

end VzInner

theorem solution : Vz3Red.H1 :=
  VzInner.vz3_lemB_aux
end ChildH1

namespace ChildH2
/-
# The local lemma: Brešar's case analysis in fibre form

Credit: @mht77

Step H2 of the reduction for Vizing's inequality when `γ(G) = 3` (Sun 2004; shorter proof by
Brešar 2015). The ordering argument (witness scheduling, step H1) is our repair of a step the
published proof leaves unjustified; this file supplies the local data it needs.

Write `v = (a, b, c)`. Each vertex `x` gets a colour set `τ x`: `{i}` for `x = v i`, otherwise
the indices of the `v i` adjacent to `x`. `U y` is the set of colours `i` such that no point of
`W` over the closed neighbourhood of `y` has `τ = {i}`. A colour set is admissible for `y` if it
has `min(|W y|, 3)` elements and meets `τ x` for every `x ∈ W y`; `L y` keeps the admissible
sets meeting `U y` (all of them if `U y` is empty). A fibre is static if some set of `L y`
contains `U y`. A non-static fibre has one or two points, `|U y| ≥ 2`, and `L y` is the set of
singletons `{e}` (one point) or complements of points `e` (two points) with `e ∈ U y`. It is
late if it has one point, `U y` is everything and all neighbours have at most one point, or it
has two points outside `{a, b, c}`, `|U y| = 2` and only static neighbours. Every other
non-static fibre gets a witness: a neighbour containing a point with `τ` equal to `U y`, a
neighbour with two points, a neighbour with a point, or a non-static neighbour, according to
the case. Late fibres are finished as in Brešar's third step.
-/

open Finset SimpleGraph

namespace VzInner

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α) (a b c : α)

def vzv : Fin 3 → α := ![a, b, c]

open Classical in
noncomputable def vzτ (x : α) : Finset (Fin 3) :=
  if x = a then {0} else if x = b then {1} else if x = c then {2} else
    univ.filter fun i => G.Adj x (vzv a b c i)

open Classical in
noncomputable def vzU (y : β) : Finset (Fin 3) :=
  univ.filter fun i => ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i}

open Classical in
noncomputable def vzA (y : β) : Finset (Finset (Fin 3)) :=
  univ.filter fun S => S.card = min (W y).card 3 ∧ ∀ x ∈ W y, (S ∩ vzτ G a b c x).Nonempty

open Classical in
noncomputable def vzL (y : β) : Finset (Finset (Fin 3)) :=
  (vzA G W a b c y).filter fun S => vzU G H W a b c y = ∅ ∨ (S ∩ vzU G H W a b c y).Nonempty

def vzStatic (y : β) : Prop := ∃ S ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ S

def vzLate (y : β) : Prop := ¬ vzStatic G H W a b c y ∧
  (((W y).card = 1 ∧ vzU G H W a b c y = univ ∧ ∀ y', H.Adj y y' → (W y').card ≤ 1) ∨
   ((W y).card = 2 ∧ (∀ x ∈ W y, x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (vzU G H W a b c y).card = 2 ∧
     ∀ y', H.Adj y y' → vzStatic G H W a b c y'))

open Classical in
noncomputable def vzk (y : β) : Fin 3 :=
  if vzStatic G H W a b c y then 0 else if vzLate G H W a b c y then 2 else 1

def vzGood (y y' : β) : Prop :=
  H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
    (∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s') ∧
    (vzk G H W a b c y' = 1 → ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s')

open Classical in
noncomputable def vzw (y : β) : β :=
  if h : ∃ y', vzGood G H W a b c y y' then h.choose else y

lemma f3_two (T : Finset (Fin 3)) (k : Fin 3) (h0 : T ≠ ∅) (hk : k ∉ T)
    (h : ∀ i, i ≠ k → T ≠ {i}) : T = univ.erase k := by
  revert T k; decide

lemma f3_card2 (s : Finset (Fin 3)) (h : s.card = 2) : ∃ d, s = univ.erase d := by
  revert s; decide

lemma f3_erase_card (d : Fin 3) : (univ.erase d).card = 2 := by
  revert d; decide

lemma f3_meet (T : Finset (Fin 3)) (d : Fin 3) (h0 : T ≠ ∅) (h1 : T ≠ {d}) :
    (univ.erase d ∩ T).Nonempty := by
  revert T d; decide

lemma f3_meet2 (U : Finset (Fin 3)) (d : Fin 3) (h : 2 ≤ U.card) :
    (univ.erase d ∩ U).Nonempty := by
  revert U d; decide

lemma f3_le1 (U : Finset (Fin 3)) (h : U.card ≤ 1) :
    ∃ d1 d2, d1 ≠ d2 ∧ d1 ∉ U ∧ d2 ∉ U := by
  revert U; decide

lemma f3_third (e f g : Fin 3) (h1 : e ≠ f) (h2 : g ≠ e) (h3 : g ≠ f) (h4 : e ≠ 2)
    (h5 : g ≠ 2) : f = 2 := by
  revert e f g; decide

lemma f3_exists_third (e f : Fin 3) : ∃ g, g ≠ e ∧ g ≠ f := by
  revert e f; decide

lemma f3_cup1 (e : Fin 3) : ({e} ∪ univ.erase e : Finset (Fin 3)) = univ := by
  revert e; decide

lemma f3_inter (U U' : Finset (Fin 3)) (h : 2 ≤ U.card) (h' : 2 ≤ U'.card) :
    (U ∩ U').Nonempty := by
  revert U U'; decide

lemma f3_cup2 (d d' : Fin 3) (h : d ≠ d') : (univ.erase d ∪ univ.erase d' : Finset (Fin 3)) = univ := by
  revert d d'; decide

lemma f3_diff (U s : Finset (Fin 3)) (hU : U.card = 2) (h : (s ∩ U).Nonempty) :
    (U \ s).card ≤ 1 := by
  revert U s; decide

lemma f3_diff_univ (s : Finset (Fin 3)) (h : 2 ≤ s.card) : (univ \ s).card ≤ 1 := by
  revert s; decide

lemma f3_pick (c0 c1 c2 : Fin 3) (h0 : c0 ≠ 0) (h1 : c1 ≠ 1) (h2 : c2 ≠ 2) :
    ∃ d, ∀ i, i = d ∨ c0 = i ∨ c1 = i ∨ c2 = i := by
  revert c0 c1 c2; decide

variable {G a b c}

lemma vz_no_pair (hG : dominationNumber G = 3) (u u' : α) :
    ∃ z, z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ u' ∧ ¬ G.Adj z u' := by
  by_contra hcon
  push Not at hcon
  have hdom : IsDominatingSet G (({u, u'} : Finset α) : Set α) := by
    intro z
    by_cases h1 : z = u
    · exact .inl (by simp [h1])
    by_cases h2 : G.Adj z u
    · exact .inr ⟨u, by simp, h2⟩
    by_cases h3 : z = u'
    · exact .inl (by simp [h3])
    exact .inr ⟨u', by simp, hcon z h1 h2 h3⟩
  have h := wp_le_card G _ hdom
  have := card_le_two (a := u) (b := u')
  omega

variable (hG : dominationNumber G = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
include hG hN

lemma vz_ca : c ≠ a ∧ c ≠ b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b := by
  have h := (hN c).not.2 (by simp)
  push Not at h
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

lemma vz_ab : a ≠ b := by
  intro hab
  subst hab
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG a c
  have := (hN z).2 h3
  tauto

lemma vz_cover (x : α) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : G.Adj x a ∨ G.Adj x b := by
  have := (hN x).2 hc
  tauto


lemma vz_tau_a : vzτ G a b c a = {0} := by simp [vzτ]

lemma vz_tau_b : vzτ G a b c b = {1} := by simp [vzτ, (vz_ab hG hN).symm]

lemma vz_tau_c : vzτ G a b c c = {2} := by
  have h := vz_ca hG hN
  simp [vzτ, h.1, h.2.1]

lemma vz_tau_v (i : Fin 3) : vzτ G a b c (vzv a b c i) = {i} := by
  fin_cases i
  · exact vz_tau_a hG hN
  · exact vz_tau_b hG hN
  · exact vz_tau_c hG hN

omit hG hN in
lemma vz_tau_out {x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i : Fin 3) :
    i ∈ vzτ G a b c x ↔ G.Adj x (vzv a b c i) := by
  simp [vzτ, ha, hb, hc]

omit [Fintype α] [DecidableEq α] hG hN in
lemma vz_I_or (x : α) : (∃ i, x = vzv a b c i) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  by_cases ha : x = a
  · exact .inl ⟨0, ha⟩
  by_cases hb : x = b
  · exact .inl ⟨1, hb⟩
  by_cases hc : x = c
  · exact .inl ⟨2, hc⟩
  exact .inr ⟨ha, hb, hc⟩

lemma vz_tau_ne (x : α) : vzτ G a b c x ≠ ∅ := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN]; simp
  · intro h
    rcases vz_cover hG hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T2 {x : α} (h : vzτ G a b c x = {2}) : x = c := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    rw [singleton_inj.1 h]; rfl
  · exfalso
    rcases vz_cover hG hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T3 {x : α} {i j : Fin 3} (h : vzτ G a b c x = {i}) (hji : j ≠ i)
    (hadj : G.Adj x (vzv a b c j)) : x = vzv a b c i ∧ i ≠ 2 ∧ j ≠ 2 := by
  have hca := vz_ca hG hN
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    obtain rfl := singleton_inj.1 h
    refine ⟨rfl, ?_, ?_⟩
    · rintro rfl
      fin_cases j <;> simp_all [vzv, G.adj_comm]
    · rintro rfl
      fin_cases l <;> simp_all [vzv, G.adj_comm]
  · have := (vz_tau_out ha hb hc j).2 hadj
    rw [h, mem_singleton] at this
    exact (hji this).elim

lemma vz_T4 {i j : Fin 3} (hij : i ≠ j) (hadj : G.Adj (vzv a b c i) (vzv a b c j)) :
    ∃ u, u ≠ vzv a b c i ∧ vzτ G a b c u = {i} := by
  obtain ⟨-, hi2, hj2⟩ := vz_T3 hG hN (vz_tau_v hG hN i) hij.symm hadj
  have hca := vz_ca hG hN
  have hab := vz_ab hG hN
  have key : ∀ p q k : Fin 3, p ≠ q → p ≠ 2 → q ≠ 2 → G.Adj (vzv a b c p) (vzv a b c q) →
      k = 2 → ∃ u, u ≠ vzv a b c p ∧ vzτ G a b c u = {p} := by
    intro p q k hpq hp hq hadj' hk
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := vz_no_pair hG (vzv a b c q) (vzv a b c 2)
    have hzp : z ≠ vzv a b c p := by
      rintro rfl
      exact hz2 hadj'
    have hzI : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
      fin_cases p <;> fin_cases q <;> simp_all [vzv]
    refine ⟨z, hzp, ?_⟩
    ext l
    rw [vz_tau_out hzI.1 hzI.2.1 hzI.2.2, mem_singleton]
    have hcov := vz_cover hG hN z hzI.1 hzI.2.1 hzI.2.2
    fin_cases p <;> fin_cases q <;> fin_cases l <;> simp_all [vzv]
  exact key i j 2 hij hi2 hj2 hadj rfl

end

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {G : SimpleGraph α} {H : SimpleGraph β} {W : β → Finset α} {a b c : α}
  (hG : dominationNumber G = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
  (hdom : ∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y')

lemma vz_U_mem {i : Fin 3} {y : β} : i ∈ vzU G H W a b c y ↔
    ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i} := by
  simp [vzU]

lemma vz_U_W {i : Fin 3} {y : β} {x : α} (hi : i ∈ vzU G H W a b c y) (hx : x ∈ W y) :
    vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y (.inl rfl) x hx

lemma vz_U_nb {i : Fin 3} {y y' : β} {x : α} (hi : i ∈ vzU G H W a b c y) (h : H.Adj y y')
    (hx : x ∈ W y') : vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y' (.inr h) x hx

lemma vz_A_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzA G W a b c y ↔
    s.card = min (W y).card 3 ∧ ∀ x ∈ W y, (s ∩ vzτ G a b c x).Nonempty := by
  simp [vzA]

lemma vz_L_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzL G H W a b c y ↔
    s ∈ vzA G W a b c y ∧ (vzU G H W a b c y = ∅ ∨ (s ∩ vzU G H W a b c y).Nonempty) := by
  rw [vzL, mem_filter]

lemma vz_k0 {y : β} : vzk G H W a b c y = 0 ↔ vzStatic G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

lemma vz_k2 {y : β} : vzk G H W a b c y = 2 ↔ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all [vzLate]

lemma vz_k1 {y : β} : vzk G H W a b c y = 1 ↔
    ¬ vzStatic G H W a b c y ∧ ¬ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

include hdom in
lemma vz_D3a {i : Fin 3} {y : β} {u : α} (hi : i ∈ vzU G H W a b c y)
    (hu : vzτ G a b c u = {i}) : ∃ x ∈ W y, G.Adj u x := by
  rcases hdom y u with h | h | ⟨y', hy', h⟩
  · exact (vz_U_W hi h hu).elim
  · exact h
  · exact (vz_U_nb hi hy' h hu).elim

include hdom in
lemma vz_D3b {y : β} {z : α} (hz : ∀ x ∈ W y, z ≠ x ∧ ¬ G.Adj z x) :
    ∃ y', H.Adj y y' ∧ z ∈ W y' := by
  rcases hdom y z with h | ⟨x, hx, h⟩ | h
  · exact ((hz z h).1 rfl).elim
  · exact ((hz x hx).2 h).elim
  · exact h

omit [Fintype α] [DecidableEq α] in
lemma vz_two_cover (s : Finset α) (u0 : α) (h : s.card ≤ 2) :
    ∃ u u', ∀ x ∈ s, x = u ∨ x = u' := by
  classical
  rcases Nat.lt_or_ge s.card 2 with h1 | h1
  · rcases Nat.lt_or_ge s.card 1 with h0 | h0
    · refine ⟨u0, u0, fun x hx => ?_⟩
      have h0' : s.card = 0 := by omega
      rw [card_eq_zero.1 h0'] at hx
      simp at hx
    · obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : s.card = 1)
      exact ⟨u, u, fun x hx => by rw [hu] at hx; exact .inl (mem_singleton.1 hx)⟩
  · obtain ⟨u, u', -, hu⟩ := card_eq_two.1 (by omega : s.card = 2)
    refine ⟨u, u', fun x hx => ?_⟩
    rw [hu] at hx
    simpa using hx

include hG hN hdom in
lemma vz_D3c {y : β} (h : (W y).card ≤ 2) : ∃ y', H.Adj y y' ∧ (W y').Nonempty := by
  obtain ⟨u, u', hu⟩ := vz_two_cover (W y) a h
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG u u'
  obtain ⟨y', hy', hz⟩ := vz_D3b hdom (y := y) (z := z) fun x hx => by
    rcases hu x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  exact ⟨y', hy', z, hz⟩

include hG hN hdom in
lemma vz_zlem {y : β} (k : Fin 3) (u : α) (hU : ∀ i, i ≠ k → i ∈ vzU G H W a b c y)
    (hW : ∀ x ∈ W y, x = u ∨ x = vzv a b c k) :
    ∃ y', H.Adj y y' ∧ ∃ z ∈ W y', vzτ G a b c z = univ.erase k := by
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG u (vzv a b c k)
  obtain ⟨y', hy', hz⟩ := vz_D3b hdom (y := y) (z := z) fun x hx => by
    rcases hW x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  refine ⟨y', hy', z, hz, ?_⟩
  have hne : ∀ i, i ≠ k → vzτ G a b c z ≠ {i} := fun i hi => vz_U_nb (hU i hi) hy' hz
  rcases vz_I_or (a := a) (b := b) (c := c) z with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · have hlk : l ≠ k := fun e => h3 (e ▸ rfl)
    exact (hne l hlk (vz_tau_v hG hN l)).elim
  · refine f3_two _ k (vz_tau_ne hG hN z) ?_ hne
    rw [vz_tau_out ha hb hc]
    exact h4


include hG hN hdom in
lemma vz_ns_size {y : β} (hns : ¬ vzStatic G H W a b c y) :
    1 ≤ (W y).card ∧ (W y).card ≤ 2 := by
  by_contra hcon
  apply hns
  rcases Nat.lt_or_ge (W y).card 1 with h0 | h3
  · have hW : W y = ∅ := card_eq_zero.1 (by omega)
    have hU : vzU G H W a b c y = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨x, hx, -⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
      simp [hW] at hx
    refine ⟨∅, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hW], by simp [hW]⟩, .inl hU⟩, by simp [hU]⟩
  · have h3 : 3 ≤ (W y).card := by omega
    refine ⟨univ, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp; omega, fun x _ => ?_⟩, ?_⟩, subset_univ _⟩
    · rw [univ_inter]
      exact nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · exact .inr (by rw [univ_inter]; exact nonempty_iff_ne_empty.2 hU)

include hG hN hdom in
lemma vz_ns1 {y : β} {x : α} (hns : ¬ vzStatic G H W a b c y) (hW : W y = {x}) :
    vzU G H W a b c y ⊆ vzτ G a b c x ∧ 2 ≤ (vzU G H W a b c y).card ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e} := by
  have hxW : x ∈ W y := by rw [hW]; exact mem_singleton_self x
  have hsub : vzU G H W a b c y ⊆ vzτ G a b c x := by
    intro i hi
    obtain ⟨x', hx', hadj⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
    rw [hW, mem_singleton] at hx'
    subst hx'
    have hne := vz_U_W hi hxW
    rcases vz_I_or (a := a) (b := b) (c := c) x' with ⟨j, rfl⟩ | ⟨ha, hb, hc⟩
    · have hji : j ≠ i := fun e => hne (e ▸ vz_tau_v hG hN j)
      obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hji.symm hadj
      obtain ⟨x'', hx'', hadj2⟩ := vz_D3a hdom hi hτu
      rw [hW, mem_singleton] at hx''
      subst hx''
      exact (hu (vz_T3 hG hN hτu hji hadj2).1).elim
    · exact (vz_tau_out ha hb hc i).2 hadj.symm
  have hm : (W y).card = 1 := by rw [hW]; rfl
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    apply hns
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 1 with h0 | h1
    · have hU : vzU G H W a b c y = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
      refine ⟨{e}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inl hU⟩,
        by simp [hU]⟩
      rw [hW, mem_singleton] at hx'
      subst hx'
      exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, he⟩⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 (by omega : (vzU G H W a b c y).card = 1)
      have hix : i ∈ vzτ G a b c x := hsub (by rw [hi]; exact mem_singleton_self i)
      refine ⟨{i}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ?_⟩,
        by rw [hi]⟩
      · rw [hW, mem_singleton] at hx'
        subst hx'
        exact ⟨i, mem_inter.2 ⟨mem_singleton_self i, hix⟩⟩
      · rw [hi]; simp
  refine ⟨hsub, h2, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨hA, hL⟩ := vz_L_mem.1 hs
    obtain ⟨hc, -⟩ := vz_A_mem.1 hA
    rw [hm] at hc
    obtain ⟨e, rfl⟩ := card_eq_one.1 hc
    rcases hL with hU | ⟨i, hi⟩
    · rw [hU] at h2; simp at h2
    · rw [mem_inter, mem_singleton] at hi
      obtain ⟨rfl, hi⟩ := hi
      exact ⟨i, hi, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ⟨e, by simp [he]⟩⟩
    rw [hW, mem_singleton] at hx'
    subst hx'
    exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hsub he⟩⟩

include hG hN hdom in
lemma vz_bad2 {y : β} {p q : α} {e f g : Fin 3} (hW : W y = {p, q})
    (hp : vzτ G a b c p = {e}) (hq : vzτ G a b c q = {f}) (hef : e ≠ f) (hge : g ≠ e)
    (hgf : g ≠ f) (hg : g ∈ vzU G H W a b c y) (hadj : G.Adj (vzv a b c g) p) : False := by
  obtain ⟨rfl, he2, hg2⟩ := vz_T3 hG hN hp hge hadj.symm
  have hf2 : f = 2 := f3_third e f g hef hge hgf he2 hg2
  subst hf2
  have hqc : q = vzv a b c 2 := vz_T2 hG hN hq
  obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hge hadj
  obtain ⟨x, hx, hux⟩ := vz_D3a hdom hg hτu
  rw [hW, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu (vz_T3 hG hN hτu hge.symm hux).1
  · rw [hqc] at hux
    exact hu (vz_T3 hG hN hτu hgf.symm hux).1

include hG hN hdom in
lemma vz_ns2 {y : β} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2) :
    2 ≤ (vzU G H W a b c y).card ∧
      (∀ i, i ∉ vzU G H W a b c y → ∃ p ∈ W y, vzτ G a b c p = {i}) ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ d ∈ vzU G H W a b c y, s = univ.erase d := by
  obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
  have hpW : p ∈ W y := by rw [hW]; simp
  have hqW : q ∈ W y := by rw [hW]; simp
  have hA : ∀ d, d ∈ vzU G H W a b c y → univ.erase d ∈ vzA G W a b c y := by
    intro d hd
    refine vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl, fun x hx => ?_⟩
    exact f3_meet _ d (vz_tau_ne hG hN x) (vz_U_W hd hx)
  have hP : ∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨ vzτ G a b c q = {d} := by
    intro d
    by_contra hcon
    push Not at hcon
    obtain ⟨hdU, hdp, hdq⟩ := hcon
    apply hns
    have hsub : vzU G H W a b c y ⊆ univ.erase d := fun i hi =>
      mem_erase.2 ⟨fun e => hdU (e ▸ hi), mem_univ i⟩
    refine ⟨univ.erase d, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl,
      fun x hx => ?_⟩, ?_⟩, hsub⟩
    · rw [hW, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdp
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdq
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hU
        exact .inr ⟨i, mem_inter.2 ⟨hsub hi, hi⟩⟩
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    obtain ⟨d1, d2, h12, h1, h2⟩ := f3_le1 (vzU G H W a b c y) (by omega)
    have key : ∀ (p q : α) (e f : Fin 3), W y = {p, q} → vzτ G a b c p = {e} →
        vzτ G a b c q = {f} → e ≠ f → (∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨
          vzτ G a b c q = {d}) → False := by
      intro p q e f hW' hp hq hef hP'
      obtain ⟨g, hge, hgf⟩ := f3_exists_third e f
      have hg : g ∈ vzU G H W a b c y := by
        rcases hP' g with h | h | h
        · exact h
        · exact (hge (singleton_inj.1 (h.symm.trans hp))).elim
        · exact (hgf (singleton_inj.1 (h.symm.trans hq))).elim
      obtain ⟨x, hx, hadj⟩ := vz_D3a hdom hg (vz_tau_v hG hN g)
      rw [hW', mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact vz_bad2 hG hN hdom hW' hp hq hef hge hgf hg hadj
      · rw [pair_comm] at hW'
        exact vz_bad2 hG hN hdom hW' hq hp hef.symm hgf hge hg hadj
    rcases hP d1 with h | hp1 | hq1
    · exact h1 h
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact h12 (singleton_inj.1 (hp1.symm.trans hp2))
      · exact key p q d1 d2 hW hp1 hq2 h12 hP
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact key p q d2 d1 hW hp2 hq1 h12.symm hP
      · exact h12 (singleton_inj.1 (hq1.symm.trans hq2))
  refine ⟨h2, fun i hi => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rcases hP i with h | h | h
    · exact (hi h).elim
    · exact ⟨p, hpW, h⟩
    · exact ⟨q, hqW, h⟩
  · obtain ⟨hAs, -⟩ := vz_L_mem.1 hs
    obtain ⟨hc, hmeet⟩ := vz_A_mem.1 hAs
    rw [hm] at hc
    obtain ⟨d, rfl⟩ := f3_card2 s hc
    refine ⟨d, ?_, rfl⟩
    rcases hP d with h | h | h
    · exact h
    · have := hmeet p hpW
      rw [h] at this
      simp at this
    · have := hmeet q hqW
      rw [h] at this
      simp at this
  · rintro ⟨d, hd, rfl⟩
    exact vz_L_mem.2 ⟨hA d hd, .inr (f3_meet2 _ d h2)⟩


include hG hN hdom in
lemma vz_ns {y : β} (hns : ¬ vzStatic G H W a b c y) :
    2 ≤ (vzU G H W a b c y).card ∧
      (((W y).card = 1 ∧ ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e}) ∨
       ((W y).card = 2 ∧ ∀ s, s ∈ vzL G H W a b c y ↔
          ∃ d ∈ vzU G H W a b c y, s = univ.erase d)) := by
  obtain ⟨h1, h2⟩ := vz_ns_size hG hN hdom hns
  rcases Nat.lt_or_ge (W y).card 2 with hm | hm
  · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : (W y).card = 1)
    obtain ⟨-, hU, hL⟩ := vz_ns1 hG hN hdom hns hx
    exact ⟨hU, .inl ⟨by omega, hL⟩⟩
  · obtain ⟨hU, -, hL⟩ := vz_ns2 hG hN hdom hns (by omega)
    exact ⟨hU, .inr ⟨by omega, hL⟩⟩

include hG hN hdom in
lemma vz_pair {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (h : ¬ ((W y).card = 1 ∧ (W y').card = 1)) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨hU', hc'⟩ := vz_ns hG hN hdom hy'
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩ <;> rcases hc' with ⟨hm', hL'⟩ | ⟨hm', hL'⟩
  · exact (h ⟨hm, hm'⟩).elim
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨{e}, (hL _).2 ⟨e, he.1, rfl⟩, univ.erase e, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [f3_cup1 e]; exact subset_univ _
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨univ.erase e, (hL _).2 ⟨e, he.1, rfl⟩, {e}, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [union_comm (univ.erase e), f3_cup1 e]; exact subset_univ _
  · obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
    obtain ⟨d', hd', hdd⟩ := exists_mem_ne (by omega : 1 < (vzU G H W a b c y').card) d
    refine ⟨univ.erase d, (hL _).2 ⟨d, hd, rfl⟩, univ.erase d', (hL' _).2 ⟨d', hd', rfl⟩, ?_⟩
    rw [f3_cup2 d d' hdd.symm]; exact subset_univ _

include hG hN hdom in
lemma vz_pair11 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (hm : (W y).card = 1) (hm' : (W y').card = 1)
    (hUU : vzU G H W a b c y' = vzU G H W a b c y) (h2 : (vzU G H W a b c y).card = 2) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨-, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hc'⟩ := vz_ns hG hN hdom hy'
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨-, hL'⟩ := hc'.resolve_right (fun h => by omega)
  obtain ⟨e, f, hef, hU⟩ := card_eq_two.1 h2
  refine ⟨{e}, (hL _).2 ⟨e, by simp [hU], rfl⟩, {f}, (hL' _).2 ⟨f, by simp [hUU, hU], rfl⟩, ?_⟩
  rw [hUU, union_self, hU]
  intro i hi
  simp at hi
  simp [hi]

include hG hN hdom in
lemma vz_adapt1 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (h : ∀ s' ∈ vzL G H W a b c y', (vzU G H W a b c y \ s').card ≤ 1) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨e, he, hall⟩ : ∃ e ∈ vzU G H W a b c y,
      ∀ i ∈ vzU G H W a b c y, i ∉ s' → i = e := by
    by_cases hne : (vzU G H W a b c y \ s').Nonempty
    · obtain ⟨e, he⟩ := hne
      refine ⟨e, (mem_sdiff.1 he).1, fun i hi his => ?_⟩
      exact card_le_one.1 (h s' hs') i (mem_sdiff.2 ⟨hi, his⟩) e he
    · obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
      refine ⟨e, he, fun i hi his => (hne ⟨i, mem_sdiff.2 ⟨hi, his⟩⟩).elim⟩
  refine ⟨{e}, (hL _).2 ⟨e, he, rfl⟩, fun i hi => ?_⟩
  by_cases his : i ∈ s'
  · exact mem_union_right _ his
  · rw [hall i hi his]; exact mem_union_left _ (mem_singleton_self e)

include hG hN hdom in
lemma vz_adapt2 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2)
    (h : ∀ s' ∈ vzL G H W a b c y', (s' ∩ vzU G H W a b c y).Nonempty) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_left (fun h => by omega)
  obtain ⟨d, hd⟩ := h s' hs'
  rw [mem_inter] at hd
  refine ⟨univ.erase d, (hL _).2 ⟨d, hd.2, rfl⟩, fun i hi => ?_⟩
  by_cases hid : i = d
  · rw [hid]; exact mem_union_right _ hd.1
  · exact mem_union_left _ (mem_erase.2 ⟨hid, mem_univ i⟩)

lemma vz_nlate {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hadj : H.Adj y y')
    (hl : vzLate G H W a b c y') :
    (W y').card = 1 ∧ vzU G H W a b c y' = univ ∧ (W y).card ≤ 1 := by
  rcases hl.2 with ⟨h1, h2, h3⟩ | ⟨-, -, -, h4⟩
  · exact ⟨h1, h2, h3 y hadj.symm⟩
  · exact (hy (h4 y hadj.symm)).elim

include hG hN hdom in
lemma vz_late_noI {y : β} (hl : vzLate G H W a b c y) (j : Fin 3) : vzv a b c j ∉ W y := by
  intro hj
  rcases hl.2 with ⟨h1, h2, -⟩ | ⟨-, h4, -, -⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨hsub, -, -⟩ := vz_ns1 hG hN hdom hl.1 hx
    rw [hx, mem_singleton] at hj
    rw [h2, ← hj, vz_tau_v hG hN] at hsub
    have := card_le_card hsub
    simp at this
  · have := h4 _ hj
    fin_cases j <;> simp_all [vzv]

include hG hN hdom in
lemma vz_m1_eq {y : β} {z : α} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (hz : z ∈ W y) : W y = {z} ∧ vzU G H W a b c y ⊆ vzτ G a b c z := by
  obtain ⟨x, hx⟩ := card_eq_one.1 hm
  have : z = x := by rw [hx] at hz; exact mem_singleton.1 hz
  subst this
  exact ⟨hx, (vz_ns1 hG hN hdom hns hx).1⟩

include hG hN hdom in
lemma vz_exists_good {y : β} (hns : ¬ vzStatic G H W a b c y) (hnl : ¬ vzLate G H W a b c y) :
    ∃ y', vzGood G H W a b c y y' := by
  obtain ⟨hU2, hc⟩ := vz_ns hG hN hdom hns
  have hU3 : (vzU G H W a b c y).card ≤ 3 := by
    simpa using card_le_univ (vzU G H W a b c y)
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  have hk1 : ∀ y', vzk G H W a b c y' = 1 → ¬ vzStatic G H W a b c y' :=
    fun y' h => (vz_k1.1 h).1
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨k, hk⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom k x
        (fun i hi => by rw [hk]; exact mem_erase.2 ⟨hi, mem_univ i⟩)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      rw [← hk] at hτz
      have hsame : ¬ vzStatic G H W a b c y' → (W y').card = 1 →
          vzU G H W a b c y' = vzU G H W a b c y := by
        intro hns' hm'
        have hsub := (vz_m1_eq hG hN hdom hns' hm' hz).2
        rw [hτz] at hsub
        have h5 := (vz_ns hG hN hdom hns').1
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        exact eq_of_subset_of_card_le hsub h6
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => ?_⟩
      · obtain ⟨h1, h2', -⟩ := vz_nlate hns hadj hl
        have := hsame hl.1 h1
        rw [h2'] at this
        rw [← this] at h2
        simp at h2
      · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have := hmeet z hz
        rw [hτz] at this
        exact f3_diff _ _ (by omega) this
      · by_cases hm' : (W y').card = 1
        · exact vz_pair11 hG hN hdom hns (hk1 y' h1) hm hm' (hsame (hk1 y' h1) hm') (by omega)
        · exact vz_pair hG hN hdom hns (hk1 y' h1) fun h => hm' h.2
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hbig⟩ : ∃ y', H.Adj y y' ∧ 1 < (W y').card := by
        by_contra hcon
        push Not at hcon
        exact hnl ⟨hns, .inl ⟨hm, hUu, hcon⟩⟩
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).1; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        rw [hUu]
        exact f3_diff_univ _ (by omega)
  · rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      have hiU : i ∉ vzU G H W a b c y := by rw [hi]; simp
      by_cases hI : ∃ j, vzv a b c j ∈ W y
      · obtain ⟨j, hj⟩ := hI
        have hji : j = i := by
          by_contra hne
          have hjU : j ∈ vzU G H W a b c y := by rw [hi]; exact mem_erase.2 ⟨hne, mem_univ j⟩
          exact vz_U_W hjU hj (vz_tau_v hG hN j)
        subst hji
        obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
        obtain ⟨u, hu⟩ : ∃ u, ∀ x ∈ W y, x = u ∨ x = vzv a b c j := by
          rw [hW, mem_insert, mem_singleton] at hj
          rcases hj with hj | hj
          · exact ⟨q, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inr hj.symm
              · exact .inl rfl⟩
          · exact ⟨p, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inl rfl
              · exact .inr hj.symm⟩
        obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom j u
          (fun l hl => by rw [hi]; exact mem_erase.2 ⟨hl, mem_univ l⟩) hu
        rw [← hi] at hτz
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
          have := hmeet z hz
          rwa [hτz] at this
      · push Not at hI
        obtain ⟨y', hadj, hns'⟩ : ∃ y', H.Adj y y' ∧ ¬ vzStatic G H W a b c y' := by
          by_contra hcon
          push Not at hcon
          refine hnl ⟨hns, .inr ⟨hm, fun x hx => ⟨?_, ?_, ?_⟩, by omega, hcon⟩⟩
          · rintro rfl; exact hI 0 hx
          · rintro rfl; exact hI 1 hx
          · rintro rfl; exact hI 2 hx
        obtain ⟨p, hp, hτp⟩ := (vz_ns2 hG hN hdom hns hm).2.1 i hiU
        have hiU' : i ∉ vzU G H W a b c y' := fun h =>
          vz_U_mem.1 h y (.inr hadj.symm) p hp hτp
        have hsub : vzU G H W a b c y' ⊆ vzU G H W a b c y := fun e he => by
          rw [hi]
          exact mem_erase.2 ⟨fun h => hiU' (h ▸ he), mem_univ e⟩
        obtain ⟨hU2', hc'⟩ := vz_ns hG hN hdom hns'
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        have hUU : vzU G H W a b c y' = vzU G H W a b c y := eq_of_subset_of_card_le hsub h6
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · rcases hc' with ⟨-, hL'⟩ | ⟨-, hL'⟩
          · obtain ⟨e, he, rfl⟩ := (hL' s').1 hs'
            exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hUU ▸ he⟩⟩
          · obtain ⟨d, -, rfl⟩ := (hL' s').1 hs'
            exact f3_meet2 _ d (by omega)
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hne⟩ := vz_D3c hG hN hdom (y := y) (by omega)
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).2.2; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have : 0 < s'.card := by
          rw [hcard]
          have := card_pos.2 hne
          omega
        rw [hUu, inter_univ]
        exact card_pos.1 this


include hG hN hdom in
lemma vz_late_ok {y : β} (hl : vzLate G H W a b c y) (C : β → Finset (Fin 3))
    (hC : ∀ y', vzk G H W a b c y' ≠ 2 → C y' ∈ vzL G H W a b c y') :
    ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y') ∧
      (s ∈ vzL G H W a b c y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ vzk G H W a b c y'' ≠ 2 ∧ i ∈ C y'') := by
  have hns := hl.1
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  rcases hl.2 with ⟨hm, hUu, hnb⟩ | ⟨hm, -, hU2, hall⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    have hxW : x ∈ W y := by rw [hx]; exact mem_singleton_self x
    have hye : ∀ e : Fin 3, ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
        ∃ c', C y' = {c'} ∧ c' ≠ e := by
      intro e
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom e x
        (fun i _ => by rw [hUu]; exact mem_univ i)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      have hm' : (W y').card = 1 := le_antisymm (hnb y' hadj) (card_pos.2 ⟨z, hz⟩)
      have hk : vzk G H W a b c y' ≠ 2 := hk2 y' fun hl' => by
        have h1 := (vz_nlate hns hadj hl').2.1
        have h2 := (vz_m1_eq hG hN hdom hl'.1 hm' hz).2
        rw [h1, hτz] at h2
        have := card_le_card h2
        rw [f3_erase_card] at this
        simp at this
      obtain ⟨hcard, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' hk)).1
      rw [hm'] at hcard
      obtain ⟨c', hc'⟩ := card_eq_one.1 hcard
      refine ⟨y', hadj, hk, c', hc', fun hce => ?_⟩
      have := hmeet z hz
      rw [hc', hτz, hce] at this
      simp at this
    choose yy hadj hk cc hcc hne using hye
    obtain ⟨d, hd⟩ := f3_pick (cc 0) (cc 1) (cc 2) (hne 0) (hne 1) (hne 2)
    refine ⟨{d}, by rw [hm]; simp, fun i => ?_, .inl ?_⟩
    · have hcov : ∀ e, cc e = i → ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y' :=
        fun e he => ⟨yy e, hadj e, hk e, by rw [hcc e, he]; exact mem_singleton_self i⟩
      rcases hd i with h | h | h | h
      · exact .inl (by rw [h]; exact mem_singleton_self d)
      · exact .inr (hcov 0 h)
      · exact .inr (hcov 1 h)
      · exact .inr (hcov 2 h)
    · obtain ⟨-, -, hL⟩ := vz_ns1 hG hN hdom hns hx
      exact (hL _).2 ⟨d, by rw [hUu]; exact mem_univ d, rfl⟩
  · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) hU2
    have hL := ((vz_ns2 hG hN hdom hns hm).2.2)
    have hstat : ∀ y', H.Adj y y' → vzk G H W a b c y' ≠ 2 := fun y' hadj e => by
      have := vz_k0.2 (hall y' hadj)
      rw [this] at e
      exact absurd e (by decide)
    by_cases hα : ∃ y', H.Adj y y' ∧ ∃ d ∈ C y', d ≠ i
    · obtain ⟨y', hadj, d, hd, hdi⟩ := hα
      refine ⟨univ.erase d, by rw [hm, f3_erase_card], fun j => ?_, .inl ?_⟩
      · by_cases hjd : j = d
        · exact .inr ⟨y', hadj, hstat y' hadj, hjd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hjd, mem_univ j⟩)
      · exact (hL _).2 ⟨d, by rw [hi]; exact mem_erase.2 ⟨hdi, mem_univ d⟩, rfl⟩
    · push Not at hα
      refine ⟨univ.erase i, by rw [hm, f3_erase_card], fun j => ?_, .inr fun y' hadj j => ?_⟩
      · by_cases hji : j = i
        · subst hji
          obtain ⟨y', hadj, hne⟩ := vz_D3c hG hN hdom (y := y) (by omega)
          obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
          have : 0 < (C y').card := by
            rw [hcard]
            have := card_pos.2 hne
            omega
          obtain ⟨d, hd⟩ := card_pos.1 this
          exact .inr ⟨y', hadj, hstat y' hadj, hα y' hadj d hd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)
      · by_cases hji : j = i
        · subst hji
          by_cases hne : (C y').Nonempty
          · obtain ⟨d, hd⟩ := hne
            exact .inr (.inl (hα y' hadj d hd ▸ hd))
          · rw [not_nonempty_iff_eq_empty] at hne
            obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
            rw [hne, card_empty] at hcard
            have hW0 : W y' = ∅ := card_eq_zero.1 (by omega)
            rcases hdom y' (vzv a b c j) with h | ⟨x', hx', -⟩ | ⟨y'', hadj'', h⟩
            · rw [hW0] at h; simp at h
            · rw [hW0] at hx'; simp at hx'
            · have hk'' : vzk G H W a b c y'' ≠ 2 := hk2 y'' fun hl'' =>
                vz_late_noI hG hN hdom hl'' j h
              obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y'' hk'')).1
              have := hmeet _ h
              rw [vz_tau_v hG hN] at this
              obtain ⟨d, hd⟩ := this
              rw [mem_inter, mem_singleton] at hd
              exact .inr (.inr ⟨y'', hadj'', hk'', hd.2 ▸ hd.1⟩)
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)

end

theorem vz_lemC : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α),
    dominationNumber G = 3 →
    (∃ a b c : α, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c) →
    (∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y') →
    ∃ (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
      (∀ y, ∀ s ∈ L y, s.card ≤ (W y).card) ∧
      (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) ∧
      (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) ∧
      (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
        (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) ∧
      (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
        ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
          (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
          (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
            i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) := by
  intro α β _ _ _ _ G H W hG ⟨a, b, c, hN⟩ hdom
  refine ⟨vzL G H W a b c, vzU G H W a b c, vzk G H W a b c, vzw G H W a b c,
    fun y s hs => ?_, fun y i hi => ?_, fun y hy => vz_k0.1 hy, fun y hy => ?_,
    fun y hy C hC => vz_late_ok hG hN hdom (vz_k2.1 hy) C hC⟩
  · obtain ⟨hc, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    rw [hc]
    exact min_le_left _ _
  · rw [vz_U_mem] at hi
    push Not at hi
    obtain ⟨y', hy', x, hx, hτ⟩ := hi
    refine ⟨y', hy', fun s hs => ?_⟩
    obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    obtain ⟨d, hd⟩ := hmeet x hx
    rw [hτ, mem_inter, mem_singleton] at hd
    exact hd.2 ▸ hd.1
  · obtain ⟨hns, hnl⟩ := vz_k1.1 hy
    have hex := vz_exists_good hG hN hdom hns hnl
    have hw : vzw G H W a b c y = hex.choose := by simp [vzw, hex]
    rw [hw]
    exact hex.choose_spec

end VzInner

theorem solution : Vz3Red.H2 :=
  VzInner.vz_lemC
end ChildH2

lemma bresar_normal_form_of_cert {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : dominationNumber G = 3)
    (hcert : ∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset V, D.card + 1 = dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : V, x ≠ v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : V, x ≠ w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) :
    ∃ a b c : V, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := wp_le_card G ∅ (fun v => (IsEmpty.false v).elim)
    simp at this
    omega
  obtain ⟨v₀⟩ := hne
  obtain ⟨w₀, hwv, hnadj⟩ : ∃ w₀, w₀ ≠ v₀ ∧ ¬ G.Adj w₀ v₀ := by
    by_contra hcon
    push Not at hcon
    have hdom : IsDominatingSet G (({v₀} : Finset V) : Set V) := fun y => by
      by_cases hy : y = v₀
      · exact Or.inl (by simp [hy])
      · exact Or.inr ⟨v₀, by simp, hcon y hy⟩
    have := wp_le_card G {v₀} hdom
    simp at this
    omega
  obtain ⟨D, hDcard, hcases⟩ := hcert v₀ w₀ hwv.symm (fun h => hnadj h.symm)
  have hD2 : D.card = 2 := by omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hD2
  have hfinish : ∀ c : V,
      (∀ x : V, x ≠ c → x ∈ ({a, b} : Finset V) ∨ ∃ d ∈ ({a, b} : Finset V), G.Adj x d) →
      ∃ a' b' c' : V, ∀ x, (x = a' ∨ G.Adj x a' ∨ x = b' ∨ G.Adj x b') ↔ x ≠ c' := by
    intro c hcov
    have hc_not_dom : ¬ (c ∈ ({a, b} : Finset V) ∨ ∃ d ∈ ({a, b} : Finset V), G.Adj c d) := by
      intro hc
      have hdom : IsDominatingSet G (({a, b} : Finset V) : Set V) := fun x => by
        by_cases hxc : x = c
        · subst hxc
          rcases hc with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr h)
          · exact Or.inr ⟨d, Finset.mem_coe.mpr hd, hadj⟩
        · rcases hcov x hxc with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr h)
          · exact Or.inr ⟨d, Finset.mem_coe.mpr hd, hadj⟩
      have hle := wp_le_card G {a, b} hdom
      have hcard : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    refine ⟨a, b, c, fun x => ⟨?_, ?_⟩⟩
    · intro hx hxc
      subst hxc
      apply hc_not_dom
      rcases hx with rfl | h | rfl | h
      · exact Or.inl (by simp)
      · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨b, by simp, h⟩
    · intro hxc
      rcases hcov x hxc with h | ⟨d, hd, hadj⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr (Or.inr hadj))
  rcases hcases with ⟨_, hcov⟩ | ⟨_, hcov⟩
  · exact hfinish v₀ hcov
  · exact hfinish w₀ hcov

lemma gamma_three_case {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hG : dominationNumber G = 3)
    (hcert : ∀ v w : α, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset α, D.card + 1 = dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : α, x ≠ v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : α, x ≠ w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  rw [hG]
  exact Vz3Red.main ChildH1.solution ChildH2.solution G H hG
    (bresar_normal_form_of_cert G hG hcert)
end GammaThree

end WP_Vizing_R2_H1


theorem lift_three {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : dominationNumber G = 3) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨K, hGK, heq, hmax⟩ := extension G
  have hthree := WP_Vizing_R2_H1.gamma_three_case K H (heq.trans hG)
    (nonedge_certificate K hmax)
  rw [← heq]
  exact hthree.trans (gamma_anti (prod_mono hGK (le_refl H)))

end VizingThreeExtension


namespace VizingSmall

open SimpleGraph Finset
open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

/-! ### Part 1: Basic domination lemmas, monotonicity, isomorphism, γ ≤ 2, disconnected splitting -/

lemma exists_min {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = dominationNumber G ∧ IsDominatingSet G (S : Set V) := by
  classical
  exact Nat.sInf_mem (s := {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G (S : Set V)})
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩

lemma le_card {V : Type} (G : SimpleGraph V) (S : Finset V)
    (hS : IsDominatingSet G (S : Set V)) : dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma gamma_anti {V : Type} [Fintype V] {G K : SimpleGraph V} (h : G ≤ K) :
    dominationNumber K ≤ dominationNumber G := by
  obtain ⟨D, hc, hd⟩ := exists_min G
  rw [← hc]
  refine le_card K D fun v => ?_
  rcases hd v with hv | ⟨s, hs, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨s, hs, h hadj⟩

lemma prod_mono {V W : Type} {G K : SimpleGraph V} {H L : SimpleGraph W}
    (h : G ≤ K) (h' : H ≤ L) : (G □ H) ≤ (K □ L) := by
  intro v w hadj
  rw [boxProd_adj] at hadj ⊢
  rcases hadj with ⟨ha, he⟩ | ⟨ha, he⟩
  · exact Or.inl ⟨h ha, he⟩
  · exact Or.inr ⟨h' ha, he⟩

lemma dominationNumber_congr {V U : Type} [Fintype V] [Fintype U]
    {G : SimpleGraph V} {G' : SimpleGraph U} (e : G ≃g G') :
    dominationNumber G = dominationNumber G' := by
  classical
  have hle : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : SimpleGraph A} {GB : SimpleGraph B}
      (f : GA ≃g GB), dominationNumber GB ≤ dominationNumber GA := by
    intro A B _ _ GA GB f
    obtain ⟨D, hDc, hD⟩ := exists_min GA
    refine (le_card GB (D.image f) fun u => ?_).trans (hDc ▸ card_image_le)
    rcases hD (f.symm u) with h | ⟨s, hs, hadj⟩
    · exact Or.inl (mem_coe.2 (mem_image.2 ⟨f.symm u, mem_coe.1 h, f.apply_symm_apply u⟩))
    · refine Or.inr ⟨f s, mem_coe.2 (mem_image_of_mem f (mem_coe.1 hs)), ?_⟩
      simpa [f.apply_symm_apply] using f.map_rel_iff.2 hadj
  exact le_antisymm (hle e.symm) (hle e)

lemma boxProd_congr_left {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph U} (e : G ≃g G') (H : SimpleGraph W) :
    dominationNumber (G □ H) = dominationNumber (G' □ H) := by
  refine dominationNumber_congr
    { toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl W)
      map_rel_iff' := by
        intro p q
        simp only [Equiv.prodCongr_apply, boxProd_adj]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨e.map_rel_iff.1 h1, h2⟩
          · exact Or.inr ⟨h1, e.injective h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨e.map_rel_iff.2 h1, h2⟩
          · exact Or.inr ⟨h1, congrArg e h2⟩ }

lemma gamma_eq_zero_of_isEmpty {V : Type} [IsEmpty V] (G : SimpleGraph V) :
    dominationNumber G = 0 :=
  Nat.le_zero.1 (le_card G ∅ fun v => (IsEmpty.false v).elim)

lemma le_box_right {V W : Type} [Fintype V] [Fintype W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  obtain ⟨v0⟩ := ‹Nonempty V›
  refine (le_card H (D.image Prod.snd) fun w => ?_).trans (hDc ▸ card_image_le)
  rcases hD (v0, w) with h | ⟨p, hp, hadj⟩
  · exact Or.inl (mem_coe.2 (mem_image.2 ⟨(v0, w), mem_coe.1 h, rfl⟩))
  · rcases boxProd_adj.1 hadj with ⟨_, hw⟩ | ⟨hw, _⟩
    · exact Or.inl (mem_coe.2 (mem_image.2 ⟨p, mem_coe.1 hp, hw.symm⟩))
    · exact Or.inr ⟨p.2, mem_coe.2 (mem_image.2 ⟨p, mem_coe.1 hp, rfl⟩), hw⟩

lemma vizing_gamma_le_one {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : dominationNumber G ≤ 1) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hG with h0 | h1
  · simp [h0]
  · rw [h1, one_mul]
    have hne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := gamma_eq_zero_of_isEmpty G
      omega
    exact le_box_right G H

/-! ### Barcalkin-German theorem (adapted from R1.H2.R1.H1 via LTS Wiki) -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/proofs/wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1.H2.R1.H1.lean#L32-L115 (via LTS Wiki)

private def bgP {α β : Type} [DecidableEq β] {k : ℕ} (D : Finset (α × β)) (c : α → Fin k)
    (i : Fin k) : Finset β :=
  (D.filter (fun p => c p.1 = i)).image Prod.snd

private def bgR {α β : Type} [Fintype β] [DecidableEq β] {k : ℕ} (H : SimpleGraph β)
    [DecidableRel H.Adj] (D : Finset (α × β)) (c : α → Fin k) (i : Fin k) : Finset β :=
  univ.filter (fun y => y ∈ bgP D c i ∨ ∀ z ∈ bgP D c i, ¬ H.Adj y z)

lemma bg_left {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (c : V → Fin (dominationNumber G)) (hc : ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  rw [← hDc]
  have s1 (i : Fin (dominationNumber G)) : dominationNumber H ≤ (bgR H D c i).card := by
    refine le_card H _ fun y => ?_
    by_cases h : y ∈ bgR H D c i
    · exact .inl (mem_coe.2 h)
    · simp only [bgR, mem_filter, mem_univ, true_and, not_or, not_forall, not_not] at h
      obtain ⟨-, z, hz, hyz⟩ := h
      exact .inr ⟨z, mem_coe.2 (mem_filter.2 ⟨mem_univ _, .inl hz⟩), hyz⟩
  have s3 (y : W) : (univ.filter (fun i => y ∈ bgR H D c i)).card ≤
      (D.filter (fun p => p.2 = y)).card := by
    set F := D.filter (fun p => p.2 = y)
    set U := univ.filter (fun i => y ∈ bgR H D c i)
    rcases isEmpty_or_nonempty V with hα | ⟨⟨x0⟩⟩
    · have h0 : dominationNumber G = 0 := gamma_eq_zero_of_isEmpty G
      have := card_le_univ U
      rw [Fintype.card_fin] at this
      omega
    let s : Fin (dominationNumber G) → V := fun i => if h : ∃ x, c x = i then h.choose else x0
    have hdom : IsDominatingSet G (↑(F.image Prod.fst ∪ (univ \ U).image s) : Set V) := fun x => by
      by_cases hx : c x ∈ U
      · have hR := (mem_filter.1 (mem_filter.1 hx).2).2
        by_cases hyP : y ∈ bgP D c (c x)
        · obtain ⟨⟨w, z⟩, hw, hzy⟩ := mem_image.1 hyP
          obtain ⟨hwD, hcw⟩ := mem_filter.1 hw
          have hwF : w ∈ F.image Prod.fst := mem_image.2 ⟨(w, z), mem_filter.2 ⟨hwD, hzy⟩, rfl⟩
          by_cases hxw : x = w
          · subst hxw; exact .inl (mem_coe.2 (mem_union_left _ hwF))
          · exact .inr ⟨w, mem_coe.2 (mem_union_left _ hwF), hc x w hxw hcw.symm⟩
        · have hA := hR.resolve_left hyP
          rcases hD (x, y) with h | ⟨⟨w, z⟩, hw, hadj⟩
          · exact (hyP (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)).elim
          · rcases boxProd_adj.1 hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
            · exact .inr ⟨w, mem_coe.2 (mem_union_left _ (mem_image.2
                ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, hyz.symm⟩, rfl⟩)), hxw⟩
            · exact (hA z (mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw,
                congrArg c hxw.symm⟩, rfl⟩) hyz).elim
      · have hex : ∃ x', c x' = c x := ⟨x, rfl⟩
        have hs : s (c x) = hex.choose := dif_pos hex
        have hcs : c (s (c x)) = c x := hs ▸ hex.choose_spec
        have hmem : s (c x) ∈ (univ \ U).image s :=
          mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hx⟩)
        by_cases hxs : x = s (c x)
        · refine .inl (mem_coe.2 (mem_union_right _ ?_))
          rw [hxs]; exact hmem
        · exact .inr ⟨_, mem_coe.2 (mem_union_right _ hmem), hc x _ hxs hcs.symm⟩
    have h1 := le_card G _ hdom
    have h2 := card_union_le (F.image Prod.fst) ((univ \ U).image s)
    have h3 : ((univ \ U).image s).card ≤ (univ \ U).card := card_image_le
    have h4 : (univ \ U).card + U.card = (univ : Finset (Fin (dominationNumber G))).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have h5 : (F.image Prod.fst).card ≤ F.card := card_image_le
    rw [card_univ, Fintype.card_fin] at h4
    omega
  have e (i : Fin (dominationNumber G)) :
      (bgR H D c i).card = (univ.filter (fun y => y ∈ bgR H D c i)).card := by
    rw [filter_mem_eq_inter, univ_inter]
  have s4 : ∑ i, (bgR H D c i).card ≤ D.card := by
    rw [sum_congr rfl fun i _ => e i]
    exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans_le
      ((sum_le_sum fun y _ => s3 y).trans (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).ge)
  have h := sum_le_sum (s := (univ : Finset (Fin (dominationNumber G)))) fun i _ => s1 i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- Barcalkin-German for γ(G) = 2: complete a maximum clique A and its complement V \ A. -/
lemma vizing_gamma_two {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : dominationNumber G = 2) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  -- Choose an inclusion-maximal clique A in G
  let cliques : Finset (Finset V) := univ.filter (fun A => G.IsClique (A : Set V))
  have hne : cliques.Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [SimpleGraph.IsClique]⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := cliques.exists_max_image Finset.card hne
  have hA_cl : G.IsClique (A : Set V) := (mem_filter.1 hA_mem).2
  have hA_maximal : ∀ w : V, w ∉ A → ¬ G.IsClique (insert w A : Set V) := by
    intro w hw hcl
    have hmem : insert w A ∈ cliques := mem_filter.2 ⟨mem_univ _, by simpa using hcl⟩
    have hle := hA_max (insert w A) hmem
    rw [card_insert_of_notMem hw] at hle
    omega
  -- Define supergraph G' making A and V \ A cliques while keeping all edges of G
  let G' : SimpleGraph V :=
    SimpleGraph.fromRel (fun x y => G.Adj x y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∉ A ∧ y ∉ A))
  have hleG : G ≤ G' := fun x y h => by
    simp only [G', fromRel_adj]
    exact ⟨h.ne, Or.inl (Or.inl h)⟩
  have hge2 : 2 ≤ dominationNumber G' := by
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hSc, hS⟩ := exists_min G'
    have hS1 : S.card ≤ 1 := by omega
    rcases card_le_one.1 hS1 |> fun h => eq_empty_or_nonempty S with h0 | ⟨u, hu⟩
    · rw [h0] at hS
      have hneV : Nonempty V := by
        by_contra he; rw [not_nonempty_iff] at he
        have := gamma_eq_zero_of_isEmpty G; omega
      obtain ⟨v0⟩ := hneV
      rcases hS v0 with hv | ⟨s, hs, _⟩
      · simp at hv
      · simp at hs
    · have hSu : S = {u} := by
        ext x; simp only [mem_singleton]
        exact ⟨fun hx => card_le_one.1 hS1 x hx u hu, fun hx => hx ▸ hu⟩
      rw [hSu] at hS
      by_cases huA : u ∈ A
      · -- u ∈ A dominates all of V in G': for every w ∉ A, u ~_G' w implies u ~_G w!
        -- Wait: u ∈ A and w ∉ A -> in G', u ~_G' w iff u ~_G w!
        -- Also u ∈ A and w ∈ A (w ≠ u) -> u ~_G w since A is a clique in G!
        -- Hence {u} dominates G, contradicting γ(G) = 2!
        have hdomG : IsDominatingSet G ({u} : Set V) := fun w => by
          by_cases hwu : w = u
          · exact Or.inl (by simp [hwu])
          · by_cases hwA : w ∈ A
            · exact Or.inr ⟨u, by simp, hA_cl hwA huA hwu⟩
            · rcases hS w with h | ⟨s, hs, hadj⟩
              · exact (hwu (by simpa using h)).elim
              · have hsu : s = u := by simpa using hs
                subst hsu
                simp only [G', fromRel_adj] at hadj
                rcases hadj.2 with (h | ⟨h1, _⟩ | ⟨_, h2⟩) | (h | ⟨_, h2⟩ | ⟨h1, _⟩)
                · exact Or.inr ⟨s, by simp, h⟩
                · exact (hwA h1).elim
                · exact (h2 huA).elim
                · exact Or.inr ⟨s, by simp, h.symm⟩
                · exact (hwA h2).elim
                · exact (h1 huA).elim
        have := le_card G {u} (by simpa using hdomG)
        simp at this; omega
      · -- u ∉ A: by maximality of A, ∃ a ∈ A with ¬ G.Adj u a.
        -- Since a ∈ A and u ∉ A, ¬ G'.Adj a u, contradicting hS a!
        have hnotcl := hA_maximal u huA
        have hex : ∃ a ∈ A, ¬ G.Adj a u := by
          by_contra hall
          push Not at hall
          apply hnotcl
          intro x hx y hy hxy
          simp only [Set.mem_insert_iff, mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (hall y hy).symm
          · exact hall x hx
          · exact hA_cl hx hy hxy
        obtain ⟨a, haA, hnau⟩ := hex
        rcases hS a with h | ⟨s, hs, hadj⟩
        · have hau : a = u := by simpa using h
          exact huA (hau ▸ haA)
        · have hsu : s = u := by simpa using hs
          subst hsu
          simp only [G', fromRel_adj] at hadj
          rcases hadj.2 with (h | ⟨_, h2⟩ | ⟨h1, _⟩) | (h | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hnau h
          · exact huA h2
          · exact h1 haA
          · exact hnau h.symm
          · exact huA h1
          · exact h2 haA
  have hG'eq : dominationNumber G' = 2 := le_antisymm ((gamma_anti hleG).trans hG.le) hge2
  let c : V → Fin (dominationNumber G') := fun v =>
    ⟨if v ∈ A then 0 else 1, by rw [hG'eq]; split_ifs <;> omega⟩
  have hc : ∀ x y : V, x ≠ y → c x = c y → G'.Adj x y := by
    intro x y hxy hceq
    have hval : (if x ∈ A then (0 : ℕ) else 1) = (if y ∈ A then 0 else 1) :=
      congrArg Fin.val hceq
    simp only [G', fromRel_adj]
    refine ⟨hxy, Or.inl ?_⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · simp [hx, hy] at hval
    · simp [hx, hy] at hval
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
  calc dominationNumber G * dominationNumber H
      = dominationNumber G' * dominationNumber H := by rw [hG, hG'eq]
    _ ≤ dominationNumber (G' □ H) := bg_left G' H c hc
    _ ≤ dominationNumber (G □ H) := gamma_anti (prod_mono hleG le_rfl)

/-! ### Part 2: Disconnected graph reduction -/

lemma vizing_of_disconnected {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    (ih : ∀ {U : Type} [Fintype U] (G' : SimpleGraph U),
      Fintype.card U < Fintype.card V →
      dominationNumber G' * dominationNumber H ≤ dominationNumber (G' □ H)) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  let V1 := {v : V // v ∈ S}
  let V2 := {v : V // v ∉ S}
  let G1 : SimpleGraph V1 := G.induce (S : Set V)
  let G2 : SimpleGraph V2 := G.induce ((S : Set V)ᶜ)
  have hlt1 : Fintype.card V1 < Fintype.card V := by
    rw [Fintype.card_subtype]
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSnu (Finset.eq_univ_iff_forall.2 fun x => hsub (Finset.mem_univ x))
    have hcard : S.card + (Finset.univ \ S).card = Fintype.card V := by
      rw [← Finset.card_univ]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      omega
    have hpos := hne.card_pos
    have hfilt : (Finset.univ.filter (fun v => v ∈ S)) = S := by ext x; simp
    rw [hfilt]; omega
  have hlt2 : Fintype.card V2 < Fintype.card V := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun v => v ∉ S)) = Finset.univ \ S := by ext x; simp
    rw [hfilt]
    have hcard : (Finset.univ \ S).card + S.card = Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hpos := hSne.card_pos
    omega
  -- γ(G) ≤ γ(G1) + γ(G2)
  have hgamma_le : dominationNumber G ≤ dominationNumber G1 + dominationNumber G2 := by
    obtain ⟨D1, hD1c, hD1⟩ := exists_min G1
    obtain ⟨D2, hD2c, hD2⟩ := exists_min G2
    let D : Finset V := D1.image Subtype.val ∪ D2.image Subtype.val
    have hdom : IsDominatingSet G (D : Set V) := fun v => by
      by_cases hv : v ∈ S
      · rcases hD1 ⟨v, hv⟩ with h | ⟨s, hs, hadj⟩
        · exact Or.inl (mem_coe.2 (mem_union_left _ (mem_image.2 ⟨⟨v, hv⟩, mem_coe.1 h, rfl⟩)))
        · exact Or.inr ⟨s.1, mem_coe.2 (mem_union_left _ (mem_image.2 ⟨s, mem_coe.1 hs, rfl⟩)), hadj⟩
      · rcases hD2 ⟨v, hv⟩ with h | ⟨s, hs, hadj⟩
        · exact Or.inl (mem_coe.2 (mem_union_right _ (mem_image.2 ⟨⟨v, hv⟩, mem_coe.1 h, rfl⟩)))
        · exact Or.inr ⟨s.1, mem_coe.2 (mem_union_right _ (mem_image.2 ⟨s, mem_coe.1 hs, rfl⟩)), hadj⟩
    calc dominationNumber G ≤ D.card := le_card G D hdom
      _ ≤ (D1.image Subtype.val).card + (D2.image Subtype.val).card := card_union_le _ _
      _ ≤ D1.card + D2.card := Nat.add_le_add card_image_le card_image_le
      _ = dominationNumber G1 + dominationNumber G2 := by rw [hD1c, hD2c]
  -- γ(G1 □ H) + γ(G2 □ H) ≤ γ(G □ H)
  have hprod_le : dominationNumber (G1 □ H) + dominationNumber (G2 □ H) ≤ dominationNumber (G □ H) := by
    obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
    let D1 : Finset (V1 × W) := Finset.univ.filter (fun p => (p.1.1, p.2) ∈ D)
    let D2 : Finset (V2 × W) := Finset.univ.filter (fun p => (p.1.1, p.2) ∈ D)
    have hdom1 : IsDominatingSet (G1 □ H) (D1 : Set (V1 × W)) := fun ⟨⟨v, hv⟩, w⟩ => by
      rcases hD (v, w) with h | ⟨⟨u, y⟩, huy, hadj⟩
      · exact Or.inl (mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_coe.1 h⟩))
      · rcases boxProd_adj.1 hadj with ⟨hvu, rfl⟩ | ⟨hwy, rfl⟩
        · have hu : u ∈ S := by
            by_contra huS
            exact hcut v hv u huS hvu
          exact Or.inr ⟨(⟨u, hu⟩, w), mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_coe.1 huy⟩),
            boxProd_adj.2 (Or.inl ⟨hvu, rfl⟩)⟩
        · exact Or.inr ⟨(⟨v, hv⟩, y), mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_coe.1 huy⟩),
            boxProd_adj.2 (Or.inr ⟨hwy, rfl⟩)⟩
    have hdom2 : IsDominatingSet (G2 □ H) (D2 : Set (V2 × W)) := fun ⟨⟨v, hv⟩, w⟩ => by
      rcases hD (v, w) with h | ⟨⟨u, y⟩, huy, hadj⟩
      · exact Or.inl (mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_coe.1 h⟩))
      · rcases boxProd_adj.1 hadj with ⟨hvu, rfl⟩ | ⟨hwy, rfl⟩
        · have hu : u ∉ S := fun huS => hcut u huS v hv hvu.symm
          exact Or.inr ⟨(⟨u, hu⟩, w), mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_coe.1 huy⟩),
            boxProd_adj.2 (Or.inl ⟨hvu, rfl⟩)⟩
        · exact Or.inr ⟨(⟨v, hv⟩, y), mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_coe.1 huy⟩),
            boxProd_adj.2 (Or.inr ⟨hwy, rfl⟩)⟩
    have hcard1 : D1.card = (D.filter (fun p => p.1 ∈ S)).card := by
      refine Finset.card_bij (fun p _ => (p.1.1, p.2)) ?_ ?_ ?_
      · intro p hp
        exact mem_filter.2 ⟨(mem_filter.1 hp).2, p.1.2⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (Subtype.ext (congrArg (Prod.fst : V × W → V) heq)) (congrArg (Prod.snd : V × W → W) heq)
      · intro q hq
        obtain ⟨hqD, hqS⟩ := mem_filter.1 hq
        exact ⟨(⟨q.1, hqS⟩, q.2), mem_filter.2 ⟨mem_univ _, hqD⟩, rfl⟩
    have hcard2 : D2.card = (D.filter (fun p => p.1 ∉ S)).card := by
      refine Finset.card_bij (fun p _ => (p.1.1, p.2)) ?_ ?_ ?_
      · intro p hp
        exact mem_filter.2 ⟨(mem_filter.1 hp).2, p.1.2⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (Subtype.ext (congrArg (Prod.fst : V × W → V) heq)) (congrArg (Prod.snd : V × W → W) heq)
      · intro q hq
        obtain ⟨hqD, hqS⟩ := mem_filter.1 hq
        exact ⟨(⟨q.1, hqS⟩, q.2), mem_filter.2 ⟨mem_univ _, hqD⟩, rfl⟩
    have hsum : D1.card + D2.card = D.card := by
      rw [hcard1, hcard2]
      exact Finset.card_filter_add_card_filter_not (s := D) (fun p => p.1 ∈ S)
    calc dominationNumber (G1 □ H) + dominationNumber (G2 □ H)
        ≤ D1.card + D2.card := Nat.add_le_add (le_card _ D1 hdom1) (le_card _ D2 hdom2)
      _ = D.card := hsum
      _ = dominationNumber (G □ H) := hDc
  calc dominationNumber G * dominationNumber H
      ≤ (dominationNumber G1 + dominationNumber G2) * dominationNumber H :=
        Nat.mul_le_mul_right _ hgamma_le
    _ = dominationNumber G1 * dominationNumber H + dominationNumber G2 * dominationNumber H :=
        Nat.add_mul _ _ _
    _ ≤ dominationNumber (G1 □ H) + dominationNumber (G2 □ H) :=
        Nat.add_le_add (ih G1 hlt1) (ih G2 hlt2)
    _ ≤ dominationNumber (G □ H) := hprod_le

/-! ### Part 3: General k-colouring bound & 2-packing of size γ(G) - 1 (Traverso Lemma 5 / Hartnell-Rall) -/

lemma k_mul_le_of_colouring {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (k : ℕ) (n : W → ℕ) (C : W → Finset (Fin k))
    (hc : ∀ y, (C y).card ≤ n y)
    (hcov : ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y') :
    k * dominationNumber H ≤ ∑ y : W, n y := by
  have hdom : ∀ i : Fin k, dominationNumber H ≤ (univ.filter fun y => i ∈ C y).card := fun i =>
    le_card H _ fun y => by
      rcases hcov y i with h | ⟨y', hy', hi⟩
      · exact .inl (mem_coe.2 (mem_filter.2 ⟨mem_univ y, h⟩))
      · exact .inr ⟨y', mem_coe.2 (mem_filter.2 ⟨mem_univ y', hi⟩), hy'⟩
  have hsum : k * dominationNumber H ≤ ∑ i : Fin k, (univ.filter fun y => i ∈ C y).card := by
    have := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => hdom i
    simpa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using this
  have hswap : ∑ i : Fin k, (univ.filter fun y => i ∈ C y).card = ∑ y : W, (C y).card := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset W))
      (t := (univ : Finset (Fin k))) (r := fun y i => i ∈ C y)
    simp only [bipartiteAbove, bipartiteBelow] at h1
    rw [← h1]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext i; simp
  exact hsum.trans (hswap.le.trans (sum_le_sum fun y _ => hc y))

/-- Every finite graph has a maximal independent set inside any subset `U`. -/
lemma exists_maximal_indep {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) :
    ∃ I : Finset W, I ⊆ U ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) ∧
      (∀ u ∈ U, u ∈ I ∨ ∃ v ∈ I, H.Adj u v) := by
  classical
  let indeps := U.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
  have hne : indeps.Nonempty := ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), by simp⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := indeps.exists_max_image Finset.card hne
  obtain ⟨hI_pow, hI_ind⟩ := mem_filter.1 hI_mem
  refine ⟨I, mem_powerset.1 hI_pow, hI_ind, fun u huU => ?_⟩
  by_cases huI : u ∈ I
  · exact Or.inl huI
  · right
    by_contra hno
    push Not at hno
    have hmem : insert u I ∈ indeps := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset huU (mem_powerset.1 hI_pow)), ?_⟩
      intro x hx y hy
      rcases mem_insert.1 hx with rfl | hxI <;> rcases mem_insert.1 hy with rfl | hyI
      · exact H.loopless.irrefl _
      · exact hno y hyI
      · exact fun h => hno x hxI h.symm
      · exact hI_ind x hxI y hyI
    have hle := hI_max (insert u I) hmem
    rw [card_insert_of_notMem huI] at hle
    omega

/-- Hartnell-Rall Corollary 3.2 (proved via Traverso Lemma 5):
if `G` has `γ(G) = k + 1` and a 2-packing of size `k`, then `(k + 1) * γ(H) ≤ γ(G □ H)`. -/
lemma vizing_of_packing_pred {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (hG : dominationNumber G = k + 1)
    (a : Fin k → V) (hinj : Function.Injective a)
    (hpack : ∀ i j : Fin k, i ≠ j → ∀ x : V,
      ¬ ((x = a i ∨ G.Adj x (a i)) ∧ (x = a j ∨ G.Adj x (a j)))) :
    (k + 1) * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  rw [← hDc]
  let fiber (y : W) : Finset V := (D.filter (fun p => p.2 = y)).image Prod.fst
  have hfiber_card (y : W) : (fiber y).card ≤ (D.filter (fun p => p.2 = y)).card := card_image_le
  have hfiber_mem (x : V) (y : W) : x ∈ fiber y ↔ (x, y) ∈ D := by
    simp only [fiber, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x', y'⟩, ⟨h1, rfl⟩, rfl⟩; exact h1
    · intro h; exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩
  let hits (y : W) (i : Fin k) : Prop := ∃ x ∈ fiber y, x = a i ∨ G.Adj x (a i)
  let A0 (y : W) : Finset (Fin k) := univ.filter (fun i => hits y i)
  -- Each vertex of `fiber y` belongs to at most one closed neighborhood `N[a i]`
  have hA0_le (y : W) : (A0 y).card ≤ (fiber y).card := by
    have hex : ∀ i ∈ A0 y, ∃ x ∈ fiber y, x = a i ∨ G.Adj x (a i) := fun i hi => (mem_filter.1 hi).2
    choose f hf_mem hf_adj using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ A0 y then f i h else a i) ?_ ?_
    · intro i hi
      have hi' : i ∈ A0 y := mem_coe.1 hi
      simp [hi', hf_mem i hi']
    · intro i hi j hj heq
      have hi' : i ∈ A0 y := mem_coe.1 hi
      have hj' : j ∈ A0 y := mem_coe.1 hj
      simp only [hi', hj', ↓reduceDIte] at heq
      by_contra hne
      exact hpack i j hne (f i hi') ⟨hf_adj i hi', heq ▸ hf_adj j hj'⟩
  let last : Fin (k + 1) := Fin.last k
  let C0 (y : W) : Finset (Fin (k + 1)) :=
    (A0 y).image Fin.castSucc ∪ (if (A0 y).card < (fiber y).card then {last} else ∅)
  have hC0_cast (y : W) (i : Fin k) : i.castSucc ∈ C0 y ↔ i ∈ A0 y := by
    simp only [C0, mem_union, mem_image]
    constructor
    · rintro (⟨j, hj, hji⟩ | hlast)
      · exact Fin.castSucc_injective k hji ▸ hj
      · split_ifs at hlast with hlt
        · exact (Fin.castSucc_ne_last i (mem_singleton.1 hlast)).elim
        · simp at hlast
    · intro hi; exact Or.inl ⟨i, hi, rfl⟩
  have hC0_last (y : W) : last ∈ C0 y ↔ (A0 y).card < (fiber y).card := by
    simp only [C0, mem_union, mem_image]
    constructor
    · rintro (⟨j, _, hj⟩ | hlast)
      · exact (Fin.castSucc_ne_last j hj).elim
      · split_ifs at hlast with hlt
        · exact hlt
        · simp at hlast
    · intro hlt; exact Or.inr (by simp [hlt])
  have hC0_card (y : W) : (C0 y).card ≤ (fiber y).card := by
    have hdisj : Disjoint ((A0 y).image Fin.castSucc)
        (if (A0 y).card < (fiber y).card then {last} else ∅) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨j, _, rfl⟩ := mem_image.1 hc1
      split_ifs at hc2 with hlt
      · exact Fin.castSucc_ne_last j (mem_singleton.1 hc2)
      · simp at hc2
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (Fin.castSucc_injective k)]
    split_ifs with hlt
    · simp only [card_singleton]; omega
    · simp only [card_empty, add_zero]; exact hA0_le y
  -- Vertices that don't see `last` in their closed neighborhood in H
  let U : Finset W := univ.filter (fun y => last ∉ C0 y ∧ ∀ y', H.Adj y y' → last ∉ C0 y')
  obtain ⟨I, hIU, hI_ind, hI_max⟩ := exists_maximal_indep H U
  -- For every y ∈ U, y has no spare slot: |A0 y| = |fiber y|, AND every neighbor y' has no spare slot!
  have hU_eq (y : W) (hy : last ∉ C0 y) : (A0 y).card = (fiber y).card := by
    have hlt : ¬ (A0 y).card < (fiber y).card := fun h => hy ((hC0_last y).2 h)
    have hle := hA0_le y
    omega
  -- If a vertex y' has no spare slot, every x ∈ fiber y' lies in N[a i] for some i
  have h_no_spare_in_pack (y' : W) (hy' : last ∉ C0 y') (x : V) (hx : x ∈ fiber y') :
      ∃ i : Fin k, x = a i ∨ G.Adj x (a i) := by
    by_contra hnone
    push Not at hnone
    have heq := hU_eq y' hy'
    -- Every i ∈ A0 y' has a witness in fiber y' \ {x}!
    have hsub : (A0 y').card ≤ ((fiber y').erase x).card := by
      have hex : ∀ i ∈ A0 y', ∃ z ∈ (fiber y').erase x, z = a i ∨ G.Adj z (a i) := by
        intro i hi
        obtain ⟨z, hz, hza⟩ := (mem_filter.1 hi).2
        refine ⟨z, mem_erase.2 ⟨?_, hz⟩, hza⟩
        rintro rfl
        rcases hza with h1 | h2
        · exact (hnone i).1 h1
        · exact (hnone i).2 h2
      choose f hf_mem hf_adj using hex
      refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ A0 y' then f i h else a i) ?_ ?_
      · intro i hi
        have hi' : i ∈ A0 y' := mem_coe.1 hi
        simp only [hi', ↓reduceDIte]
        exact mem_coe.2 (hf_mem i hi')
      · intro i hi j hj hfeq
        have hi' : i ∈ A0 y' := mem_coe.1 hi
        have hj' : j ∈ A0 y' := mem_coe.1 hj
        simp only [hi', hj', ↓reduceDIte] at hfeq
        by_contra hne
        exact hpack i j hne (f i hi') ⟨hf_adj i hi', hfeq ▸ hf_adj j hj'⟩
    rw [card_erase_of_mem hx] at hsub
    have hpos : 0 < (fiber y').card := card_pos.2 ⟨x, hx⟩
    omega
  -- Key lemma: for each y ∈ I, there exists an anchor `swapIdx y : Fin k` such that:
  --   (1) swapIdx y ∈ A0 y
  --   (2) a (swapIdx y) ∉ fiber y
  --   (3) ∃ y', H.Adj y y' ∧ swapIdx y ∈ A0 y'
  have hswap_ex : ∀ y : W, y ∈ I →
      ∃ i : Fin k, i ∈ A0 y ∧ a i ∉ fiber y ∧ ∃ y', H.Adj y y' ∧ i ∈ A0 y' := by
    intro y hyI
    have hyU := hIU hyI
    obtain ⟨hy_last, hy_nbr_last⟩ := (mem_filter.1 hyU).2
    -- Consider S_y = fiber y ∪ {a i | i ∉ A0 y}. Its size is ≤ |fiber y| + (k - |A0 y|) = k < k + 1 = γ(G)!
    let Sy : Finset V := fiber y ∪ (univ \ A0 y).image a
    have hSy_card : Sy.card ≤ k := by
      have h1 := card_union_le (fiber y) ((univ \ A0 y).image a)
      have h2 : ((univ \ A0 y).image a).card ≤ (univ \ A0 y).card := card_image_le
      have h3 : (univ \ A0 y).card + (A0 y).card = k := by
        have := card_sdiff_add_card_eq_card (subset_univ (A0 y))
        rw [card_univ, Fintype.card_fin] at this
        exact this
      have h4 := hU_eq y hy_last
      dsimp only [Sy]
      omega
    have hnotdom : ¬ IsDominatingSet G (Sy : Set V) := by
      intro hdom
      have := le_card G Sy hdom
      omega
    unfold IsDominatingSet at hnotdom
    push Not at hnotdom
    obtain ⟨z, hz_not_mem, hz_not_adj⟩ := hnotdom
    -- (z, y) is dominated in G □ H, not horizontally by fiber y, so vertically by some (z, y') ∈ D!
    have hz_vert : ∃ y', H.Adj y y' ∧ z ∈ fiber y' := by
      rcases hD (z, y) with h | ⟨⟨w, y'⟩, hw, hadj⟩
      · exact (hz_not_mem (mem_coe.2 (mem_union_left _ ((hfiber_mem z y).2 (mem_coe.1 h))))).elim
      · rcases boxProd_adj.1 hadj with ⟨hzw, rfl⟩ | ⟨hyy', rfl⟩
        · exact (hz_not_adj w (mem_coe.2 (mem_union_left _ ((hfiber_mem w y).2 (mem_coe.1 hw)))) hzw).elim
        · exact ⟨y', hyy', (hfiber_mem z y').2 (mem_coe.1 hw)⟩
    obtain ⟨y', hyy', hz_y'⟩ := hz_vert
    obtain ⟨i, hzi⟩ := h_no_spare_in_pack y' (hy_nbr_last y' hyy') z hz_y'
    have hi_A0 : i ∈ A0 y := by
      by_contra hni
      have hai_Sy : a i ∈ Sy := mem_union_right _ (mem_image_of_mem a (mem_sdiff.2 ⟨mem_univ i, hni⟩))
      rcases hzi with rfl | hza
      · exact hz_not_mem (mem_coe.2 hai_Sy)
      · exact hz_not_adj (a i) (mem_coe.2 hai_Sy) hza
    have hai_not_fib : a i ∉ fiber y := by
      intro hmem
      have hai_Sy : a i ∈ Sy := mem_union_left _ hmem
      rcases hzi with rfl | hza
      · exact hz_not_mem (mem_coe.2 hai_Sy)
      · exact hz_not_adj (a i) (mem_coe.2 hai_Sy) hza
    have hi_y' : i ∈ A0 y' := mem_filter.2 ⟨mem_univ i, ⟨z, hz_y', hzi⟩⟩
    exact ⟨i, hi_A0, hai_not_fib, ⟨y', hyy', hi_y'⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [zero_add, one_mul]
    have hneV : Nonempty V := by
      by_contra he; rw [not_nonempty_iff] at he
      have := gamma_eq_zero_of_isEmpty G; omega
    have := le_box_right G H
    omega
  let swapI (y : W) : Fin k :=
    if h : y ∈ I then (hswap_ex y h).choose else ⟨0, hk_pos⟩
  have hswap_spec (y : W) (hy : y ∈ I) :
      swapI y ∈ A0 y ∧ a (swapI y) ∉ fiber y ∧ ∃ y', H.Adj y y' ∧ swapI y ∈ A0 y' := by
    simp only [swapI, hy, ↓reduceDIte]
    exact (hswap_ex y hy).choose_spec
  -- Define final colouring C : W → Finset (Fin (k + 1))
  let C (y : W) : Finset (Fin (k + 1)) :=
    if y ∈ I then insert last ((C0 y).erase (swapI y).castSucc) else C0 y
  have hC_card (y : W) : (C y).card ≤ (D.filter (fun p => p.2 = y)).card := by
    refine le_trans ?_ (hfiber_card y)
    dsimp only [C]
    split_ifs with hyI
    · have hmem : (swapI y).castSucc ∈ C0 y := (hC0_cast y (swapI y)).2 (hswap_spec y hyI).1
      have hnl : last ∉ (C0 y).erase (swapI y).castSucc := fun h =>
        (mem_filter.1 (hIU hyI)).2.1 (mem_of_mem_erase h)
      rw [card_insert_of_notMem hnl, card_erase_of_mem hmem]
      have hpos : 1 ≤ (C0 y).card := card_pos.2 ⟨_, hmem⟩
      have hle := hC0_card y
      omega
    · exact hC0_card y
  have hC_cov (y : W) (c : Fin (k + 1)) : c ∈ C y ∨ ∃ y', H.Adj y y' ∧ c ∈ C y' := by
    refine Fin.lastCases ?_ ?_ c
    · -- c = last
      by_cases hyU : y ∈ U
      · rcases hI_max y hyU with hyI | ⟨y', hy'I, hyy'⟩
        · exact Or.inl (by dsimp only [C]; rw [if_pos hyI]; exact mem_insert_self _ _)
        · exact Or.inr ⟨y', hyy', by dsimp only [C]; rw [if_pos hy'I]; exact mem_insert_self _ _⟩
      · simp only [U, mem_filter, mem_univ, true_and, not_and_or, not_forall, not_not] at hyU
        rcases hyU with hlast | ⟨y', hyy', hlast⟩
        · have hyNI : y ∉ I := fun hyI => (mem_filter.1 (hIU hyI)).2.1 hlast
          exact Or.inl (by dsimp only [C]; rw [if_neg hyNI]; exact hlast)
        · have hy'NI : y' ∉ I := fun hy'I => (mem_filter.1 (hIU hy'I)).2.1 hlast
          exact Or.inr ⟨y', hyy', by dsimp only [C]; rw [if_neg hy'NI]; exact hlast⟩
    · -- c = i.castSucc
      intro i
      by_cases hi : i ∈ A0 y
      · by_cases hyI : y ∈ I
        · by_cases hsw : i = swapI y
          · subst hsw
            obtain ⟨_, _, y', hyy', hi'⟩ := hswap_spec y hyI
            have hy'NI : y' ∉ I := fun hy'I => hI_ind y hyI y' hy'I hyy'
            exact Or.inr ⟨y', hyy', by simp [C, hy'NI, (hC0_cast y' _).2 hi']⟩
          · left
            simp only [C, hyI, ↓reduceIte, mem_insert, mem_erase]
            exact Or.inr ⟨fun h => hsw (Fin.castSucc_injective k h), (hC0_cast y i).2 hi⟩
        · exact Or.inl (by simp [C, hyI, (hC0_cast y i).2 hi])
      · -- i ∉ A0 y: (a i, y) is not dominated horizontally by fiber y, so vertically by (a i, y') ∈ D!
        have hex : ∃ y', H.Adj y y' ∧ a i ∈ fiber y' := by
          rcases hD (a i, y) with h | ⟨⟨w, y'⟩, hw, hadj⟩
          · exact (hi (mem_filter.2 ⟨mem_univ i, ⟨a i, (hfiber_mem (a i) y).2 (mem_coe.1 h), Or.inl rfl⟩⟩)).elim
          · rcases boxProd_adj.1 hadj with ⟨haw, rfl⟩ | ⟨hyy', rfl⟩
            · exact (hi (mem_filter.2 ⟨mem_univ i, ⟨w, (hfiber_mem w y).2 (mem_coe.1 hw), Or.inr haw.symm⟩⟩)).elim
            · exact ⟨y', hyy', (hfiber_mem (a i) y').2 (mem_coe.1 hw)⟩
        obtain ⟨y', hyy', hai_y'⟩ := hex
        have hi' : i ∈ A0 y' := mem_filter.2 ⟨mem_univ i, ⟨a i, hai_y', Or.inl rfl⟩⟩
        refine Or.inr ⟨y', hyy', ?_⟩
        by_cases hy'I : y' ∈ I
        · have hne_sw : i ≠ swapI y' := fun h => (hswap_spec y' hy'I).2.1 (h ▸ hai_y')
          simp only [C, hy'I, ↓reduceIte, mem_insert, mem_erase]
          exact Or.inr ⟨fun h => hne_sw (Fin.castSucc_injective k h), (hC0_cast y' i).2 hi'⟩
        · simp [C, hy'I, (hC0_cast y' i).2 hi']
  have hbound := k_mul_le_of_colouring H (k + 1) (fun y => (D.filter (fun p => p.2 = y)).card) C hC_card hC_cov
  have hsum : ∑ y : W, (D.filter (fun p => p.2 = y)).card = D.card :=
    (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).symm
  omega

/-! ### Part 4: Bollobás-Cockayne private-neighbor decomposition & high-degree lemma -/

/-- Bollobás-Cockayne (1979): in a finite graph with no isolated vertices, there is a minimum
dominating set `D` such that every `u ∈ D` has an external private neighbor `p u ∈ V \ D`. -/
lemma bollobas_cockayne {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ D : Finset V, D.card = dominationNumber G ∧ IsDominatingSet G (D : Set V) ∧
      ∃ p : V → V, ∀ u ∈ D, p u ∉ D ∧ G.Adj u (p u) ∧ ∀ v ∈ D, v ≠ u → ¬ G.Adj v (p u) := by
  classical
  let minDoms : Finset (Finset V) :=
    univ.filter (fun D => D.card = dominationNumber G ∧ IsDominatingSet G (D : Set V))
  have hne : minDoms.Nonempty := by
    obtain ⟨D, hDc, hD⟩ := exists_min G
    exact ⟨D, mem_filter.2 ⟨mem_univ D, hDc, hD⟩⟩
  let internalEdges (D : Finset V) : ℕ := ((D ×ˢ D).filter (fun q => G.Adj q.1 q.2)).card
  obtain ⟨D, hD_mem, hD_max⟩ := minDoms.exists_max_image internalEdges hne
  obtain ⟨hDc, hDdom⟩ := (mem_filter.1 hD_mem).2
  have hpriv : ∀ u ∈ D, ∃ w : V, w ∉ D ∧ G.Adj u w ∧ ∀ v ∈ D, v ≠ u → ¬ G.Adj v w := by
    intro u huD
    by_contra hno
    push Not at hno
    -- Every w ∉ D adjacent to u is also adjacent to some v ∈ D \ {u}
    by_cases h_in : ∃ v ∈ D, G.Adj u v
    · -- D \ {u} already dominates G, contradicting minimality!
      obtain ⟨v0, hv0D, huv0⟩ := h_in
      have hdom' : IsDominatingSet G ((D.erase u : Finset V) : Set V) := fun x => by
        by_cases hxu : x = u
        · subst hxu
          exact Or.inr ⟨v0, mem_coe.2 (mem_erase.2 ⟨huv0.ne.symm, hv0D⟩), huv0⟩
        · by_cases hxD : x ∈ D
          · exact Or.inl (mem_coe.2 (mem_erase.2 ⟨hxu, hxD⟩))
          · rcases hDdom x with h | ⟨s, hs, hxs⟩
            · exact (hxD (mem_coe.1 h)).elim
            · by_cases hsu : s = u
              · subst hsu
                obtain ⟨v, hvD, hvu, hvw⟩ := hno x hxD hxs.symm
                exact Or.inr ⟨v, mem_coe.2 (mem_erase.2 ⟨hvu, hvD⟩), hvw.symm⟩
              · exact Or.inr ⟨s, mem_coe.2 (mem_erase.2 ⟨hsu, mem_coe.1 hs⟩), hxs⟩
      have hle := le_card G (D.erase u) hdom'
      rw [card_erase_of_mem huD, hDc] at hle
      have hpos : 0 < dominationNumber G := hDc ▸ card_pos.2 ⟨u, huD⟩
      omega
    · -- u has NO neighbor in D; pick any neighbor w of u (so w ∉ D) and swap u ↦ w!
      push Not at h_in
      obtain ⟨w, huw⟩ := hnoiso u
      have hwD : w ∉ D := fun h => h_in w h huw
      obtain ⟨v0, hv0D, hv0u, hv0w⟩ := hno w hwD huw
      let D' : Finset V := insert w (D.erase u)
      have hD'c : D'.card = dominationNumber G := by
        rw [card_insert_of_notMem (fun h => hwD (mem_of_mem_erase h)), card_erase_of_mem huD, hDc]
        have hpos : 0 < dominationNumber G := hDc ▸ card_pos.2 ⟨u, huD⟩
        omega
      have hD'dom : IsDominatingSet G (D' : Set V) := fun x => by
        by_cases hxu : x = u
        · subst hxu; exact Or.inr ⟨w, mem_coe.2 (mem_insert_self w _), huw⟩
        · by_cases hxw : x = w
          · subst hxw; exact Or.inl (mem_coe.2 (mem_insert_self x _))
          · by_cases hxD : x ∈ D
            · exact Or.inl (mem_coe.2 (mem_insert_of_mem (mem_erase.2 ⟨hxu, hxD⟩)))
            · rcases hDdom x with h | ⟨s, hs, hxs⟩
              · exact (hxD (mem_coe.1 h)).elim
              · by_cases hsu : s = u
                · subst hsu
                  obtain ⟨v, hvD, hvu, hvx⟩ := hno x hxD hxs.symm
                  exact Or.inr ⟨v, mem_coe.2 (mem_insert_of_mem (mem_erase.2 ⟨hvu, hvD⟩)), hvx.symm⟩
                · exact Or.inr ⟨s, mem_coe.2 (mem_insert_of_mem (mem_erase.2 ⟨hsu, mem_coe.1 hs⟩)), hxs⟩
      have hD'_mem : D' ∈ minDoms := mem_filter.2 ⟨mem_univ D', hD'c, hD'dom⟩
      have hsub : (D ×ˢ D).filter (fun q => G.Adj q.1 q.2) ⊂
          (D' ×ˢ D').filter (fun q => G.Adj q.1 q.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(w, v0), mem_filter.2 ⟨mem_product.2 ⟨mem_insert_self _ _,
            mem_insert_of_mem (mem_erase.2 ⟨hv0u, hv0D⟩)⟩, hv0w.symm⟩, ?_⟩
          simp [hwD]
        · intro ⟨x, y⟩ hxy
          obtain ⟨hmem, hadj⟩ := mem_filter.1 hxy
          obtain ⟨hxD, hyD⟩ := mem_product.1 hmem
          have hxu : x ≠ u := fun h => h_in y hyD (h ▸ hadj)
          have hyu : y ≠ u := fun h => h_in x hxD (h ▸ hadj.symm)
          exact mem_filter.2 ⟨mem_product.2
            ⟨mem_insert_of_mem (mem_erase.2 ⟨hxu, hxD⟩),
             mem_insert_of_mem (mem_erase.2 ⟨hyu, hyD⟩)⟩, hadj⟩
      have hlt := Finset.card_lt_card hsub
      have hle := hD_max D' hD'_mem
      dsimp only [internalEdges] at hle
      omega
  refine ⟨D, hDc, hDdom, fun u => if h : u ∈ D then (hpriv u h).choose else u, ?_⟩
  intro u huD
  simp only [huD, ↓reduceDIte]
  exact (hpriv u huD).choose_spec

lemma two_mul_gamma_le_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * dominationNumber G ≤ Fintype.card V := by
  classical
  obtain ⟨D, hDc, _, p, hp⟩ := bollobas_cockayne G hnoiso
  have hinj : Set.InjOn p (D : Set V) := by
    intro u hu v hv heq
    by_contra hne
    exact (hp u hu).2.2 v hv (fun h => hne h.symm) (heq ▸ (hp v hv).2.1)
  have hdisj : Disjoint D (D.image p) := by
    rw [Finset.disjoint_left]
    intro x hxD hxP
    obtain ⟨u, huD, rfl⟩ := mem_image.1 hxP
    exact (hp u huD).1 hxD
  have hcard : (D ∪ D.image p).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, hDc] at hcard
  omega

lemma vizing_of_two_mul_gamma_eq_card {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (heq : 2 * dominationNumber G = Fintype.card V) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, _, p, hp⟩ := bollobas_cockayne G hnoiso
  have hinj : Set.InjOn p (D : Set V) := by
    intro u hu v hv heq'
    by_contra hne
    exact (hp u hu).2.2 v hv (fun h => hne h.symm) (heq' ▸ (hp v hv).2.1)
  have hdisj : Disjoint D (D.image p) := by
    rw [Finset.disjoint_left]
    intro x hxD hxP
    obtain ⟨u, huD, rfl⟩ := mem_image.1 hxP
    exact (hp u huD).1 hxD
  have huniv : D ∪ D.image p = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, hDc]
    omega
  -- Map D ≃ Fin (γ G)
  have heqD : Fintype.card {x : V // x ∈ D} = dominationNumber G := by
    rw [Fintype.card_coe, hDc]
  let e : {x : V // x ∈ D} ≃ Fin (dominationNumber G) := Fintype.equivFinOfCardEq heqD
  let c : V → Fin (dominationNumber G) := fun x =>
    if hx : x ∈ D then e ⟨x, hx⟩
    else
      have hxP : ∃ u ∈ D, p u = x := by
        have hmem : x ∈ D ∪ D.image p := huniv ▸ mem_univ x
        rcases mem_union.1 hmem with h | h
        · exact (hx h).elim
        · exact mem_image.1 h
      e ⟨hxP.choose, hxP.choose_spec.1⟩
  have hspec : ∀ x : V, ∃ (u : V) (hu : u ∈ D), c x = e ⟨u, hu⟩ ∧ (x = u ∨ x = p u) := fun x => by
    by_cases hx : x ∈ D
    · exact ⟨x, hx, by simp [c, hx], Or.inl rfl⟩
    · have hxP : ∃ u ∈ D, p u = x := by
        have hmem : x ∈ D ∪ D.image p := huniv ▸ mem_univ x
        rcases mem_union.1 hmem with h | h
        · exact (hx h).elim
        · exact mem_image.1 h
      refine ⟨hxP.choose, hxP.choose_spec.1, ?_, Or.inr hxP.choose_spec.2.symm⟩
      simp only [c, hx, ↓reduceDIte]
  refine bg_left G H c fun x y hxy hceq => ?_
  obtain ⟨ux, huxD, hcx, hx_eq⟩ := hspec x
  obtain ⟨uy, huyD, hcy, hy_eq⟩ := hspec y
  have huy_eq : ux = uy := congrArg Subtype.val (e.injective (hcx.symm.trans (hceq.trans hcy)))
  subst huy_eq
  rcases hx_eq with h1 | h1 <;> rcases hy_eq with h2 | h2
  · exact (hxy (h1.trans h2.symm)).elim
  · rw [h1, h2]; exact (hp ux huxD).2.1
  · rw [h1, h2]; exact (hp ux huxD).2.1.symm
  · exact (hxy (h1.trans h2.symm)).elim

/-- If γ(G) = 4 and some vertex v has |N[v]| + 3 ≥ |V|, then V \ N[v] is a 2-packing of size 3. -/
lemma exists_pack3_of_high_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : dominationNumber G = 4)
    (v : V) (hdeg : Fintype.card V ≤ (univ.filter (fun x => x = v ∨ G.Adj v x)).card + 3) :
    ∃ a : Fin 3 → V, Function.Injective a ∧
      ∀ i j : Fin 3, i ≠ j → ∀ x : V,
        ¬ ((x = a i ∨ G.Adj x (a i)) ∧ (x = a j ∨ G.Adj x (a j))) := by
  let Nv := univ.filter (fun x => x = v ∨ G.Adj v x)
  let R := univ \ Nv
  have hsum : R.card + Nv.card = Fintype.card V := by
    rw [← card_univ]; exact card_sdiff_add_card_eq_card (subset_univ Nv)
  have hdeg' : Fintype.card V ≤ Nv.card + 3 := hdeg
  have hRle : R.card ≤ 3 := by omega
  have hRge : 3 ≤ R.card := by
    by_contra hlt
    have hdom : IsDominatingSet G (↑(insert v R) : Set V) := fun x => by
      by_cases hx : x ∈ Nv
      · rcases (mem_filter.1 hx).2 with hxv | hadj
        · rw [hxv]; exact Or.inl (mem_coe.2 (mem_insert_self v R))
        · exact Or.inr ⟨v, mem_coe.2 (mem_insert_self v R), hadj.symm⟩
      · exact Or.inl (mem_coe.2 (mem_insert_of_mem (mem_sdiff.2 ⟨mem_univ x, hx⟩)))
    have hle := le_card G (insert v R) hdom
    have hvR : v ∉ R := fun h => (mem_sdiff.1 h).2 (mem_filter.2 ⟨mem_univ v, Or.inl rfl⟩)
    rw [card_insert_of_notMem hvR] at hle
    omega
  have hR3 : R.card = 3 := le_antisymm hRle hRge
  have heqR : Fintype.card {x : V // x ∈ R} = 3 := by rw [Fintype.card_coe, hR3]
  let e : Fin 3 ≃ {x : V // x ∈ R} := (Fintype.equivFinOfCardEq heqR).symm
  refine ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), ?_⟩
  intro i j hij x ⟨hxi, hxj⟩
  -- Pick the third index k ∈ Fin 3 \ {i, j}: {v, x, e k} dominates G, contradicting γ(G) = 4!
  have hk_ex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  obtain ⟨k, hki, hkj⟩ := hk_ex
  have hdom : IsDominatingSet G (↑({v, x, (e k).1} : Finset V) : Set V) := fun z => by
    by_cases hz : z ∈ Nv
    · rcases (mem_filter.1 hz).2 with hzv | hadj
      · rw [hzv]; exact Or.inl (by simp)
      · exact Or.inr ⟨v, by simp, hadj.symm⟩
    · have hzR : z ∈ R := mem_sdiff.2 ⟨mem_univ z, hz⟩
      let m : Fin 3 := e.symm ⟨z, hzR⟩
      have hmz : (e m).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzR⟩)
      have hm_cases : m = i ∨ m = j ∨ m = k := by
        have hall : ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by
          intro x; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all
        exact hall m
      rcases hm_cases with rfl | rfl | rfl
      · rw [← hmz]
        rcases hxi with h1 | h2
        · exact Or.inl (by simp [h1])
        · exact Or.inr ⟨x, by simp, h2.symm⟩
      · rw [← hmz]
        rcases hxj with h1 | h2
        · exact Or.inl (by simp [h1])
        · exact Or.inr ⟨x, by simp, h2.symm⟩
      · rw [← hmz]; exact Or.inl (by simp)
  have hle := le_card G {v, x, (e k).1} hdom
  have hc3 : ({v, x, (e k).1} : Finset V).card ≤ 3 := by
    calc ({v, x, (e k).1} : Finset V).card
        ≤ ({x, (e k).1} : Finset V).card + 1 := card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
      _ = 3 := rfl
  omega



/-! ### Part 5: V10, C4, Mask10, Graph10, Cert, g1, and Soundness -/

inductive V10 | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9
deriving DecidableEq

inductive C4 | c0 | c1 | c2 | c3
deriving DecidableEq

def V10.toFin : V10 → Fin 10
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4
  | .v5 => 5 | .v6 => 6 | .v7 => 7 | .v8 => 8 | .v9 => 9

def V10.ofFin : Fin 10 → V10
  | ⟨0, _⟩ => .v0 | ⟨1, _⟩ => .v1 | ⟨2, _⟩ => .v2 | ⟨3, _⟩ => .v3 | ⟨4, _⟩ => .v4
  | ⟨5, _⟩ => .v5 | ⟨6, _⟩ => .v6 | ⟨7, _⟩ => .v7 | ⟨8, _⟩ => .v8 | ⟨9, _⟩ => .v9

def V10.equivFin10 : V10 ≃ Fin 10 where
  toFun := V10.toFin
  invFun := V10.ofFin
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype V10 := Fintype.ofEquiv (Fin 10) V10.equivFin10.symm

def C4.toFin : C4 → Fin 4
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

def allV10 : List V10 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9]
def allV9 : List V10 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8]

lemma mem_allV10 (x : V10) : x ∈ allV10 := by cases x <;> simp [allV10]
lemma mem_allV9 (x : V10) (hx : x ≠ .v9) : x ∈ allV9 := by cases x <;> simp_all [allV9]

abbrev V9 := {x : V10 // x ≠ .v9}

lemma card_V10 : Fintype.card V10 = 10 := by
  rw [Fintype.card_congr V10.equivFin10, Fintype.card_fin]

lemma card_V9 : Fintype.card V9 = 9 := by decide

structure Mask10 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
deriving DecidableEq

def Mask10.get (m : Mask10) : V10 → Bool
  | .v0 => m.b0 | .v1 => m.b1 | .v2 => m.b2 | .v3 => m.b3 | .v4 => m.b4
  | .v5 => m.b5 | .v6 => m.b6 | .v7 => m.b7 | .v8 => m.b8 | .v9 => m.b9

def Mask10.set (m : Mask10) (i : V10) (v : Bool) : Mask10 :=
  match i with
  | .v0 => { m with b0 := v } | .v1 => { m with b1 := v }
  | .v2 => { m with b2 := v } | .v3 => { m with b3 := v }
  | .v4 => { m with b4 := v } | .v5 => { m with b5 := v }
  | .v6 => { m with b6 := v } | .v7 => { m with b7 := v }
  | .v8 => { m with b8 := v } | .v9 => { m with b9 := v }

def Mask10.or (a b : Mask10) : Mask10 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3, a.b4 || b.b4,
   a.b5 || b.b5, a.b6 || b.b6, a.b7 || b.b7, a.b8 || b.b8, a.b9 || b.b9⟩

def Mask10.orIsFull (a b : Mask10) : Bool :=
  (a.b0 || b.b0) && (a.b1 || b.b1) && (a.b2 || b.b2) && (a.b3 || b.b3) && (a.b4 || b.b4) &&
  (a.b5 || b.b5) && (a.b6 || b.b6) && (a.b7 || b.b7) && (a.b8 || b.b8) && (a.b9 || b.b9)

def Mask10.disjoint (a b : Mask10) : Bool :=
  !(a.b0 && b.b0) && !(a.b1 && b.b1) && !(a.b2 && b.b2) && !(a.b3 && b.b3) && !(a.b4 && b.b4) &&
  !(a.b5 && b.b5) && !(a.b6 && b.b6) && !(a.b7 && b.b7) && !(a.b8 && b.b8) && !(a.b9 && b.b9)

def Mask10.isFull (a : Mask10) : Bool :=
  a.b0 && a.b1 && a.b2 && a.b3 && a.b4 && a.b5 && a.b6 && a.b7 && a.b8 && a.b9

def b2n (b : Bool) : Nat := if b then 1 else 0

def Mask10.popcount (a : Mask10) : Nat :=
  b2n a.b0 + b2n a.b1 + b2n a.b2 + b2n a.b3 + b2n a.b4 +
  b2n a.b5 + b2n a.b6 + b2n a.b7 + b2n a.b8 + b2n a.b9

def Mask10.ofNat (k : Nat) : Mask10 :=
  ⟨k % 2 == 1, (k / 2) % 2 == 1, (k / 4) % 2 == 1, (k / 8) % 2 == 1, (k / 16) % 2 == 1,
   (k / 32) % 2 == 1, (k / 64) % 2 == 1, (k / 128) % 2 == 1, (k / 256) % 2 == 1, (k / 512) % 2 == 1⟩

lemma Mask10.get_set (m : Mask10) (i j : V10) (v : Bool) :
    (m.set i v).get j = if j = i then v else m.get j := by
  cases i <;> cases j <;> rfl

lemma Mask10.get_or (a b : Mask10) (i : V10) :
    (a.or b).get i = (a.get i || b.get i) := by
  cases i <;> rfl

lemma Mask10.isFull_iff (a : Mask10) : a.isFull = true ↔ ∀ i : V10, a.get i = true := by
  cases a; constructor
  · intro h i
    simp only [Mask10.isFull, Bool.and_eq_true] at h
    cases i <;> simp_all [Mask10.get]
  · intro h
    simp only [Mask10.isFull, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h .v0, h .v1⟩, h .v2⟩, h .v3⟩, h .v4⟩, h .v5⟩, h .v6⟩, h .v7⟩, h .v8⟩, h .v9⟩

lemma Mask10.orIsFull_iff (a b : Mask10) :
    a.orIsFull b = true ↔ ∀ i : V10, a.get i = true ∨ b.get i = true := by
  cases a; cases b; constructor
  · intro h i
    simp only [Mask10.orIsFull, Bool.and_eq_true, Bool.or_eq_true] at h
    cases i <;> simp_all [Mask10.get]
  · intro h
    simp only [Mask10.orIsFull, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h .v0, h .v1⟩, h .v2⟩, h .v3⟩, h .v4⟩, h .v5⟩, h .v6⟩, h .v7⟩, h .v8⟩, h .v9⟩

lemma Mask10.disjoint_iff (a b : Mask10) :
    a.disjoint b = true ↔ ∀ i : V10, ¬ (a.get i = true ∧ b.get i = true) := by
  constructor
  · intro h i ⟨h1, h2⟩
    cases a; cases b
    simp only [Mask10.disjoint, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases i <;> simp_all [Mask10.get]
  · intro h
    have hl : ∀ i : V10, a.get i = false ∨ b.get i = false := fun i => by
      cases ha : a.get i
      · exact Or.inl rfl
      · cases hb : b.get i
        · exact Or.inr rfl
        · exact (h i ⟨ha, hb⟩).elim
    have h0 := hl .v0; have h1 := hl .v1; have h2 := hl .v2; have h3 := hl .v3; have h4 := hl .v4
    have h5 := hl .v5; have h6 := hl .v6; have h7 := hl .v7; have h8 := hl .v8; have h9 := hl .v9
    cases a; cases b
    simp only [Mask10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [Mask10.disjoint, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

lemma univ_V10_eq : (Finset.univ : Finset V10) =
    {.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9} := by
  ext x; cases x <;> simp

lemma ite_eq_b2n (b : Bool) : (if b = true then 1 else 0) = b2n b := by cases b <;> rfl

lemma Mask10.popcount_eq_card (a : Mask10) :
    a.popcount = (Finset.univ.filter (fun i : V10 => a.get i = true)).card := by
  rw [Finset.card_filter, univ_V10_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, ite_eq_b2n]
  cases a
  simp only [Mask10.popcount, Mask10.get]
  ring

structure Graph10 where
  r0 : Mask10
  r1 : Mask10
  r2 : Mask10
  r3 : Mask10
  r4 : Mask10
  r5 : Mask10
  r6 : Mask10
  r7 : Mask10
  r8 : Mask10
  r9 : Mask10

def Graph10.row (g : Graph10) : V10 → Mask10
  | .v0 => g.r0 | .v1 => g.r1 | .v2 => g.r2 | .v3 => g.r3 | .v4 => g.r4
  | .v5 => g.r5 | .v6 => g.r6 | .v7 => g.r7 | .v8 => g.r8 | .v9 => g.r9

def Graph10.setRow (g : Graph10) (i : V10) (m : Mask10) : Graph10 :=
  match i with
  | .v0 => { g with r0 := m } | .v1 => { g with r1 := m }
  | .v2 => { g with r2 := m } | .v3 => { g with r3 := m }
  | .v4 => { g with r4 := m } | .v5 => { g with r5 := m }
  | .v6 => { g with r6 := m } | .v7 => { g with r7 := m }
  | .v8 => { g with r8 := m } | .v9 => { g with r9 := m }

def Graph10.setEdge (g : Graph10) (u v : V10) (val : Bool) : Graph10 :=
  let g1 := g.setRow u ((g.row u).set v val)
  g1.setRow v ((g1.row v).set u val)

lemma Graph10.row_setRow (g : Graph10) (i j : V10) (m : Mask10) :
    (g.setRow i m).row j = if j = i then m else g.row j := by
  cases i <;> cases j <;> rfl

lemma Graph10.get_setEdge (g : Graph10) (u v x y : V10) (val : Bool) :
    ((g.setEdge u v val).row x).get y =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then val else (g.row x).get y := by
  dsimp only [Graph10.setEdge]
  rw [Graph10.row_setRow]
  by_cases hxv : x = v
  · subst hxv
    rw [if_pos rfl, Mask10.get_set, Graph10.row_setRow]
    by_cases hyu : y = u
    · subst hyu; simp
    · rw [if_neg hyu]
      by_cases hvu : x = u
      · subst hvu; rw [if_pos rfl, Mask10.get_set]; simp [hyu]
      · rw [if_neg hvu]; simp [hvu, hyu]
  · rw [if_neg hxv, Graph10.row_setRow]
    by_cases hxu : x = u
    · subst hxu; rw [if_pos rfl, Mask10.get_set]
      by_cases hyv : y = v
      · subst hyv; simp
      · rw [if_neg hyv]; simp [hxv, hyv]
    · rw [if_neg hxu]; simp [hxu, hxv]

/-! ### Part 6: The unique 10-vertex graph g1 and its Vizing proof -/

def g1Adj (u v : V10) : Bool :=
  match u, v with
  | .v0, .v4 | .v4, .v0 | .v0, .v8 | .v8, .v0 | .v0, .v9 | .v9, .v0 => true
  | .v1, .v5 | .v5, .v1 | .v1, .v8 | .v8, .v1 | .v1, .v9 | .v9, .v1 => true
  | .v2, .v6 | .v6, .v2 | .v2, .v8 | .v8, .v2 | .v2, .v9 | .v9, .v2 => true
  | .v3, .v7 | .v7, .v3 => true
  | .v4, .v5 | .v5, .v4 | .v4, .v6 | .v6, .v4 | .v4, .v7 | .v7, .v4 => true
  | .v5, .v6 | .v6, .v5 => true
  | _, _ => false

def g1Graph : SimpleGraph V10 where
  Adj u v := g1Adj u v = true
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [g1Adj]⟩
  loopless := ⟨fun u h => by cases u <;> simp [g1Adj] at h⟩

instance : DecidableRel g1Graph.Adj := fun u v => inferInstanceAs (Decidable (g1Adj u v = true))

def g1Row : V10 → Mask10
  | .v0 => Mask10.ofNat (1+16+256+512)
  | .v1 => Mask10.ofNat (2+32+256+512)
  | .v2 => Mask10.ofNat (4+64+256+512)
  | .v3 => Mask10.ofNat (8+128)
  | .v4 => Mask10.ofNat (16+1+32+64+128)
  | .v5 => Mask10.ofNat (32+2+16+64)
  | .v6 => Mask10.ofNat (64+4+16+32)
  | .v7 => Mask10.ofNat (128+8+16)
  | .v8 => Mask10.ofNat (256+1+2+4)
  | .v9 => Mask10.ofNat (512+1+2+4)

lemma g1Row_iff (a x : V10) : (g1Row a).get x = true ↔ x = a ∨ g1Adj x a = true := by
  cases a <;> cases x <;> decide

def g1PairCrit (u v : V10) : Bool :=
  (u == v) || g1Adj u v ||
  let mu := (g1Row u).set v true
  let mv := (g1Row v).set u true
  allV10.any (fun b => allV10.any (fun c => ((mu.or (g1Row b)).orIsFull (g1Row c)) || ((mv.or (g1Row b)).orIsFull (g1Row c))))

lemma g1PairCrit_all : allV10.all (fun u => allV10.all (fun v => g1PairCrit u v)) = true := by decide

lemma g1_four_crit :
    ∀ u v : V10, u ≠ v → g1Adj u v = false →
      ∃ a b c : V10, ∀ x : V10,
        (x = a ∨ g1Adj x a = true ∨ (x = u ∧ a = v) ∨ (x = v ∧ a = u)) ∨
        (x = b ∨ g1Adj x b = true ∨ (x = u ∧ b = v) ∨ (x = v ∧ b = u)) ∨
        (x = c ∨ g1Adj x c = true ∨ (x = u ∧ c = v) ∨ (x = v ∧ c = u)) := by
  intro u v hne hf
  have h1 := List.all_eq_true.1 g1PairCrit_all u (mem_allV10 u)
  have h2 := List.all_eq_true.1 h1 v (mem_allV10 v)
  simp [g1PairCrit, hne, hf] at h2
  obtain ⟨b, _, c, _, hbc⟩ := h2
  rcases hbc with h | h
  · refine ⟨u, b, c, fun x => ?_⟩
    have hx := (Mask10.orIsFull_iff _ _).1 h x
    rw [Mask10.get_or, Bool.or_eq_true, Mask10.get_set] at hx
    rcases hx with (hu | hb) | hc
    · by_cases hxv : x = v
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hxv, rfl⟩)))
      · rw [if_neg hxv] at hu
        rcases (g1Row_iff u x).1 hu with rfl | had
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl had))
    · rcases (g1Row_iff b x).1 hb with rfl | had
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl had)))
    · rcases (g1Row_iff c x).1 hc with rfl | had
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl had)))
  · refine ⟨v, b, c, fun x => ?_⟩
    have hx := (Mask10.orIsFull_iff _ _).1 h x
    rw [Mask10.get_or, Bool.or_eq_true, Mask10.get_set] at hx
    rcases hx with (hv | hb) | hc
    · by_cases hxu : x = u
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hxu, rfl⟩)))
      · rw [if_neg hxu] at hv
        rcases (g1Row_iff v x).1 hv with rfl | had
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl had))
    · rcases (g1Row_iff b x).1 hb with rfl | had
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl had)))
    · rcases (g1Row_iff c x).1 hc with rfl | had
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl had)))

lemma g1_iso_of_subgraph {G : SimpleGraph V10} (hG4 : 4 ≤ dominationNumber G)
    (p : V10 → V10) (hp_inj : Function.Injective p)
    (hp_edge : ∀ u v : V10, g1Graph.Adj u v → G.Adj (p u) (p v)) :
    Nonempty (g1Graph ≃g G) := by
  have hp_bij : Function.Bijective p := Finite.injective_iff_bijective.1 hp_inj
  let e : V10 ≃ V10 := Equiv.ofBijective p hp_bij
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  refine ⟨fun hadj => ?_, hp_edge u v⟩
  by_contra hnot
  have hne : u ≠ v := fun h => G.loopless.irrefl (e u) (h ▸ hadj)
  have hf : g1Adj u v = false := by
    cases h : g1Adj u v
    · rfl
    · exact (hnot h).elim
  obtain ⟨a, b, c, hcov⟩ := g1_four_crit u v hne hf
  have hdom : IsDominatingSet G (↑({e a, e b, e c} : Finset V10) : Set V10) := fun z => by
    let x := e.symm z
    have hzx : e x = z := e.apply_symm_apply z
    rw [← hzx]
    have step : ∀ t : V10,
        (x = t ∨ g1Adj x t = true ∨ (x = u ∧ t = v) ∨ (x = v ∧ t = u)) →
        e x = e t ∨ G.Adj (e x) (e t) := by
      intro t ht
      rcases ht with rfl | hg | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (hp_edge x t hg)
      · exact Or.inr hadj
      · exact Or.inr hadj.symm
    rcases hcov x with h1 | h2 | h3
    · rcases step a h1 with heq | had
      · exact Or.inl (by simp [heq])
      · exact Or.inr ⟨e a, by simp, had⟩
    · rcases step b h2 with heq | had
      · exact Or.inl (by simp [heq])
      · exact Or.inr ⟨e b, by simp, had⟩
    · rcases step c h3 with heq | had
      · exact Or.inl (by simp [heq])
      · exact Or.inr ⟨e c, by simp, had⟩
  have hle := le_card G {e a, e b, e c} hdom
  have hc3 : ({e a, e b, e c} : Finset V10).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  omega

def g1Col (c : Fin 3) (x : V10) : Bool :=
  match c.1, x with
  | 0, .v0 | 0, .v8 => true
  | 1, .v1 | 1, .v2 | 1, .v9 => true
  | 2, .v5 | 2, .v6 => true
  | _, _ => false

def g1ExcOk (b0 b1 b2 b4 b5 b6 b8 b9 : Bool) : Bool :=
  let inS : V10 → Bool
    | .v0 => b0 | .v1 => b1 | .v2 => b2 | .v3 => false | .v4 => b4
    | .v5 => b5 | .v6 => b6 | .v7 => false | .v8 => b8 | .v9 => b9
  let cardS : Nat := b2n b0 + b2n b1 + b2n b2 + b2n b4 + b2n b5 + b2n b6 + b2n b8 + b2n b9
  let occ (c : Fin 3) : Bool := allV10.any fun x => inS x && g1Col c x
  let dom (x : V10) : Bool := inS x || allV10.any fun s => inS s && g1Adj x s
  let free (c : Fin 3) : Bool := !occ c && allV10.all fun x => !g1Col c x || dom x
  let cnt : Nat :=
    b2n (occ 0 || free 0) + b2n (occ 1 || free 1) + b2n (occ 2 || free 2)
  !(cnt > cardS) ||
    (b4 && !b0 && !b5 && !b6 && !b8 && !b9 && ((b1 && !b2) || (!b1 && b2)))

lemma g1_exceptional_decide :
    ∀ b0 b1 b2 b4 b5 b6 b8 b9 : Bool, g1ExcOk b0 b1 b2 b4 b5 b6 b8 b9 = true := by
  decide

lemma vizing_g1 {W : Type} [Fintype W] (H : SimpleGraph W) :
    4 * dominationNumber H ≤ dominationNumber (g1Graph □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (g1Graph □ H)
  rw [← hDc]
  let D1 : Finset (V10 × W) := D.filter (fun q => q.1 = .v3 ∨ q.1 = .v7)
  let D2 : Finset (V10 × W) := D.filter (fun q => ¬ (q.1 = .v3 ∨ q.1 = .v7))
  have hDsum : D1.card + D2.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (fun q => q.1 = .v3 ∨ q.1 = .v7)
  -- Step 1: γ(H) ≤ D1.card (from vertex .v3)
  have hD1 : dominationNumber H ≤ D1.card := by
    refine (le_card H (D1.image Prod.snd) fun w => ?_).trans card_image_le
    rcases hD (.v3, w) with h | ⟨⟨u, y⟩, huy, hadj⟩
    · exact Or.inl (mem_coe.2 (mem_image.2 ⟨(.v3, w), mem_filter.2 ⟨mem_coe.1 h, Or.inl rfl⟩, rfl⟩))
    · rcases boxProd_adj.1 hadj with ⟨h3u, rfl⟩ | ⟨hwy, rfl⟩
      · have hu7 : u = .v7 := by cases u <;> simp [g1Graph, g1Adj] at h3u; rfl
        exact Or.inl (mem_coe.2 (mem_image.2 ⟨(u, w), mem_filter.2 ⟨mem_coe.1 huy, Or.inr hu7⟩, rfl⟩))
      · exact Or.inr ⟨y, mem_coe.2 (mem_image.2 ⟨(.v3, y), mem_filter.2 ⟨mem_coe.1 huy, Or.inl rfl⟩, rfl⟩), hwy⟩
  -- Step 2: 3 * γ(H) ≤ D2.card via the 3-colour projection on G0 = V10 \ {.v3, .v7}
  let Sy (y : W) : Finset V10 := (D2.filter (fun q => q.2 = y)).image Prod.fst
  have hSy_card (y : W) : (Sy y).card ≤ (D2.filter (fun q => q.2 = y)).card := card_image_le
  have hSy_mem (x : V10) (y : W) : x ∈ Sy y ↔ (x, y) ∈ D ∧ x ≠ .v3 ∧ x ≠ .v7 := by
    simp only [Sy, D2, mem_image, mem_filter, not_or]
    constructor
    · rintro ⟨⟨x', y'⟩, ⟨⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(x, y), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩
  have hSy_domT (y : W) (x : V10) (hx : ∃ c : Fin 3, g1Col c x = true) :
      x ∈ Sy y ∨ (∃ s ∈ Sy y, g1Graph.Adj x s) ∨ (∃ y', H.Adj y y' ∧ x ∈ Sy y') := by
    have hx_ne : x ≠ .v3 ∧ x ≠ .v7 ∧ x ≠ .v4 := by
      rcases hx with ⟨c, hc⟩
      fin_cases c <;> cases x <;> simp [g1Col] at hc <;> decide
    rcases hD (x, y) with h | ⟨⟨u, y'⟩, huy, hadj⟩
    · exact Or.inl ((hSy_mem x y).2 ⟨mem_coe.1 h, hx_ne.1, hx_ne.2.1⟩)
    · rcases boxProd_adj.1 hadj with ⟨hxu, rfl⟩ | ⟨hyy', rfl⟩
      · have hu_ne : u ≠ .v3 ∧ u ≠ .v7 := by
          cases x <;> cases u <;> simp [g1Graph, g1Adj] at hxu <;> simp_all
        exact Or.inr (Or.inl ⟨u, (hSy_mem u y).2 ⟨mem_coe.1 huy, hu_ne⟩, hxu⟩)
      · exact Or.inr (Or.inr ⟨y', hyy', (hSy_mem x y').2 ⟨mem_coe.1 huy, hx_ne.1, hx_ne.2.1⟩⟩)
  let O (y : W) : Finset (Fin 3) := univ.filter (fun c => ∃ x ∈ Sy y, g1Col c x = true)
  let U (y : W) : Finset (Fin 3) := univ.filter (fun c => c ∉ O y ∧ ∀ y', H.Adj y y' → c ∉ O y')
  -- Every c ∈ U y is horizontally dominated by Sy y
  have hU_free (y : W) (c : Fin 3) (hcU : c ∈ U y) (x : V10) (hxc : g1Col c x = true) :
      x ∈ Sy y ∨ ∃ s ∈ Sy y, g1Graph.Adj x s := by
    rcases hSy_domT y x ⟨c, hxc⟩ with h | h | ⟨y', hyy', hxy'⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      exact (mem_filter.1 hcU).2.2 y' hyy' (mem_filter.2 ⟨mem_univ c, ⟨x, hxy', hxc⟩⟩)
  let Def : Finset W := univ.filter (fun y => (Sy y).card < (O y ∪ U y).card)
  -- Characterize every y ∈ Def using g1_exceptional_decide!
  have hDef_char (y : W) (hy : y ∈ Def) :
      .v4 ∈ Sy y ∧ .v0 ∉ Sy y ∧ .v5 ∉ Sy y ∧ .v6 ∉ Sy y ∧ .v8 ∉ Sy y ∧ .v9 ∉ Sy y ∧
      ((.v1 ∈ Sy y ∧ .v2 ∉ Sy y) ∨ (.v1 ∉ Sy y ∧ .v2 ∈ Sy y)) ∧
      (Sy y).card = 2 ∧ O y = {1} ∧ U y = {0, 2} := by
    have hlt : (Sy y).card < (O y ∪ U y).card := (mem_filter.1 hy).2
    let b0 := decide (.v0 ∈ Sy y); let b1 := decide (.v1 ∈ Sy y); let b2 := decide (.v2 ∈ Sy y)
    let b4 := decide (.v4 ∈ Sy y); let b5 := decide (.v5 ∈ Sy y); let b6 := decide (.v6 ∈ Sy y)
    let b8 := decide (.v8 ∈ Sy y); let b9 := decide (.v9 ∈ Sy y)
    have hchk := g1_exceptional_decide b0 b1 b2 b4 b5 b6 b8 b9
    -- Connect Sy y membership with inS
    have h3 : .v3 ∉ Sy y := fun h => ((hSy_mem .v3 y).1 h).2.1 rfl
    have h7 : .v7 ∉ Sy y := fun h => ((hSy_mem .v7 y).1 h).2.2 rfl
    let inS : V10 → Bool
      | .v0 => b0 | .v1 => b1 | .v2 => b2 | .v3 => false | .v4 => b4
      | .v5 => b5 | .v6 => b6 | .v7 => false | .v8 => b8 | .v9 => b9
    have hinS : ∀ x : V10, inS x = true ↔ x ∈ Sy y := fun x => by
      cases x <;> simp [inS, b0, b1, b2, b4, b5, b6, b8, b9, h3, h7]
    have hcardS : (Sy y).card = b2n b0 + b2n b1 + b2n b2 + b2n b4 + b2n b5 + b2n b6 + b2n b8 + b2n b9 := by
      have h1 : Sy y = univ.filter (fun x : V10 => inS x = true) := by
        ext x; simp [hinS]
      rw [h1, Finset.card_filter, univ_V10_eq]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, ite_eq_b2n, inS]
      have hf0 : b2n false = 0 := rfl
      rw [hf0]; ring
    let occ (c : Fin 3) : Bool := allV10.any fun x => inS x && g1Col c x
    let dom (x : V10) : Bool := inS x || allV10.any fun s => inS s && g1Adj x s
    let free (c : Fin 3) : Bool := !occ c && allV10.all fun x => !g1Col c x || dom x
    have hocc : ∀ c : Fin 3, occ c = true ↔ c ∈ O y := fun c => by
      simp only [occ, List.any_eq_true, Bool.and_eq_true, O, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, _, h1, h2⟩; exact ⟨x, (hinS x).1 h1, h2⟩
      · rintro ⟨x, h1, h2⟩; exact ⟨x, mem_allV10 x, (hinS x).2 h1, h2⟩
    have hfree_of_U : ∀ c : Fin 3, c ∈ U y → free c = true := fun c hcU => by
      simp only [free, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true]
      refine ⟨?_, fun x _ => ?_⟩
      · cases h : occ c
        · rfl
        · exact ((mem_filter.1 hcU).2.1 ((hocc c).1 h)).elim
      · cases hxc : g1Col c x
        · exact Or.inl rfl
        · right
          simp only [dom, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
          rcases hU_free y c hcU x hxc with hxS | ⟨s, hsS, hxs⟩
          · exact Or.inl ((hinS x).2 hxS)
          · exact Or.inr ⟨s, mem_allV10 s, (hinS s).2 hsS, hxs⟩
    have hOU_le : (O y ∪ U y).card ≤
        b2n (occ 0 || free 0) + b2n (occ 1 || free 1) + b2n (occ 2 || free 2) := by
      have hsub : O y ∪ U y ⊆ univ.filter (fun c : Fin 3 => (occ c || free c) = true) := by
        intro c hc
        refine mem_filter.2 ⟨mem_univ c, ?_⟩
        rw [Bool.or_eq_true]
        rcases mem_union.1 hc with h1 | h2
        · exact Or.inl ((hocc c).2 h1)
        · exact Or.inr (hfree_of_U c h2)
      refine (card_le_card hsub).trans ?_
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [ite_eq_b2n]
      exact le_rfl
    have hgt : b2n (occ 0 || free 0) + b2n (occ 1 || free 1) + b2n (occ 2 || free 2) >
        b2n b0 + b2n b1 + b2n b2 + b2n b4 + b2n b5 + b2n b6 + b2n b8 + b2n b9 := by omega
    dsimp only [g1ExcOk] at hchk
    change (!(b2n (occ 0 || free 0) + b2n (occ 1 || free 1) + b2n (occ 2 || free 2) >
        b2n b0 + b2n b1 + b2n b2 + b2n b4 + b2n b5 + b2n b6 + b2n b8 + b2n b9) ||
      (b4 && !b0 && !b5 && !b6 && !b8 && !b9 && ((b1 && !b2) || (!b1 && b2)))) = true at hchk
    simp only [hgt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hb4, hb0⟩, hb5⟩, hb6⟩, hb8⟩, hb9⟩, hb12⟩ := hchk
    have hv4 : .v4 ∈ Sy y := of_decide_eq_true hb4
    have hv0 : .v0 ∉ Sy y := of_decide_eq_false hb0
    have hv5 : .v5 ∉ Sy y := of_decide_eq_false hb5
    have hv6 : .v6 ∉ Sy y := of_decide_eq_false hb6
    have hv8 : .v8 ∉ Sy y := of_decide_eq_false hb8
    have hv9 : .v9 ∉ Sy y := of_decide_eq_false hb9
    have hv12 : (.v1 ∈ Sy y ∧ .v2 ∉ Sy y) ∨ (.v1 ∉ Sy y ∧ .v2 ∈ Sy y) := by
      rcases hb12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨of_decide_eq_true h1, of_decide_eq_false h2⟩
      · exact Or.inr ⟨of_decide_eq_false h1, of_decide_eq_true h2⟩
    have hcard2 : (Sy y).card = 2 := by
      rw [hcardS, hb0, hb4, hb5, hb6, hb8, hb9]
      rcases hb12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
    have hOy : O y = {1} := by
      ext c
      simp only [O, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨x, hxS, hxc⟩
        fin_cases c <;> cases x <;> simp [g1Col] at hxc <;> simp_all
      · rintro rfl
        rcases hv12 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨.v1, h1, rfl⟩
        · exact ⟨.v2, h2, rfl⟩
    have hUy : U y = {0, 2} := by
      have hcard3 : (O y ∪ U y).card = 3 := by
        have hle3 : (O y ∪ U y).card ≤ 3 := by
          have := card_le_univ (O y ∪ U y); simpa [Fintype.card_fin] using this
        omega
      have hunivOU : O y ∪ U y = Finset.univ :=
        eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard3)
      have hdisj : Disjoint (O y) (U y) := by
        rw [Finset.disjoint_left]; intro c hcO hcU; exact (mem_filter.1 hcU).2.1 hcO
      ext c
      have hmem : c ∈ O y ∪ U y := hunivOU ▸ mem_univ c
      rw [hOy] at hmem hdisj
      fin_cases c
      · simp only [mem_union, mem_singleton, mem_insert] at hmem ⊢
        rcases hmem with h | h
        · exfalso; exact (by decide : (0 : Fin 3) ≠ 1) h
        · exact ⟨fun _ => Or.inl rfl, fun _ => h⟩
      · simp only [mem_insert, mem_singleton]
        constructor
        · intro hcU; exact (Finset.disjoint_left.1 hdisj (mem_singleton_self 1) hcU).elim
        · rintro (h | h) <;> exact absurd h (by decide)
      · simp only [mem_union, mem_singleton, mem_insert] at hmem ⊢
        rcases hmem with h | h
        · exfalso; exact (by decide : (2 : Fin 3) ≠ 1) h
        · exact ⟨fun _ => Or.inr rfl, fun _ => h⟩
    exact ⟨hv4, hv0, hv5, hv6, hv8, hv9, hv12, hcard2, hOy, hUy⟩
  -- Every y ∈ Def has a neighbor y' with 1 ∈ O y' (needed to vertically dominate .v2 or .v1!)
  have hDef_nbr1 (y : W) (hy : y ∈ Def) : ∃ y', H.Adj y y' ∧ (1 : Fin 3) ∈ O y' := by
    obtain ⟨hv4, hv0, hv5, hv6, hv8, hv9, hv12, _, _, _⟩ := hDef_char y hy
    have h3 : .v3 ∉ Sy y := fun h => ((hSy_mem .v3 y).1 h).2.1 rfl
    have h7 : .v7 ∉ Sy y := fun h => ((hSy_mem .v7 y).1 h).2.2 rfl
    rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · rcases hSy_domT y .v2 ⟨1, rfl⟩ with h | ⟨s, hsS, hadj⟩ | ⟨y', hyy', h2y'⟩
      · exact (hv2 h).elim
      · exfalso; cases s <;> simp [g1Graph, g1Adj] at hadj <;> simp_all
      · exact ⟨y', hyy', mem_filter.2 ⟨mem_univ 1, ⟨.v2, h2y', rfl⟩⟩⟩
    · rcases hSy_domT y .v1 ⟨1, rfl⟩ with h | ⟨s, hsS, hadj⟩ | ⟨y', hyy', h1y'⟩
      · exact (hv1 h).elim
      · exfalso; cases s <;> simp [g1Graph, g1Adj] at hadj <;> simp_all
      · exact ⟨y', hyy', mem_filter.2 ⟨mem_univ 1, ⟨.v1, h1y', rfl⟩⟩⟩
  let Def2 : Finset W := Def.filter (fun y => ∃ y' ∈ Def, H.Adj y y')
  obtain ⟨I, hIDef2, hI_ind, hI_max⟩ := exists_maximal_indep H Def2
  let C (y : W) : Finset (Fin 3) :=
    if y ∈ Def then
      if y ∈ Def2 then
        if y ∈ I then {0, 1} else {1, 2}
      else {0, 2}
    else O y ∪ U y
  have hC_card (y : W) : (C y).card ≤ (D2.filter (fun q => q.2 = y)).card := by
    refine le_trans ?_ (hSy_card y)
    dsimp only [C]
    split_ifs with hyD hyD2 hyI
    · have h2 := (hDef_char y hyD).2.2.2.2.2.2.2.1
      rw [h2]; exact card_le_two
    · have h2 := (hDef_char y hyD).2.2.2.2.2.2.2.1
      rw [h2]; exact card_le_two
    · have h2 := (hDef_char y hyD).2.2.2.2.2.2.2.1
      rw [h2]; exact card_le_two
    · simp only [Def, mem_filter, mem_univ, true_and, not_lt] at hyD
      exact hyD
  have hC_cov (w : W) (c : Fin 3) : c ∈ C w ∨ ∃ y', H.Adj w y' ∧ c ∈ C y' := by
    by_cases hwD : w ∈ Def
    · by_cases hwD2 : w ∈ Def2
      · by_cases hwI : w ∈ I
        · fin_cases c
          · exact Or.inl (by dsimp only [C]; rw [if_pos hwD, if_pos hwD2, if_pos hwI]; exact mem_insert_self _ _)
          · exact Or.inl (by dsimp only [C]; rw [if_pos hwD, if_pos hwD2, if_pos hwI]; exact mem_insert_of_mem (mem_singleton_self _))
          · obtain ⟨y', hy'D, hwy'⟩ := (mem_filter.1 hwD2).2
            have hy'D2 : y' ∈ Def2 := mem_filter.2 ⟨hy'D, ⟨w, hwD, hwy'.symm⟩⟩
            have hy'NI : y' ∉ I := fun h => hI_ind w hwI y' h hwy'
            exact Or.inr ⟨y', hwy', by dsimp only [C]; rw [if_pos hy'D, if_pos hy'D2, if_neg hy'NI]; exact mem_insert_of_mem (mem_singleton_self _)⟩
        · fin_cases c
          · rcases hI_max w hwD2 with h | ⟨y', hy'I, hwy'⟩
            · exact (hwI h).elim
            · have hy'D2 : y' ∈ Def2 := hIDef2 hy'I
              have hy'D : y' ∈ Def := (mem_filter.1 hy'D2).1
              exact Or.inr ⟨y', hwy', by dsimp only [C]; rw [if_pos hy'D, if_pos hy'D2, if_pos hy'I]; exact mem_insert_self _ _⟩
          · exact Or.inl (by dsimp only [C]; rw [if_pos hwD, if_pos hwD2, if_neg hwI]; exact mem_insert_self _ _)
          · exact Or.inl (by dsimp only [C]; rw [if_pos hwD, if_pos hwD2, if_neg hwI]; exact mem_insert_of_mem (mem_singleton_self _))
      · -- w ∈ Def \ Def2 (isolated deficient vertex!)
        fin_cases c
        · exact Or.inl (by dsimp only [C]; rw [if_pos hwD, if_neg hwD2]; exact mem_insert_self _ _)
        · obtain ⟨y', hwy', h1y'⟩ := hDef_nbr1 w hwD
          have hy'ND : y' ∉ Def := fun hy'D => hwD2 (mem_filter.2 ⟨hwD, ⟨y', hy'D, hwy'⟩⟩)
          exact Or.inr ⟨y', hwy', by dsimp only [C]; rw [if_neg hy'ND]; exact mem_union_left _ h1y'⟩
        · exact Or.inl (by dsimp only [C]; rw [if_pos hwD, if_neg hwD2]; exact mem_insert_of_mem (mem_singleton_self _))
    · -- w ∉ Def
      by_cases hcOU : c ∈ O w ∪ U w
      · exact Or.inl (by dsimp only [C]; rw [if_neg hwD]; exact hcOU)
      · have hcNO : c ∉ O w := fun h => hcOU (mem_union_left _ h)
        have hcNU : c ∉ U w := fun h => hcOU (mem_union_right _ h)
        simp only [U, mem_filter, mem_univ, true_and, hcNO, not_false_eq_true, true_and,
          not_forall, not_not] at hcNU
        obtain ⟨y0, hwy0, hcOy0⟩ := hcNU
        fin_cases c
        · have hy0ND : y0 ∉ Def := fun h => by
            have hO := (hDef_char y0 h).2.2.2.2.2.2.2.2.1
            rw [hO] at hcOy0; exact absurd (mem_singleton.1 hcOy0) (by decide)
          exact Or.inr ⟨y0, hwy0, by dsimp only [C]; rw [if_neg hy0ND]; exact mem_union_left _ hcOy0⟩
        · -- c = 1: by contradiction suppose no neighbor y' of w has 1 ∈ C y'
          right
          by_contra hno1
          push Not at hno1
          have hy0D : y0 ∈ Def := by
            by_contra hy0ND
            exact hno1 y0 hwy0 (by dsimp only [C]; rw [if_neg hy0ND]; exact mem_union_left _ hcOy0)
          -- y0 ∈ Def -> 0 ∈ U y0 -> 0 ∉ O w -> .v0 ∉ Sy w
          have h0Uy0 : (0 : Fin 3) ∈ U y0 := by
            rw [(hDef_char y0 hy0D).2.2.2.2.2.2.2.2.2]; exact mem_insert_self _ _
          have h0NOw : (0 : Fin 3) ∉ O w := (mem_filter.1 h0Uy0).2.2 w hwy0.symm
          have hv0 : .v0 ∉ Sy w := fun h => h0NOw (mem_filter.2 ⟨mem_univ 0, ⟨.v0, h, rfl⟩⟩)
          have hv1 : .v1 ∉ Sy w := fun h => hcNO (mem_filter.2 ⟨mem_univ 1, ⟨.v1, h, rfl⟩⟩)
          have hv2 : .v2 ∉ Sy w := fun h => hcNO (mem_filter.2 ⟨mem_univ 1, ⟨.v2, h, rfl⟩⟩)
          have hv9 : .v9 ∉ Sy w := fun h => hcNO (mem_filter.2 ⟨mem_univ 1, ⟨.v9, h, rfl⟩⟩)
          -- (.v9, w) cannot be dominated horizontally at w!
          rcases hSy_domT w .v9 ⟨1, rfl⟩ with h | ⟨s, hsS, hadj⟩ | ⟨y'', hwy'', h9y''⟩
          · exact hv9 h
          · cases s <;> simp only [g1Graph, g1Adj] at hadj
            · exact hv0 hsS
            · exact hv1 hsS
            · exact hv2 hsS
            all_goals cases hadj
          · have h1Oy'' : (1 : Fin 3) ∈ O y'' := mem_filter.2 ⟨mem_univ 1, ⟨.v9, h9y'', rfl⟩⟩
            have hy''D : y'' ∈ Def := by
              by_contra hy''ND
              exact hno1 y'' hwy'' (by dsimp only [C]; rw [if_neg hy''ND]; exact mem_union_left _ h1Oy'')
            exact (hDef_char y'' hy''D).2.2.2.2.2.1 h9y''
        · have hy0ND : y0 ∉ Def := fun h => by
            have hO := (hDef_char y0 h).2.2.2.2.2.2.2.2.1
            rw [hO] at hcOy0; exact absurd (mem_singleton.1 hcOy0) (by decide)
          exact Or.inr ⟨y0, hwy0, by dsimp only [C]; rw [if_neg hy0ND]; exact mem_union_left _ hcOy0⟩
  have hD2 : 3 * dominationNumber H ≤ D2.card := by
    have h1 := k_mul_le_of_colouring H 3 (fun y => (D2.filter (fun q => q.2 = y)).card) C hC_card hC_cov
    have h2 : ∑ y : W, (D2.filter (fun q => q.2 = y)).card = D2.card :=
      (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).symm
    omega
  omega



/-! ### Part 7: Certificate Checker & Soundness for n = 9 and n = 10 -/

inductive Cert where
  | B (u v : V10) (yes no : Cert)
  | M (u : V10)
  | D (a b c : V10)
  | P (a b c : V10)
  | C (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : C4)
  | S (m : Nat)
  | G (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : V10)
  | F (u v : V10)

def checkCritDir10 (maxe : Graph10) (u v : V10) : Bool :=
  let mu := (maxe.row u).set v true
  let chk (m2 : Mask10) (k : Nat) : Bool :=
    !m2.isFull &&
    (k > 0 || !m2.orIsFull maxe.r0) && (k > 1 || !m2.orIsFull maxe.r1) &&
    (k > 2 || !m2.orIsFull maxe.r2) && (k > 3 || !m2.orIsFull maxe.r3) &&
    (k > 4 || !m2.orIsFull maxe.r4) && (k > 5 || !m2.orIsFull maxe.r5) &&
    (k > 6 || !m2.orIsFull maxe.r6) && (k > 7 || !m2.orIsFull maxe.r7) &&
    (k > 8 || !m2.orIsFull maxe.r8) && !m2.orIsFull maxe.r9
  chk (mu.or maxe.r0) 1 && chk (mu.or maxe.r1) 2 && chk (mu.or maxe.r2) 3 &&
  chk (mu.or maxe.r3) 4 && chk (mu.or maxe.r4) 5 && chk (mu.or maxe.r5) 6 &&
  chk (mu.or maxe.r6) 7 && chk (mu.or maxe.r7) 8 && chk (mu.or maxe.r8) 9 &&
  !(mu.or maxe.r9).isFull

def checkCritDir9 (maxe : Graph10) (u v : V10) : Bool :=
  let mu := ((maxe.row u).set v true).set .v9 true
  let chk (m2 : Mask10) (k : Nat) : Bool :=
    !m2.isFull &&
    (k > 0 || !m2.orIsFull maxe.r0) && (k > 1 || !m2.orIsFull maxe.r1) &&
    (k > 2 || !m2.orIsFull maxe.r2) && (k > 3 || !m2.orIsFull maxe.r3) &&
    (k > 4 || !m2.orIsFull maxe.r4) && (k > 5 || !m2.orIsFull maxe.r5) &&
    (k > 6 || !m2.orIsFull maxe.r6) && (k > 7 || !m2.orIsFull maxe.r7) &&
    !m2.orIsFull maxe.r8
  chk (mu.or maxe.r0) 1 && chk (mu.or maxe.r1) 2 && chk (mu.or maxe.r2) 3 &&
  chk (mu.or maxe.r3) 4 && chk (mu.or maxe.r4) 5 && chk (mu.or maxe.r5) 6 &&
  chk (mu.or maxe.r6) 7 && chk (mu.or maxe.r7) 8 && !(mu.or maxe.r8).isFull

def colAt (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : C4) : V10 → C4
  | .v0 => f0 | .v1 => f1 | .v2 => f2 | .v3 => f3 | .v4 => f4
  | .v5 => f5 | .v6 => f6 | .v7 => f7 | .v8 => f8 | .v9 => f9

def permAt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : V10) : V10 → V10
  | .v0 => p0 | .v1 => p1 | .v2 => p2 | .v3 => p3 | .v4 => p4
  | .v5 => p5 | .v6 => p6 | .v7 => p7 | .v8 => p8 | .v9 => p9

def checkClique (vs : List V10) (pos : Graph10) (f : V10 → C4) : Bool :=
  vs.all fun u => vs.all fun v => (u == v) || (f u != f v) || (pos.row u).get v

def checkDisc (vs : List V10) (maxe : Graph10) (m : Mask10) : Bool :=
  (vs.any fun u => m.get u) && (vs.any fun u => !m.get u) &&
  vs.all fun u => if m.get u then vs.all fun v => m.get v || !(maxe.row u).get v else true

def checkG1 (pos : Graph10) (p : V10 → V10) : Bool :=
  (allV10.all fun u => allV10.all fun v => (u == v) || (p u != p v)) &&
  (pos.row (p .v0)).get (p .v4) && (pos.row (p .v0)).get (p .v8) && (pos.row (p .v0)).get (p .v9) &&
  (pos.row (p .v1)).get (p .v5) && (pos.row (p .v1)).get (p .v8) && (pos.row (p .v1)).get (p .v9) &&
  (pos.row (p .v2)).get (p .v6) && (pos.row (p .v2)).get (p .v8) && (pos.row (p .v2)).get (p .v9) &&
  (pos.row (p .v3)).get (p .v7) && (pos.row (p .v4)).get (p .v5) && (pos.row (p .v4)).get (p .v6) &&
  (pos.row (p .v4)).get (p .v7) && (pos.row (p .v5)).get (p .v6)

def checkCert10 (pos maxe : Graph10) : Cert → Bool
  | .B u v yes no =>
      checkCert10 (pos.setEdge u v true) maxe yes &&
      checkCert10 pos (maxe.setEdge u v false) no
  | .M u => (pos.row u).popcount > 6
  | .D a b c => ((pos.row a).or (pos.row b)).orIsFull (pos.row c)
  | .P a b c =>
      (a != b) && (a != c) && (b != c) &&
      (maxe.row a).disjoint (maxe.row b) &&
      (maxe.row a).disjoint (maxe.row c) &&
      (maxe.row b).disjoint (maxe.row c)
  | .C f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 =>
      checkClique allV10 pos (colAt f0 f1 f2 f3 f4 f5 f6 f7 f8 f9)
  | .S m => checkDisc allV10 maxe (Mask10.ofNat m)
  | .G p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 =>
      checkG1 pos (permAt p0 p1 p2 p3 p4 p5 p6 p7 p8 p9)
  | .F u v =>
      (u != v) && !(maxe.row u).get v &&
      checkCritDir10 maxe u v && checkCritDir10 maxe v u

def checkCert9 (pos maxe : Graph10) : Cert → Bool
  | .B u v yes no =>
      (u != .v9) && (v != .v9) &&
      checkCert9 (pos.setEdge u v true) maxe yes &&
      checkCert9 pos (maxe.setEdge u v false) no
  | .M u => (u != .v9) && (pos.row u).popcount > 6
  | .D a b c => (a != .v9) && (b != .v9) && (c != .v9) && ((pos.row a).or (pos.row b)).orIsFull (pos.row c)
  | .P a b c =>
      (a != .v9) && (b != .v9) && (c != .v9) &&
      (a != b) && (a != c) && (b != c) &&
      (maxe.row a).disjoint (maxe.row b) &&
      (maxe.row a).disjoint (maxe.row c) &&
      (maxe.row b).disjoint (maxe.row c)
  | .C f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 =>
      checkClique allV9 pos (colAt f0 f1 f2 f3 f4 f5 f6 f7 f8 f9)
  | .S m => checkDisc allV9 maxe (Mask10.ofNat m)
  | .G _ _ _ _ _ _ _ _ _ _ => false
  | .F u v =>
      (u != .v9) && (v != .v9) && (u != v) && !(maxe.row u).get v &&
      checkCritDir9 maxe u v && checkCritDir9 maxe v u

lemma checkCritDir10_sound (maxe : Graph10) (u v a b : V10)
    (h : checkCritDir10 maxe u v = true)
    (hcov : ∀ x : V10, x ≠ v →
      (maxe.row u).get x = true ∨ (maxe.row a).get x = true ∨ (maxe.row b).get x = true) :
    False := by
  let mu := (maxe.row u).set v true
  have hall : ∀ a' b' : V10, a'.toFin.1 ≤ b'.toFin.1 →
      (∀ x : V10, mu.get x = true ∨ (maxe.row a').get x = true ∨ (maxe.row b').get x = true) →
      False := by
    intro a' b' hle hcov'
    have hfull : ((mu.or (maxe.row a')).orIsFull (maxe.row b')) = true := by
      rw [Mask10.orIsFull_iff]
      intro x
      rw [Mask10.get_or, Bool.or_eq_true]
      rcases hcov' x with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hfull_eq : a' = b' → (mu.or (maxe.row a')).isFull = true := by
      rintro rfl
      rw [Mask10.isFull_iff]
      intro x
      rw [Mask10.get_or, Bool.or_eq_true]
      rcases hcov' x with h1 | h2 | h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inr h2
    simp only [checkCritDir10, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    have step (m2 : Mask10) (k : Nat) (hm :
        ((((((((((m2.isFull = false ∧ (k > 0 ∨ m2.orIsFull maxe.r0 = false)) ∧
          (k > 1 ∨ m2.orIsFull maxe.r1 = false)) ∧ (k > 2 ∨ m2.orIsFull maxe.r2 = false)) ∧
          (k > 3 ∨ m2.orIsFull maxe.r3 = false)) ∧ (k > 4 ∨ m2.orIsFull maxe.r4 = false)) ∧
          (k > 5 ∨ m2.orIsFull maxe.r5 = false)) ∧ (k > 6 ∨ m2.orIsFull maxe.r6 = false)) ∧
          (k > 7 ∨ m2.orIsFull maxe.r7 = false)) ∧ (k > 8 ∨ m2.orIsFull maxe.r8 = false)) ∧
          m2.orIsFull maxe.r9 = false))
        (hkl : k ≤ b'.toFin.1) (hf : m2.orIsFull (maxe.row b') = true) : False := by
      rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩
      cases b' <;> simp only [V10.toFin, Graph10.row] at hkl hf
      · rcases c0 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c1 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c2 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c3 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c4 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c5 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c6 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c7 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c8 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rw [c9] at hf; cases hf
    by_cases hab : a' = b'
    · have hf := hfull_eq hab
      cases a' <;> simp only [Graph10.row] at hf
      · rw [h0.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h1.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h2.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h3.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h4.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h5.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h6.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h7.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h8.1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h9] at hf; cases hf
    · have hlt : a'.toFin.1 < b'.toFin.1 := by
        have hne : a'.toFin.1 ≠ b'.toFin.1 := fun heq => hab (V10.equivFin10.injective (Fin.ext heq))
        omega
      cases a'
      · exact step _ 1 h0 (by change 0 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 2 h1 (by change 1 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 3 h2 (by change 2 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 4 h3 (by change 3 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 5 h4 (by change 4 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 6 h5 (by change 5 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 7 h6 (by change 6 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 8 h7 (by change 7 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 9 h8 (by change 8 < b'.toFin.1 at hlt; omega) hfull
      · change 9 < b'.toFin.1 at hlt; have := b'.toFin.isLt; omega
  have hcov_mu : ∀ x : V10, mu.get x = true ∨ (maxe.row a).get x = true ∨ (maxe.row b).get x = true := by
    intro x
    by_cases hxv : x = v
    · exact Or.inl (by simp [mu, Mask10.get_set, hxv])
    · rcases hcov x hxv with h1 | h2 | h3
      · exact Or.inl (by simp [mu, Mask10.get_set, hxv, h1])
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
  by_cases hle : a.toFin.1 ≤ b.toFin.1
  · exact hall a b hle hcov_mu
  · exact hall b a (by omega) (fun x => by rcases hcov_mu x with h1 | h2 | h3 <;> tauto)

lemma checkCritDir9_sound (maxe : Graph10) (u v a b : V10)
    (ha9 : a ≠ .v9) (hb9 : b ≠ .v9)
    (h : checkCritDir9 maxe u v = true)
    (hcov : ∀ x : V10, x ≠ .v9 → x ≠ v →
      (maxe.row u).get x = true ∨ (maxe.row a).get x = true ∨ (maxe.row b).get x = true) :
    False := by
  let mu := ((maxe.row u).set v true).set .v9 true
  have hall : ∀ a' b' : V10, a' ≠ .v9 → b' ≠ .v9 → a'.toFin.1 ≤ b'.toFin.1 →
      (∀ x : V10, mu.get x = true ∨ (maxe.row a').get x = true ∨ (maxe.row b').get x = true) →
      False := by
    intro a' b' ha' hb' hle hcov'
    have hfull : ((mu.or (maxe.row a')).orIsFull (maxe.row b')) = true := by
      rw [Mask10.orIsFull_iff]
      intro x; rw [Mask10.get_or, Bool.or_eq_true]
      rcases hcov' x with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hfull_eq : a' = b' → (mu.or (maxe.row a')).isFull = true := by
      rintro rfl; rw [Mask10.isFull_iff]; intro x; rw [Mask10.get_or, Bool.or_eq_true]
      rcases hcov' x with h1 | h2 | h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inr h2
    simp only [checkCritDir9, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    have step (m2 : Mask10) (k : Nat) (hm :
        (((((((((m2.isFull = false ∧ (k > 0 ∨ m2.orIsFull maxe.r0 = false)) ∧
          (k > 1 ∨ m2.orIsFull maxe.r1 = false)) ∧ (k > 2 ∨ m2.orIsFull maxe.r2 = false)) ∧
          (k > 3 ∨ m2.orIsFull maxe.r3 = false)) ∧ (k > 4 ∨ m2.orIsFull maxe.r4 = false)) ∧
          (k > 5 ∨ m2.orIsFull maxe.r5 = false)) ∧ (k > 6 ∨ m2.orIsFull maxe.r6 = false)) ∧
          (k > 7 ∨ m2.orIsFull maxe.r7 = false)) ∧
          m2.orIsFull maxe.r8 = false))
        (hkl : k ≤ b'.toFin.1) (hf : m2.orIsFull (maxe.row b') = true) : False := by
      rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩
      cases b' <;> simp only [V10.toFin, Graph10.row] at hkl hf hb'
      · rcases c0 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c1 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c2 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c3 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c4 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c5 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c6 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rcases c7 with hgt | hc; omega; rw [hc] at hf; cases hf
      · rw [c8] at hf; cases hf
      · exact (hb' rfl).elim
    by_cases hab : a' = b'
    · have hf := hfull_eq hab
      cases a' <;> simp only [Graph10.row] at hf ha'
      · rw [h0.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h1.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h2.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h3.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h4.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h5.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h6.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h7.1.1.1.1.1.1.1.1.1] at hf; cases hf
      · rw [h8] at hf; cases hf
      · exact (ha' rfl).elim
    · have hlt : a'.toFin.1 < b'.toFin.1 := by
        have hne : a'.toFin.1 ≠ b'.toFin.1 := fun heq => hab (V10.equivFin10.injective (Fin.ext heq))
        omega
      cases a'
      · exact step _ 1 h0 (by change 0 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 2 h1 (by change 1 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 3 h2 (by change 2 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 4 h3 (by change 3 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 5 h4 (by change 4 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 6 h5 (by change 5 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 7 h6 (by change 6 < b'.toFin.1 at hlt; omega) hfull
      · exact step _ 8 h7 (by change 7 < b'.toFin.1 at hlt; omega) hfull
      · change 8 < b'.toFin.1 at hlt
        have hblt : b'.toFin.1 < 9 := by cases b' <;> first | exact (hb' rfl).elim | decide
        omega
      · exact (ha' rfl).elim
  have hcov_mu : ∀ x : V10, mu.get x = true ∨ (maxe.row a).get x = true ∨ (maxe.row b).get x = true := by
    intro x
    by_cases hx9 : x = .v9
    · exact Or.inl (by simp [mu, Mask10.get_set, hx9])
    · by_cases hxv : x = v
      · exact Or.inl (by simp [mu, Mask10.get_set, hxv])
      · rcases hcov x hx9 hxv with h1 | h2 | h3
        · exact Or.inl (by simp [mu, Mask10.get_set, hx9, hxv, h1])
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
  by_cases hle : a.toFin.1 ≤ b.toFin.1
  · exact hall a b ha9 hb9 hle hcov_mu
  · exact hall b a hb9 ha9 (by omega) (fun x => by rcases hcov_mu x with h1 | h2 | h3 <;> tauto)

def Inv10 (G : SimpleGraph V10) (pos maxe : Graph10) : Prop :=
  (∀ u v : V10, (pos.row u).get v = true → u = v ∨ G.Adj u v) ∧
  (∀ u v : V10, (u = v ∨ G.Adj u v) → (maxe.row u).get v = true)

def Inv9 (G : SimpleGraph V9) (pos maxe : Graph10) : Prop :=
  (∀ u : V9, (pos.row u.1).get .v9 = true) ∧
  (∀ u v : V9, (pos.row u.1).get v.1 = true → u = v ∨ G.Adj u v) ∧
  (∀ u : V9, (maxe.row u.1).get .v9 = false) ∧
  (∀ u v : V9, (u = v ∨ G.Adj u v) → (maxe.row u.1).get v.1 = true)

def IsConn {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ u ∈ S, ∃ v ∉ S, G.Adj u v

def IsFourCrit {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    ∃ D : Finset V, D.card = 3 ∧
      ((v ∈ D ∧ ∀ x : V, x ≠ u → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
       (u ∈ D ∧ ∀ x : V, x ≠ v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))

/-- Extract at most 2 elements `a, b` from `D \ {w}` when `D.card = 3` and `w ∈ D`. -/
lemma three_set_other_two {V : Type} [DecidableEq V] (D : Finset V) (w : V)
    (hDc : D.card = 3) (hw : w ∈ D) :
    ∃ a b : V, ∀ d ∈ D, d = w ∨ d = a ∨ d = b := by
  have h2 : (D.erase w).card = 2 := by rw [card_erase_of_mem hw, hDc]
  obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.1 h2
  refine ⟨a, b, fun d hd => ?_⟩
  by_cases hdw : d = w
  · exact Or.inl hdw
  · have hmem : d ∈ D.erase w := mem_erase.2 ⟨hdw, hd⟩
    rw [heq] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    exact Or.inr hmem

def Goal10 (G : SimpleGraph V10) : Prop :=
  (∃ a : Fin 3 → V10, Function.Injective a ∧
    ∀ i j : Fin 3, i ≠ j → ∀ x : V10, ¬ ((x = a i ∨ G.Adj x (a i)) ∧ (x = a j ∨ G.Adj x (a j)))) ∨
  (∃ c : V10 → Fin 4, ∀ u v : V10, u ≠ v → c u = c v → G.Adj u v) ∨
  Nonempty (g1Graph ≃g G)

def Goal9 (G : SimpleGraph V9) : Prop :=
  (∃ a : Fin 3 → V9, Function.Injective a ∧
    ∀ i j : Fin 3, i ≠ j → ∀ x : V9, ¬ ((x = a i ∨ G.Adj x (a i)) ∧ (x = a j ∨ G.Adj x (a j)))) ∨
  (∃ c : V9 → Fin 4, ∀ u v : V9, u ≠ v → c u = c v → G.Adj u v)

lemma sound10 (G : SimpleGraph V10) [DecidableRel G.Adj]
    (hG4 : dominationNumber G = 4) (hconn : IsConn G) (hcrit : IsFourCrit G)
    (hdeg : ∀ u : V10, (univ.filter (fun x => x = u ∨ G.Adj u x)).card ≤ 6)
    (t : Cert) :
    ∀ pos maxe : Graph10, Inv10 G pos maxe → checkCert10 pos maxe t = true → Goal10 G := by
  induction t with
  | B u v yes no ihy ihn =>
    intro pos maxe ⟨hpos, hmax⟩ hchk
    simp only [checkCert10, Bool.and_eq_true] at hchk
    by_cases huv : u = v ∨ G.Adj u v
    · refine ihy (pos.setEdge u v true) maxe ⟨?_, hmax⟩ hchk.1
      intro x y hxy
      rw [Graph10.get_setEdge] at hxy
      split_ifs at hxy with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · rcases huv with heq | had; exact Or.inl heq.symm; exact Or.inr had.symm
      · exact hpos x y hxy
    · refine ihn pos (maxe.setEdge u v false) ⟨hpos, ?_⟩ hchk.2
      intro x y hxy
      rw [Graph10.get_setEdge]
      split_ifs with h
      · exfalso
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv hxy
        · apply huv; rcases hxy with rfl | had; exact Or.inl rfl; exact Or.inr had.symm
      · exact hmax x y hxy
  | M u =>
    intro pos maxe ⟨hpos, _⟩ hchk
    simp only [checkCert10, decide_eq_true_eq] at hchk
    have hsub : univ.filter (fun x : V10 => (pos.row u).get x = true) ⊆
        univ.filter (fun x : V10 => x = u ∨ G.Adj u x) := by
      intro x hx
      refine mem_filter.2 ⟨mem_univ x, ?_⟩
      rcases hpos u x (mem_filter.1 hx).2 with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2
    have hle := card_le_card hsub
    rw [← Mask10.popcount_eq_card] at hle
    have := hdeg u
    omega
  | D a b c =>
    intro pos maxe ⟨hpos, _⟩ hchk
    exfalso
    simp only [checkCert10] at hchk
    have hdom : IsDominatingSet G (↑({a, b, c} : Finset V10) : Set V10) := fun x => by
      have hx := (Mask10.orIsFull_iff _ _).1 hchk x
      rw [Mask10.get_or, Bool.or_eq_true] at hx
      rcases hx with (ha | hb) | hc
      · rcases hpos a x ha with rfl | had
        · exact Or.inl (by simp)
        · exact Or.inr ⟨a, by simp, had.symm⟩
      · rcases hpos b x hb with rfl | had
        · exact Or.inl (by simp)
        · exact Or.inr ⟨b, by simp, had.symm⟩
      · rcases hpos c x hc with rfl | had
        · exact Or.inl (by simp)
        · exact Or.inr ⟨c, by simp, had.symm⟩
    have hle := le_card G {a, b, c} hdom
    have hc3 : ({a, b, c} : Finset V10).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    omega
  | P a b c =>
    intro pos maxe ⟨_, hmax⟩ hchk
    left
    simp only [checkCert10, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hdab⟩, hdac⟩, hdbc⟩ := hchk
    let f : Fin 3 → V10 | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    · intro i j hij x ⟨hxi, hxj⟩
      have h1 : (maxe.row (f i)).get x = true := hmax (f i) x (by
        rcases hxi with rfl | had; exact Or.inl rfl; exact Or.inr had.symm)
      have h2 : (maxe.row (f j)).get x = true := hmax (f j) x (by
        rcases hxj with rfl | had; exact Or.inl rfl; exact Or.inr had.symm)
      fin_cases i <;> fin_cases j <;> simp only [f] at h1 h2 hij
      · exact (hij rfl).elim
      · exact (Mask10.disjoint_iff _ _).1 hdab x ⟨h1, h2⟩
      · exact (Mask10.disjoint_iff _ _).1 hdac x ⟨h1, h2⟩
      · exact (Mask10.disjoint_iff _ _).1 hdab x ⟨h2, h1⟩
      · exact (hij rfl).elim
      · exact (Mask10.disjoint_iff _ _).1 hdbc x ⟨h1, h2⟩
      · exact (Mask10.disjoint_iff _ _).1 hdac x ⟨h2, h1⟩
      · exact (Mask10.disjoint_iff _ _).1 hdbc x ⟨h2, h1⟩
      · exact (hij rfl).elim
  | C f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 =>
    intro pos maxe ⟨hpos, _⟩ hchk
    right; left
    let f := colAt f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    refine ⟨fun x => (f x).toFin, fun u v huv hfeq => ?_⟩
    have hf : f u = f v := by
      have hinj : Function.Injective C4.toFin := by intro x y h; cases x <;> cases y <;> simp [C4.toFin] at h <;> rfl
      exact hinj hfeq
    simp only [checkCert10, checkClique, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    have h1 := hchk u (mem_allV10 u) v (mem_allV10 v)
    rcases h1 with (rfl | hne) | hget
    · exact (huv rfl).elim
    · exact (hne hf).elim
    · rcases hpos u v hget with rfl | had
      · exact (huv rfl).elim
      · exact had
  | S m =>
    intro pos maxe ⟨_, hmax⟩ hchk
    exfalso
    let mask := Mask10.ofNat m
    simp only [checkCert10, checkDisc, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
      List.all_eq_true] at hchk
    obtain ⟨⟨⟨u0, _, hu0⟩, ⟨w0, _, hw0⟩⟩, hcut⟩ := hchk
    let S : Finset V10 := univ.filter (fun u => mask.get u = true)
    have hSne : S.Nonempty := ⟨u0, mem_filter.2 ⟨mem_univ u0, hu0⟩⟩
    have hSnu : S ≠ Finset.univ := fun heq => by
      have hw0S : w0 ∈ S := heq ▸ mem_univ w0
      have hw0t : mask.get w0 = true := (mem_filter.1 hw0S).2
      rw [hw0] at hw0t; cases hw0t
    obtain ⟨u, huS, v, hvS, huv⟩ := hconn S hSne hSnu
    have hut : mask.get u = true := (mem_filter.1 huS).2
    have hvf : mask.get v = false := by
      cases h : mask.get v
      · rfl
      · exact (hvS (mem_filter.2 ⟨mem_univ v, h⟩)).elim
    have hc := hcut u (mem_allV10 u)
    rw [if_pos hut] at hc
    have hcv := List.all_eq_true.1 hc v (mem_allV10 v)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcv
    rcases hcv with h | h
    · rw [hvf] at h; cases h
    · have hm := hmax u v (Or.inr huv)
      rw [h] at hm; cases hm
  | G p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 =>
    intro pos maxe ⟨hpos, _⟩ hchk
    right; right
    let p := permAt p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
    simp only [checkCert10, checkG1, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hinj_b, e04⟩, e08⟩, e09⟩, e15⟩, e18⟩, e19⟩, e26⟩, e28⟩, e29⟩,
      e37⟩, e45⟩, e46⟩, e47⟩, e56⟩ := hchk
    have hinj : Function.Injective p := fun u v heq => by
      rcases hinj_b u (mem_allV10 u) v (mem_allV10 v) with rfl | hne
      · rfl
      · exact (hne heq).elim
    refine g1_iso_of_subgraph (le_of_eq hG4.symm) p hinj fun u v had => ?_
    have edge_of : ∀ x y : V10, x ≠ y → (pos.row (p x)).get (p y) = true → G.Adj (p x) (p y) := by
      intro x y hxy hget
      rcases hpos (p x) (p y) hget with h | h
      · exact (hxy (hinj h)).elim
      · exact h
    cases u <;> cases v <;> simp only [g1Graph, g1Adj] at had <;> try cases had
    · exact edge_of .v0 .v4 (by decide) e04
    · exact edge_of .v0 .v8 (by decide) e08
    · exact edge_of .v0 .v9 (by decide) e09
    · exact edge_of .v1 .v5 (by decide) e15
    · exact edge_of .v1 .v8 (by decide) e18
    · exact edge_of .v1 .v9 (by decide) e19
    · exact edge_of .v2 .v6 (by decide) e26
    · exact edge_of .v2 .v8 (by decide) e28
    · exact edge_of .v2 .v9 (by decide) e29
    · exact edge_of .v3 .v7 (by decide) e37
    · exact (edge_of .v0 .v4 (by decide) e04).symm
    · exact edge_of .v4 .v5 (by decide) e45
    · exact edge_of .v4 .v6 (by decide) e46
    · exact edge_of .v4 .v7 (by decide) e47
    · exact (edge_of .v1 .v5 (by decide) e15).symm
    · exact (edge_of .v4 .v5 (by decide) e45).symm
    · exact edge_of .v5 .v6 (by decide) e56
    · exact (edge_of .v2 .v6 (by decide) e26).symm
    · exact (edge_of .v4 .v6 (by decide) e46).symm
    · exact (edge_of .v5 .v6 (by decide) e56).symm
    · exact (edge_of .v3 .v7 (by decide) e37).symm
    · exact (edge_of .v4 .v7 (by decide) e47).symm
    · exact (edge_of .v0 .v8 (by decide) e08).symm
    · exact (edge_of .v1 .v8 (by decide) e18).symm
    · exact (edge_of .v2 .v8 (by decide) e28).symm
    · exact (edge_of .v0 .v9 (by decide) e09).symm
    · exact (edge_of .v1 .v9 (by decide) e19).symm
    · exact (edge_of .v2 .v9 (by decide) e29).symm
  | F u v =>
    intro pos maxe ⟨_, hmax⟩ hchk
    exfalso
    simp only [checkCert10, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨huv, hne_get⟩, hdir1⟩, hdir2⟩ := hchk
    have hnadj : ¬ G.Adj u v := fun had => by
      have := hmax u v (Or.inr had); rw [hne_get] at this; cases this
    obtain ⟨D, hDc, hcases⟩ := hcrit u v huv hnadj
    rcases hcases with ⟨hvD, hcov⟩ | ⟨huD, hcov⟩
    · obtain ⟨a, b, hab⟩ := three_set_other_two D v hDc hvD
      refine checkCritDir10_sound maxe v u a b hdir2 fun x hxu => ?_
      rcases hcov x hxu with hxD | ⟨d, hdD, hxd⟩
      · rcases hab x hxD with rfl | rfl | rfl
        · exact Or.inl (hmax _ _ (Or.inl rfl))
        · exact Or.inr (Or.inl (hmax _ _ (Or.inl rfl)))
        · exact Or.inr (Or.inr (hmax _ _ (Or.inl rfl)))
      · rcases hab d hdD with rfl | rfl | rfl
        · exact Or.inl (hmax _ _ (Or.inr hxd.symm))
        · exact Or.inr (Or.inl (hmax _ _ (Or.inr hxd.symm)))
        · exact Or.inr (Or.inr (hmax _ _ (Or.inr hxd.symm)))
    · obtain ⟨a, b, hab⟩ := three_set_other_two D u hDc huD
      refine checkCritDir10_sound maxe u v a b hdir1 fun x hxv => ?_
      rcases hcov x hxv with hxD | ⟨d, hdD, hxd⟩
      · rcases hab x hxD with rfl | rfl | rfl
        · exact Or.inl (hmax _ _ (Or.inl rfl))
        · exact Or.inr (Or.inl (hmax _ _ (Or.inl rfl)))
        · exact Or.inr (Or.inr (hmax _ _ (Or.inl rfl)))
      · rcases hab d hdD with rfl | rfl | rfl
        · exact Or.inl (hmax _ _ (Or.inr hxd.symm))
        · exact Or.inr (Or.inl (hmax _ _ (Or.inr hxd.symm)))
        · exact Or.inr (Or.inr (hmax _ _ (Or.inr hxd.symm)))

lemma sound9 (G : SimpleGraph V9) [DecidableRel G.Adj]
    (hG4 : dominationNumber G = 4) (hconn : IsConn G) (hcrit : IsFourCrit G)
    (hdeg : ∀ u : V9, (univ.filter (fun x => x = u ∨ G.Adj u x)).card ≤ 5)
    (t : Cert) :
    ∀ pos maxe : Graph10, Inv9 G pos maxe → checkCert9 pos maxe t = true → Goal9 G := by
  induction t with
  | B u v yes no ihy ihn =>
    intro pos maxe ⟨hpos9, hpos, hmax9, hmax⟩ hchk
    simp only [checkCert9, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨⟨⟨hu9, hv9⟩, hy⟩, hn⟩ := hchk
    let u' : V9 := ⟨u, hu9⟩
    let v' : V9 := ⟨v, hv9⟩
    by_cases huv : u' = v' ∨ G.Adj u' v'
    · refine ihy (pos.setEdge u v true) maxe ⟨?_, ?_, hmax9, hmax⟩ hy
      · intro x; rw [Graph10.get_setEdge]
        split_ifs with h
        · rfl
        · exact hpos9 x
      · intro x y hxy
        rw [Graph10.get_setEdge] at hxy
        split_ifs at hxy with h
        · rcases h with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
          · have : x = u' := Subtype.ext hx
            have : y = v' := Subtype.ext hy'
            subst this; subst ‹x = u'›; exact huv
          · have : x = v' := Subtype.ext hx
            have : y = u' := Subtype.ext hy'
            subst this; subst ‹x = v'›
            rcases huv with heq | had; exact Or.inl heq.symm; exact Or.inr had.symm
        · exact hpos x y hxy
    · refine ihn pos (maxe.setEdge u v false) ⟨hpos9, hpos, ?_, ?_⟩ hn
      · intro x; rw [Graph10.get_setEdge]
        split_ifs with h
        · rfl
        · exact hmax9 x
      · intro x y hxy
        rw [Graph10.get_setEdge]
        split_ifs with h
        · exfalso
          rcases h with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
          · have h1 : x = u' := Subtype.ext hx
            have h2 : y = v' := Subtype.ext hy'
            exact huv (h1 ▸ h2 ▸ hxy)
          · have h1 : x = v' := Subtype.ext hx
            have h2 : y = u' := Subtype.ext hy'
            apply huv
            rw [← h2, ← h1]
            rcases hxy with rfl | had; exact Or.inl rfl; exact Or.inr had.symm
        · exact hmax x y hxy
  | M u =>
    intro pos maxe ⟨hpos9, hpos, _, _⟩ hchk
    exfalso
    simp only [checkCert9, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
    obtain ⟨hu9, hpop⟩ := hchk
    let u' : V9 := ⟨u, hu9⟩
    have hcard : (pos.row u).popcount ≤ (univ.filter (fun x : V9 => x = u' ∨ G.Adj u' x)).card + 1 := by
      rw [Mask10.popcount_eq_card]
      let S10 := univ.filter (fun x : V10 => (pos.row u).get x = true)
      have h9mem : V10.v9 ∈ S10 := mem_filter.2 ⟨mem_univ _, hpos9 u'⟩
      have herase : (S10.erase .v9).card + 1 = S10.card := by
        rw [card_erase_of_mem h9mem]
        have hpos1 : 1 ≤ S10.card := card_pos.2 ⟨.v9, h9mem⟩
        omega
      have hinj : (S10.erase .v9).card ≤ (univ.filter (fun x : V9 => x = u' ∨ G.Adj u' x)).card := by
        refine Finset.card_le_card_of_injOn (fun x => if h : x ≠ .v9 then (⟨x, h⟩ : V9) else u') ?_ ?_
        · intro x hx
          have hx' : x ∈ S10.erase .v9 := mem_coe.1 hx
          obtain ⟨hx9, hxS⟩ := mem_erase.1 hx'
          dsimp only; rw [dif_pos hx9]
          refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rcases hpos u' ⟨x, hx9⟩ (mem_filter.1 hxS).2 with h1 | h2
          · exact Or.inl h1.symm
          · exact Or.inr h2
        · intro x hx y hy heq
          have hx9 : x ≠ .v9 := (mem_erase.1 (mem_coe.1 hx)).1
          have hy9 : y ≠ .v9 := (mem_erase.1 (mem_coe.1 hy)).1
          dsimp only at heq; rw [dif_pos hx9, dif_pos hy9] at heq
          exact congrArg Subtype.val heq
      change S10.card ≤ (univ.filter (fun x : V9 => x = u' ∨ G.Adj u' x)).card + 1
      omega
    have := hdeg u'
    omega
  | D a b c =>
    intro pos maxe ⟨_, hpos, _, _⟩ hchk
    exfalso
    simp only [checkCert9, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨⟨⟨ha9, hb9⟩, hc9⟩, hfull⟩ := hchk
    let a' : V9 := ⟨a, ha9⟩; let b' : V9 := ⟨b, hb9⟩; let c' : V9 := ⟨c, hc9⟩
    have hdom : IsDominatingSet G (↑({a', b', c'} : Finset V9) : Set V9) := fun x => by
      have hx := (Mask10.orIsFull_iff _ _).1 hfull x.1
      rw [Mask10.get_or, Bool.or_eq_true] at hx
      rcases hx with (ha | hb) | hc
      · rcases hpos a' x ha with rfl | had
        · exact Or.inl (by simp)
        · exact Or.inr ⟨a', by simp, had.symm⟩
      · rcases hpos b' x hb with rfl | had
        · exact Or.inl (by simp)
        · exact Or.inr ⟨b', by simp, had.symm⟩
      · rcases hpos c' x hc with rfl | had
        · exact Or.inl (by simp)
        · exact Or.inr ⟨c', by simp, had.symm⟩
    have hle := le_card G {a', b', c'} hdom
    have hc3 : ({a', b', c'} : Finset V9).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    omega
  | P a b c =>
    intro pos maxe ⟨_, _, _, hmax⟩ hchk
    left
    simp only [checkCert9, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha9, hb9⟩, hc9⟩, hab⟩, hac⟩, hbc⟩, hdab⟩, hdac⟩, hdbc⟩ := hchk
    let f : Fin 3 → V9 | ⟨0, _⟩ => ⟨a, ha9⟩ | ⟨1, _⟩ => ⟨b, hb9⟩ | ⟨2, _⟩ => ⟨c, hc9⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, Subtype.ext_iff]
    · intro i j hij x ⟨hxi, hxj⟩
      have h1 : (maxe.row (f i).1).get x.1 = true := hmax (f i) x (by
        rcases hxi with rfl | had; exact Or.inl rfl; exact Or.inr had.symm)
      have h2 : (maxe.row (f j).1).get x.1 = true := hmax (f j) x (by
        rcases hxj with rfl | had; exact Or.inl rfl; exact Or.inr had.symm)
      fin_cases i <;> fin_cases j <;> simp only [f] at h1 h2 hij
      · exact (hij rfl).elim
      · exact (Mask10.disjoint_iff _ _).1 hdab x.1 ⟨h1, h2⟩
      · exact (Mask10.disjoint_iff _ _).1 hdac x.1 ⟨h1, h2⟩
      · exact (Mask10.disjoint_iff _ _).1 hdab x.1 ⟨h2, h1⟩
      · exact (hij rfl).elim
      · exact (Mask10.disjoint_iff _ _).1 hdbc x.1 ⟨h1, h2⟩
      · exact (Mask10.disjoint_iff _ _).1 hdac x.1 ⟨h2, h1⟩
      · exact (Mask10.disjoint_iff _ _).1 hdbc x.1 ⟨h2, h1⟩
      · exact (hij rfl).elim
  | C f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 =>
    intro pos maxe ⟨_, hpos, _, _⟩ hchk
    right
    let f := colAt f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    refine ⟨fun x => (f x.1).toFin, fun u v huv hfeq => ?_⟩
    have hf : f u.1 = f v.1 := by
      have hinj : Function.Injective C4.toFin := by intro x y h; cases x <;> cases y <;> simp [C4.toFin] at h <;> rfl
      exact hinj hfeq
    simp only [checkCert9, checkClique, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    have h1 := hchk u.1 (mem_allV9 u.1 u.2) v.1 (mem_allV9 v.1 v.2)
    rcases h1 with (heq | hne) | hget
    · exact (huv (Subtype.ext heq)).elim
    · exact (hne hf).elim
    · rcases hpos u v hget with rfl | had
      · exact (huv rfl).elim
      · exact had
  | S m =>
    intro pos maxe ⟨_, _, _, hmax⟩ hchk
    exfalso
    let mask := Mask10.ofNat m
    simp only [checkCert9, checkDisc, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
      List.all_eq_true] at hchk
    obtain ⟨⟨⟨u0, hu0m, hu0⟩, ⟨w0, hw0m, hw0⟩⟩, hcut⟩ := hchk
    have hu09 : u0 ≠ .v9 := by cases u0 <;> simp [allV9] at hu0m ⊢
    have hw09 : w0 ≠ .v9 := by cases w0 <;> simp [allV9] at hw0m ⊢
    let S : Finset V9 := univ.filter (fun u => mask.get u.1 = true)
    have hSne : S.Nonempty := ⟨⟨u0, hu09⟩, mem_filter.2 ⟨mem_univ _, hu0⟩⟩
    have hSnu : S ≠ Finset.univ := fun heq => by
      have hw0S : (⟨w0, hw09⟩ : V9) ∈ S := heq ▸ mem_univ _
      have hw0t : mask.get w0 = true := (mem_filter.1 hw0S).2
      rw [hw0] at hw0t; cases hw0t
    obtain ⟨u, huS, v, hvS, huv⟩ := hconn S hSne hSnu
    have hut : mask.get u.1 = true := (mem_filter.1 huS).2
    have hvf : mask.get v.1 = false := by
      cases h : mask.get v.1
      · rfl
      · exact (hvS (mem_filter.2 ⟨mem_univ v, h⟩)).elim
    have hc := hcut u.1 (mem_allV9 u.1 u.2)
    rw [if_pos hut] at hc
    have hcv := List.all_eq_true.1 hc v.1 (mem_allV9 v.1 v.2)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcv
    rcases hcv with h | h
    · rw [hvf] at h; cases h
    · have hm := hmax u v (Or.inr huv)
      rw [h] at hm; cases hm
  | G _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _ hchk; simp [checkCert9] at hchk
  | F u v =>
    intro pos maxe ⟨_, _, _, hmax⟩ hchk
    exfalso
    simp only [checkCert9, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨hu9, hv9⟩, huv⟩, hne_get⟩, hdir1⟩, hdir2⟩ := hchk
    let u' : V9 := ⟨u, hu9⟩; let v' : V9 := ⟨v, hv9⟩
    have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    have hnadj : ¬ G.Adj u' v' := fun had => by
      have := hmax u' v' (Or.inr had); rw [hne_get] at this; cases this
    obtain ⟨D, hDc, hcases⟩ := hcrit u' v' huv' hnadj
    rcases hcases with ⟨hvD, hcov⟩ | ⟨huD, hcov⟩
    · obtain ⟨a, b, hab⟩ := three_set_other_two D v' hDc hvD
      refine checkCritDir9_sound maxe v u a.1 b.1 a.2 b.2 hdir2 fun x hx9 hxu => ?_
      let x' : V9 := ⟨x, hx9⟩
      have hxu' : x' ≠ u' := fun h => hxu (congrArg Subtype.val h)
      rcases hcov x' hxu' with hxD | ⟨d, hdD, hxd⟩
      · rcases hab x' hxD with h1 | h1 | h1
        · exact Or.inl (hmax v' x' (Or.inl h1.symm))
        · exact Or.inr (Or.inl (hmax a x' (Or.inl h1.symm)))
        · exact Or.inr (Or.inr (hmax b x' (Or.inl h1.symm)))
      · rcases hab d hdD with h1 | h1 | h1
        · exact Or.inl (hmax v' x' (Or.inr (h1 ▸ hxd.symm)))
        · exact Or.inr (Or.inl (hmax a x' (Or.inr (h1 ▸ hxd.symm))))
        · exact Or.inr (Or.inr (hmax b x' (Or.inr (h1 ▸ hxd.symm))))
    · obtain ⟨a, b, hab⟩ := three_set_other_two D u' hDc huD
      refine checkCritDir9_sound maxe u v a.1 b.1 a.2 b.2 hdir1 fun x hx9 hxv => ?_
      let x' : V9 := ⟨x, hx9⟩
      have hxv' : x' ≠ v' := fun h => hxv (congrArg Subtype.val h)
      rcases hcov x' hxv' with hxD | ⟨d, hdD, hxd⟩
      · rcases hab x' hxD with h1 | h1 | h1
        · exact Or.inl (hmax u' x' (Or.inl h1.symm))
        · exact Or.inr (Or.inl (hmax a x' (Or.inl h1.symm)))
        · exact Or.inr (Or.inr (hmax b x' (Or.inl h1.symm)))
      · rcases hab d hdD with h1 | h1 | h1
        · exact Or.inl (hmax u' x' (Or.inr (h1 ▸ hxd.symm)))
        · exact Or.inr (Or.inl (hmax a x' (Or.inr (h1 ▸ hxd.symm))))
        · exact Or.inr (Or.inr (hmax b x' (Or.inr (h1 ▸ hxd.symm))))


private def initPos9_1 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 546, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 529, Mask10.ofNat 546, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 769, Mask10.ofNat 512⟩
private def initMax9_1 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 47, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 497, Mask10.ofNat 498, Mask10.ofNat 500, Mask10.ofNat 504, Mask10.ofNat 497, Mask10.ofNat 0⟩
private def cert9_1 : Cert := (.B .v4 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c0) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v5 (.B .v4 .v6 (.C .c0 .c1 .c1 .c2 .c3 .c3 .c3 .c2 .c0 .c0) (.B .v4 .v7 (.D .v0 .v2 .v4) (.P .v2 .v4 .v7))) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v6 .v8 (.D .v1 .v7 .v8) (.S 409)))) (.P .v1 .v4 .v7))))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.C .c0 .c1 .c2 .c1 .c3 .c3 .c2 .c3 .c0 .c0) (.P .v3 .v4 .v6))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v3 .v6 .v8) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.S 341)) (.P .v1 .v6 .v8)))) (.P .v1 .v4 .v6)))) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v5 .v8 (.B .v7 .v8 (.D .v0 .v2 .v8) (.S 307)) (.P .v2 .v5 .v8))))) (.B .v4 .v6 (.B .v4 .v7 (.C .c0 .c1 .c2 .c2 .c3 .c1 .c3 .c3 .c0 .c0) (.P .v3 .v4 .v5)) (.P .v2 .v4 .v5))) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v0 .v1 (.B .v4 .v6 (.B .v6 .v8 (.D .v1 .v3 .v6) (.B .v7 .v8 (.D .v1 .v6 .v7) (.B .v4 .v7 (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v5 .v8 (.D .v2 .v4 .v5) (.P .v3 .v5 .v8))) (.P .v3 .v6 .v8)))) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v5 .v8 (.D .v2 .v4 .v5) (.P .v5 .v6 .v8))) (.P .v2 .v7 .v8))) (.P .v6 .v7 .v8)))) (.B .v4 .v7 (.B .v6 .v8 (.D .v1 .v6 .v7) (.B .v4 .v5 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v5 .v8 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v7 .v8) (.S 443))) (.P .v5 .v6 .v8)) (.P .v3 .v5 .v6)))) (.P .v4 .v5 .v6))) (.B .v6 .v8 (.B .v7 .v8 (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v2 .v3 (.B .v4 .v5 (.D .v2 .v5 .v7) (.P .v3 .v4 .v5)) (.P .v3 .v4 .v6)))) (.B .v2 .v3 (.B .v4 .v5 (.D .v2 .v5 .v8) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v3 .v4 .v5))) (.P .v2 .v4 .v5))) (.P .v2 .v4 .v7))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7)))) (.B .v0 .v2 (.B .v4 .v5 (.B .v5 .v8 (.D .v2 .v3 .v5) (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.B .v6 .v8 (.D .v1 .v4 .v6) (.P .v5 .v6 .v8)) (.P .v4 .v6 .v7))) (.P .v1 .v7 .v8)))) (.B .v4 .v7 (.B .v5 .v8 (.D .v2 .v5 .v7) (.B .v4 .v6 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v1 .v2 (.B .v2 .v3 (.B .v6 .v8 (.D .v1 .v7 .v8) (.P .v5 .v6 .v8)) (.P .v0 .v3 .v5)) (.S 477)))) (.P .v4 .v5 .v6))) (.B .v1 .v3 (.B .v5 .v8 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v6 .v8 (.D .v0 .v3 .v8) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v6))) (.P .v4 .v5 .v7)) (.P .v1 .v4 .v7)))) (.B .v0 .v3 (.B .v4 .v5 (.B .v5 .v8 (.D .v2 .v3 .v5) (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v1 .v2 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v7 .v8 (.D .v1 .v4 .v7) (.P .v5 .v7 .v8))) (.P .v5 .v6 .v8)) (.P .v1 .v6 .v8)))) (.B .v4 .v6 (.B .v5 .v8 (.D .v3 .v5 .v6) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v1 .v3 (.B .v2 .v3 (.B .v6 .v8 (.D .v1 .v3 .v6) (.P .v1 .v6 .v8)) (.P .v0 .v2 .v5)) (.S 477))) (.P .v4 .v5 .v7))) (.B .v1 .v2 (.B .v5 .v8 (.B .v4 .v7 (.D .v2 .v7 .v8) (.B .v1 .v3 (.B .v2 .v3 (.B .v6 .v8 (.D .v0 .v3 .v8) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v7)) (.P .v1 .v4 .v7))) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v6)))) (.B .v1 .v2 (.B .v4 .v7 (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v6 .v8 (.D .v1 .v7 .v8) (.B .v4 .v5 (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.P .v0 .v3 .v6)) (.P .v0 .v1 .v3))) (.P .v5 .v6 .v8)))) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.P .v4 .v6 .v7)) (.P .v0 .v2 .v7)) (.P .v0 .v1 .v7))) (.B .v1 .v3 (.B .v5 .v8 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v2 .v3 (.B .v6 .v8 (.D .v0 .v3 .v8) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v7))) (.P .v4 .v5 .v7)) (.P .v1 .v4 .v7)))) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v6 .v8 (.D .v3 .v4 .v6) (.P .v0 .v1 .v6))) (.B .v4 .v6 (.B .v5 .v8 (.D .v3 .v4 .v5) (.P .v0 .v2 .v5)) (.P .v1 .v4 .v6))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v2))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok9_1 : checkCert9 initPos9_1 initMax9_1 cert9_1 = true := by decide

private def initPos9_2 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 529, Mask10.ofNat 546, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 771, Mask10.ofNat 512⟩
private def initMax9_2 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 303, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 497, Mask10.ofNat 498, Mask10.ofNat 500, Mask10.ofNat 504, Mask10.ofNat 499, Mask10.ofNat 0⟩
private def cert9_2 : Cert := (.B .v4 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c0) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v0 .v1 (.B .v4 .v5 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c0) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v4 .v5 .v6)))))) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.F .v0 .v1))))) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v6)))))) (.B .v4 .v6 (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v0 .v2 (.B .v1 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v6 .v7 .v8) (.B .v6 .v7 (.D .v0 .v1 .v6) (.P .v2 .v5 .v7)))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))) (.B .v0 .v2 (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v6 .v7 (.D .v0 .v1 .v7) (.B .v0 .v3 (.B .v4 .v5 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v1 .v2 (.B .v1 .v3 (.B .v6 .v8 (.D .v3 .v4 .v6) (.P .v4 .v6 .v7)) (.P .v3 .v5 .v6)) (.P .v2 .v5 .v7))) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v6))))) (.B .v0 .v3 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v7 (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v1 .v2 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v5 .v6 (.D .v6 .v7 .v8) (.P .v3 .v5 .v6))) (.P .v1 .v2 .v3))) (.P .v2 .v4 .v7)))) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v4 .v5 (.B .v6 .v7 (.D .v0 .v1 .v6) (.P .v2 .v4 .v7)) (.P .v4 .v5 .v6))))) (.P .v0 .v2 .v3)) (.P .v0 .v2 .v3)))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok9_2 : checkCert9 initPos9_2 initMax9_2 cert9_2 = true := by decide

private def initPos9_3 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 836, Mask10.ofNat 648, Mask10.ofNat 529, Mask10.ofNat 546, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 775, Mask10.ofNat 512⟩
private def initMax9_3 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 303, Mask10.ofNat 335, Mask10.ofNat 143, Mask10.ofNat 497, Mask10.ofNat 498, Mask10.ofNat 500, Mask10.ofNat 504, Mask10.ofNat 503, Mask10.ofNat 0⟩
private def cert9_3 : Cert := (.B .v4 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c0) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v0 .v1 (.B .v4 .v5 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c0) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v4 .v5 .v6)))))) (.B .v0 .v2 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v4 .v6 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c0 .c0) (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v1 .v2 (.B .v2 .v3 (.M .v2) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v4 .v5 .v6))) (.P .v1 .v4 .v6)))))) (.B .v0 .v3 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v5 .v6 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v7 (.D .v5 .v7 .v8) (.B .v6 .v7 (.D .v0 .v1 .v6) (.P .v4 .v5 .v7)))))) (.P .v0 .v5 .v6))))) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v6 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v0 .v5 .v6))))) (.B .v1 .v3 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v4 .v6 (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v7 (.D .v4 .v7 .v8) (.B .v6 .v7 (.D .v0 .v1 .v6) (.P .v4 .v5 .v7)))) (.P .v1 .v4 .v6))))) (.B .v4 .v5 (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v6 .v7 (.D .v4 .v7 .v8) (.B .v2 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v7 (.D .v0 .v2 .v5) (.P .v4 .v6 .v7))) (.P .v0 .v3 .v6))))) (.B .v4 .v7 (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v5 .v7 .v8) (.B .v5 .v7 (.D .v2 .v7 .v8) (.P .v0 .v3 .v5)))) (.P .v1 .v3 .v4)))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok9_3 : checkCert9 initPos9_3 initMax9_3 cert9_3 = true := by decide

private def initPos9_4 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 836, Mask10.ofNat 904, Mask10.ofNat 529, Mask10.ofNat 546, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 783, Mask10.ofNat 512⟩
private def initMax9_4 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 303, Mask10.ofNat 335, Mask10.ofNat 399, Mask10.ofNat 497, Mask10.ofNat 498, Mask10.ofNat 500, Mask10.ofNat 504, Mask10.ofNat 511, Mask10.ofNat 0⟩
private def cert9_4 : Cert := (.B .v8 .v4 (.M .v8) (.B .v8 .v5 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v0 .v1 (.B .v4 .v5 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c0) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v4 .v5 .v6)))))) (.B .v0 .v2 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v4 .v6 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c0 .c0) (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v1 .v2 (.B .v2 .v3 (.M .v2) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v4 .v5 .v6))) (.P .v1 .v4 .v6)))))) (.B .v0 .v3 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v7 (.C .c0 .c1 .c2 .c0 .c3 .c1 .c2 .c3 .c0 .c0) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v1 .v3 (.B .v3 .v2 (.M .v3) (.B .v5 .v6 (.D .v0 .v3 .v6) (.P .v0 .v5 .v6))) (.P .v1 .v4 .v7)))))) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v6 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v5 .v7 (.D .v0 .v2 .v7) (.P .v0 .v5 .v6))))) (.B .v1 .v3 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v4 .v6 (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v7 (.D .v4 .v5 .v8) (.P .v0 .v5 .v7))) (.P .v1 .v4 .v6))))) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v4 .v5 (.B .v5 .v7 (.D .v0 .v2 .v5) (.F .v0 .v1)) (.P .v1 .v4 .v6))))) (.B .v4 .v5 (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v4 .v7 (.D .v2 .v4 .v8) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v7 (.D .v2 .v5 .v8) (.F .v0 .v1))))) (.B .v4 .v6 (.B .v4 .v7 (.D .v1 .v4 .v8) (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v5 .v7 (.D .v4 .v5 .v8) (.P .v0 .v5 .v7)))) (.B .v4 .v7 (.B .v5 .v6 (.D .v4 .v5 .v8) (.B .v5 .v7 (.D .v2 .v7 .v8) (.P .v0 .v5 .v6))) (.B .v5 .v6 (.B .v5 .v7 (.D .v0 .v5 .v8) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v6)))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok9_4 : checkCert9 initPos9_4 initMax9_4 cert9_4 = true := by decide

private def initPos10_1_1_k0 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 257, Mask10.ofNat 513⟩
private def initMax10_1_1_k0 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 47, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 754, Mask10.ofNat 756, Mask10.ofNat 760, Mask10.ofNat 785, Mask10.ofNat 1009⟩
private def cert10_1_1_k0 : Cert := (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v1 .v2 (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v7 .v9 (.B .v4 .v8 (.D .v2 .v4 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v2 .v4))) (.P .v1 .v7 .v8))) (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v8 (.D .v1 .v4 .v7) (.F .v1 .v4))) (.S 921)))) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v4 .v8 (.B .v4 .v9 (.B .v8 .v9 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c0 .c0) (.F .v1 .v9)) (.F .v3 .v8)) (.P .v1 .v7 .v8))) (.P .v1 .v4 .v7)))))) (.P .v0 .v1 .v3))) (.P .v1 .v2 .v8))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v1 .v3 (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v0 .v3 .v9) (.F .v3 .v4))) (.P .v1 .v6 .v8))) (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v4 .v8 (.D .v1 .v4 .v6) (.F .v1 .v4))) (.S 853)))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v8 (.B .v4 .v9 (.B .v8 .v9 (.C .c0 .c1 .c2 .c1 .c0 .c3 .c2 .c3 .c0 .c0) (.F .v1 .v9)) (.F .v2 .v8)) (.P .v1 .v6 .v8))) (.P .v1 .v4 .v6))))) (.P .v0 .v1 .v2))) (.P .v1 .v3 .v8))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.B .v4 .v6 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v9 (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v6 .v9 (.D .v0 .v3 .v9) (.F .v3 .v4))) (.P .v2 .v5 .v8))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v4 .v8 (.D .v2 .v4 .v5) (.F .v2 .v4))) (.S 819)))) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v4 .v8 (.B .v4 .v9 (.B .v8 .v9 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c0 .c0) (.F .v2 .v9)) (.F .v1 .v8)) (.P .v2 .v5 .v8))) (.P .v2 .v4 .v5)))) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v0 .v1 (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v2 .v3 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v4 .v8 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v2 .v4))) (.P .v3 .v5 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v1 .v3 (.B .v4 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v7 (.B .v8 .v9 (.B .v1 .v2 (.D .v1 .v4 .v9) (.F .v1 .v4)) (.P .v3 .v6 .v8)) (.P .v5 .v6 .v7)))) (.P .v3 .v5 .v6))) (.P .v3 .v6 .v8)))) (.B .v1 .v3 (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7)))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v9 (.B .v7 .v9 (.B .v2 .v3 (.D .v0 .v2 .v9) (.B .v4 .v8 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v8 .v9 (.D .v1 .v6 .v9) (.F .v1 .v4))) (.P .v3 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v2 .v3 (.B .v4 .v9 (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)) (.P .v3 .v6 .v8)))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v2 .v3 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.B .v1 .v2 (.D .v2 .v4 .v9) (.F .v2 .v4)) (.P .v3 .v5 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v3 .v5 .v6))) (.P .v3 .v5 .v8))))) (.B .v0 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v2 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v1 .v9) (.B .v4 .v8 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v3 .v4))) (.P .v2 .v5 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v1 .v2 (.B .v4 .v8 (.D .v2 .v4 .v7) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v4 .v6 (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v4 .v9) (.F .v1 .v4)) (.P .v2 .v7 .v8)) (.P .v5 .v6 .v7)))) (.P .v2 .v5 .v7))) (.P .v2 .v7 .v8)))) (.B .v1 .v2 (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v9 (.B .v4 .v8 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7))) (.P .v4 .v5 .v7)) (.P .v2 .v7 .v8))) (.B .v5 .v9 (.B .v6 .v9 (.B .v2 .v3 (.D .v0 .v3 .v9) (.B .v4 .v7 (.B .v4 .v8 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v8 .v9 (.D .v1 .v7 .v9) (.F .v1 .v4))) (.P .v2 .v7 .v8)) (.P .v2 .v4 .v7))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.B .v1 .v3 (.D .v3 .v4 .v9) (.F .v3 .v4)) (.P .v2 .v5 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v2 .v5 .v7))) (.P .v2 .v5 .v8)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v0 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v5 .v9) (.B .v4 .v8 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v1 .v3 (.D .v3 .v4 .v6) (.F .v0 .v2))) (.P .v5 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.B .v1 .v2 (.D .v2 .v4 .v9) (.B .v1 .v3 (.D .v3 .v4 .v9) (.F .v0 .v2))) (.P .v5 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v9 (.B .v4 .v8 (.D .v1 .v3 .v4) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.P .v3 .v5 .v8)) (.P .v2 .v5 .v8)))) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v7 .v9 (.B .v4 .v8 (.D .v1 .v4 .v7) (.B .v6 .v9 (.D .v0 .v1 .v9) (.P .v3 .v6 .v8))) (.P .v2 .v7 .v8))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v7 (.B .v4 .v8 (.D .v1 .v4 .v6) (.P .v2 .v7 .v8)) (.P .v2 .v4 .v7))) (.P .v3 .v6 .v8))) (.P .v2 .v3 .v8)) (.P .v2 .v3 .v8))))) (.B .v0 .v2 (.B .v0 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v1 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v4 .v8 (.B .v2 .v3 (.D .v3 .v4 .v5) (.B .v8 .v9 (.D .v1 .v6 .v9) (.F .v3 .v4))) (.P .v1 .v6 .v8))) (.P .v5 .v6 .v7))) (.B .v4 .v9 (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7)))) (.B .v7 .v9 (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v1 .v2 (.B .v4 .v8 (.D .v1 .v4 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v4 .v5 (.B .v8 .v9 (.B .v2 .v3 (.D .v2 .v4 .v9) (.F .v2 .v4)) (.P .v1 .v7 .v8)) (.P .v5 .v6 .v7)))) (.P .v1 .v6 .v7))) (.P .v1 .v7 .v8)))) (.B .v1 .v2 (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v4 .v9 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7)) (.P .v1 .v7 .v8))) (.B .v5 .v9 (.B .v6 .v9 (.B .v1 .v3 (.D .v0 .v3 .v9) (.B .v4 .v7 (.B .v4 .v8 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v1 .v7 .v9) (.F .v2 .v4))) (.P .v1 .v7 .v8)) (.P .v1 .v4 .v7))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v8 (.D .v1 .v4 .v6) (.B .v8 .v9 (.B .v2 .v3 (.D .v3 .v4 .v9) (.F .v3 .v4)) (.P .v1 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v1 .v6 .v7))) (.P .v1 .v6 .v8)))) (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.B .v8 .v9 (.D .v1 .v6 .v9) (.B .v4 .v8 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v2 .v3 (.D .v3 .v4 .v5) (.F .v0 .v1))) (.P .v5 .v6 .v8))) (.P .v5 .v6 .v7))) (.B .v4 .v9 (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v0 .v5 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7))))) (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v8 (.D .v1 .v4 .v6) (.B .v8 .v9 (.B .v1 .v2 (.D .v1 .v4 .v9) (.B .v2 .v3 (.D .v3 .v4 .v9) (.F .v0 .v1))) (.P .v5 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v1 .v2 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v4 .v9 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.P .v3 .v6 .v8)) (.P .v1 .v6 .v8)))) (.B .v1 .v2 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v7 .v9 (.B .v4 .v8 (.D .v2 .v4 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v3 .v5 .v8))) (.P .v1 .v7 .v8))) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.P .v1 .v7 .v8)) (.P .v1 .v4 .v7))) (.P .v3 .v5 .v8))) (.P .v1 .v3 .v8)) (.P .v1 .v3 .v8)))) (.B .v1 .v2 (.B .v0 .v3 (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.B .v8 .v9 (.D .v1 .v7 .v9) (.B .v4 .v8 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v0 .v1))) (.P .v5 .v7 .v8))) (.P .v5 .v6 .v7))) (.B .v4 .v9 (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v5 .v6 .v7)) (.P .v0 .v5 .v6)) (.P .v4 .v5 .v6))))) (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v6 (.B .v4 .v8 (.D .v1 .v4 .v7) (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v4 .v9) (.B .v2 .v3 (.D .v2 .v4 .v9) (.F .v0 .v1))) (.P .v5 .v7 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v9 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))) (.P .v2 .v7 .v8)) (.P .v1 .v7 .v8)))) (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v7 .v9 (.B .v4 .v8 (.D .v1 .v4 .v7) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v5 .v6 .v7))) (.P .v3 .v6 .v8)))) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v9 (.B .v4 .v8 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v5 .v6 .v7)) (.P .v0 .v5 .v7))) (.P .v4 .v5 .v7))) (.P .v0 .v2 .v7)))) (.B .v2 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.P .v0 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v7))) (.B .v4 .v9 (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v5 .v6 .v7)) (.P .v0 .v5 .v6)) (.P .v4 .v5 .v6)))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v7 (.B .v4 .v8 (.D .v1 .v4 .v6) (.P .v2 .v7 .v8)) (.P .v0 .v2 .v7))) (.P .v0 .v3 .v6)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v7 .v9 (.B .v4 .v8 (.D .v2 .v4 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v3 .v5 .v8))) (.P .v0 .v1 .v7))) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.P .v1 .v7 .v8)) (.P .v0 .v1 .v7))) (.P .v0 .v3 .v5))) (.P .v0 .v1 .v3)))) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v2 .v5 .v8))) (.P .v1 .v6 .v8))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v6 (.B .v4 .v8 (.D .v3 .v4 .v5) (.P .v1 .v6 .v8)) (.P .v1 .v4 .v6))) (.P .v2 .v5 .v8))) (.P .v1 .v2 .v8)) (.P .v1 .v2 .v8))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_1_k0 : checkCert10 initPos10_1_1_k0 initMax10_1_1_k0 cert10_1_1_k0 = true := by decide

private def initPos10_1_1_k1 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 290, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 289, Mask10.ofNat 513⟩
private def initMax10_1_1_k1 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 47, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 756, Mask10.ofNat 760, Mask10.ofNat 817, Mask10.ofNat 1009⟩
private def cert10_1_1_k1 : Cert := (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v4 .v8 (.B .v8 .v9 (.D .v2 .v3 .v8) (.F .v1 .v9)) (.P .v2 .v7 .v8))))) (.B .v7 .v9 (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v1 .v4)))) (.P .v2 .v7 .v8))))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v6 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v4 .v8 (.B .v8 .v9 (.D .v2 .v3 .v8) (.F .v1 .v9)) (.P .v3 .v6 .v8))))) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v1 .v9) (.F .v1 .v4)))) (.P .v3 .v6 .v8)))) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v7 .v9 (.D .v2 .v5 .v9) (.S 819))))) (.B .v4 .v6 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v4 .v7 (.B .v8 .v9 (.C .c0 .c1 .c2 .c2 .c3 .c1 .c3 .c3 .c0 .c0) (.F .v1 .v4)) (.F .v4 .v7)))) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v4 .v8 (.B .v5 .v9 (.D .v2 .v4 .v5) (.F .v3 .v9)) (.P .v2 .v4 .v5))) (.B .v4 .v8 (.B .v6 .v9 (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v5 .v9 (.D .v0 .v3 .v9) (.F .v2 .v9))) (.B .v7 .v9 (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v2 .v9))) (.S 819))) (.F .v4 .v8))))) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v0 .v1 (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v4 .v7 (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v6 .v9 (.B .v4 .v8 (.D .v1 .v4 .v6) (.B .v8 .v9 (.B .v1 .v2 (.D .v1 .v4 .v9) (.F .v1 .v4)) (.P .v3 .v6 .v8))) (.P .v3 .v6 .v8)) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7))))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v4 .v6 (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v8 .v9 (.B .v1 .v2 (.D .v2 .v4 .v8) (.F .v2 .v4)) (.P .v3 .v5 .v9))) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7)))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.B .v2 .v3 (.D .v0 .v2 .v9) (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v8 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v8 .v9 (.D .v1 .v6 .v9) (.F .v1 .v4))) (.P .v3 .v6 .v8)) (.P .v3 .v4 .v6)) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v2 .v3 (.B .v4 .v8 (.B .v1 .v2 (.D .v2 .v7 .v8) (.B .v4 .v9 (.D .v2 .v5 .v9) (.F .v2 .v8))) (.P .v3 .v4 .v5)) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))))) (.B .v0 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v6 (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v1 .v2 (.B .v7 .v9 (.B .v4 .v8 (.D .v1 .v4 .v7) (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v4 .v9) (.F .v1 .v4)) (.P .v2 .v7 .v8))) (.P .v2 .v7 .v8)) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v8 .v9 (.B .v1 .v3 (.D .v3 .v4 .v8) (.F .v3 .v4)) (.P .v2 .v5 .v9))) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7)))) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.B .v2 .v3 (.D .v0 .v3 .v9) (.B .v1 .v2 (.B .v4 .v7 (.B .v4 .v8 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v8 .v9 (.D .v1 .v7 .v9) (.F .v1 .v4))) (.P .v2 .v7 .v8)) (.P .v2 .v4 .v7)) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v1 .v9) (.B .v2 .v3 (.B .v4 .v8 (.B .v1 .v3 (.D .v3 .v6 .v8) (.B .v4 .v9 (.D .v2 .v5 .v9) (.F .v3 .v8))) (.P .v2 .v4 .v5)) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v4 .v9 (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v0 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))))) (.B .v4 .v9 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v0 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7)))) (.B .v4 .v6 (.B .v6 .v9 (.B .v1 .v3 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v4 .v7 (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v8 .v9 (.D .v1 .v7 .v9) (.P .v3 .v5 .v9))) (.B .v4 .v8 (.B .v7 .v9 (.D .v1 .v4 .v7) (.P .v5 .v6 .v7)) (.P .v3 .v4 .v5))) (.F .v6 .v7))) (.B .v4 .v7 (.B .v8 .v9 (.B .v1 .v2 (.D .v2 .v4 .v8) (.B .v1 .v3 (.D .v3 .v4 .v8) (.F .v0 .v3))) (.P .v5 .v6 .v9)) (.P .v5 .v6 .v7))) (.B .v4 .v8 (.B .v6 .v9 (.B .v1 .v3 (.D .v3 .v6 .v8) (.B .v7 .v9 (.B .v1 .v2 (.D .v2 .v7 .v8) (.F .v0 .v3)) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))))) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v4 .v8 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.P .v2 .v7 .v8))) (.P .v3 .v6 .v8)))) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v2 .v7 .v8))) (.P .v3 .v6 .v8))) (.P .v2 .v3 .v8)) (.P .v2 .v3 .v8))))) (.B .v0 .v2 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v6 .v9 (.B .v4 .v8 (.D .v1 .v4 .v6) (.B .v8 .v9 (.D .v1 .v4 .v9) (.P .v3 .v6 .v8))) (.P .v3 .v6 .v8)))) (.B .v6 .v9 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v2 .v3 (.D .v3 .v5 .v9) (.F .v5 .v7))) (.P .v1 .v6 .v9))) (.P .v5 .v6 .v7))) (.B .v4 .v7 (.B .v4 .v9 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v2 .v4) (.P .v1 .v2 .v7)) (.P .v1 .v3 .v9))) (.P .v1 .v7 .v9)) (.P .v1 .v7 .v9))))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v4 .v6 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v1 .v2 (.B .v2 .v3 (.B .v4 .v9 (.D .v2 .v4 .v5) (.P .v1 .v7 .v9)) (.P .v1 .v3 .v9)) (.P .v1 .v3 .v9)))) (.P .v5 .v6 .v7)))) (.B .v1 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v2 .v9) (.B .v2 .v3 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v8 (.D .v1 .v4 .v7) (.P .v3 .v6 .v8)) (.P .v3 .v4 .v6)))) (.B .v4 .v6 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v2 .v3 (.D .v3 .v4 .v5) (.F .v5 .v7))) (.P .v1 .v4 .v6))) (.P .v5 .v6 .v7))) (.B .v6 .v9 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v4 .v9 (.B .v2 .v3 (.D .v3 .v5 .v9) (.B .v1 .v2 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v2 .v5 .v7))) (.P .v4 .v5 .v6)))) (.P .v5 .v6 .v7))) (.B .v4 .v9 (.B .v7 .v9 (.B .v2 .v3 (.D .v2 .v5 .v9) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v3 .v5 .v6))) (.P .v1 .v2 .v7)) (.P .v1 .v3 .v4))) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v7))))) (.B .v0 .v3 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v4 .v6 (.B .v1 .v3 (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v7 .v9 (.B .v4 .v8 (.D .v1 .v4 .v7) (.B .v8 .v9 (.D .v1 .v4 .v9) (.P .v2 .v7 .v8))) (.P .v2 .v7 .v8))) (.B .v7 .v9 (.B .v2 .v3 (.D .v2 .v5 .v9) (.F .v5 .v6)) (.P .v1 .v7 .v9))) (.P .v5 .v6 .v7))) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.P .v1 .v6 .v9)) (.P .v1 .v2 .v9)) (.P .v1 .v2 .v9))))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v9 (.D .v2 .v4 .v5) (.P .v1 .v6 .v9)) (.P .v1 .v2 .v9)) (.P .v1 .v2 .v9))) (.P .v5 .v6 .v7)))) (.B .v1 .v2 (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.B .v1 .v3 (.B .v2 .v3 (.D .v0 .v3 .v9) (.B .v4 .v7 (.B .v4 .v8 (.D .v1 .v4 .v6) (.P .v2 .v7 .v8)) (.P .v2 .v4 .v7))) (.B .v4 .v7 (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v5 .v6)) (.P .v1 .v4 .v7))) (.P .v5 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v9 (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v6 .v9 (.D .v3 .v5 .v9) (.P .v1 .v4 .v6))) (.P .v1 .v4 .v6)) (.P .v1 .v2 .v4)) (.P .v1 .v2 .v4))))) (.B .v1 .v2 (.B .v4 .v7 (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v8 .v9 (.D .v2 .v7 .v8) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v4 .v8 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v5 .v9 (.D .v2 .v4 .v5) (.P .v5 .v6 .v7))) (.P .v6 .v7 .v8))) (.P .v3 .v6 .v8))) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v5 .v9 (.D .v2 .v4 .v5) (.P .v1 .v7 .v9)))) (.P .v0 .v1 .v3))))) (.B .v1 .v3 (.B .v7 .v9 (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v2 .v3 (.B .v4 .v5 (.D .v2 .v5 .v9) (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v4 .v6 (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)))) (.P .v3 .v6 .v8)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v9 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v0 .v6 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))) (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v0 .v6 .v7)) (.P .v4 .v6 .v7))) (.P .v5 .v6 .v7))) (.P .v0 .v2 .v7))) (.B .v2 .v3 (.B .v7 .v9 (.B .v4 .v5 (.D .v2 .v5 .v9) (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v4 .v9 (.D .v2 .v5 .v9) (.P .v1 .v4 .v7)))) (.P .v0 .v1 .v7)) (.P .v0 .v1 .v3)))) (.B .v1 .v3 (.B .v2 .v3 (.B .v4 .v6 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v1 .v6 .v9))))) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v4 .v9 (.D .v3 .v5 .v9) (.P .v1 .v4 .v6)))) (.P .v0 .v1 .v6))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v2)))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_1_k1 : checkCert10 initPos10_1_1_k1 initMax10_1_1_k1 cert10_1_1_k1 = true := by decide

private def initPos10_1_1_k2 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 290, Mask10.ofNat 324, Mask10.ofNat 136, Mask10.ofNat 353, Mask10.ofNat 513⟩
private def initMax10_1_1_k2 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 47, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 760, Mask10.ofNat 881, Mask10.ofNat 1009⟩
private def cert10_1_1_k2 : Cert := (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.D .v0 .v3 .v8) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.D .v0 .v3 .v8) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v9 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c3 .c0) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v4 .v6 (.B .v4 .v8 (.C .c0 .c1 .c1 .c2 .c3 .c3 .c3 .c2 .c3 .c0) (.B .v5 .v9 (.D .v1 .v3 .v5) (.B .v6 .v9 (.D .v1 .v3 .v6) (.F .v3 .v8)))) (.P .v2 .v4 .v7))) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v7 .v9 (.D .v1 .v7 .v8) (.B .v5 .v9 (.B .v6 .v9 (.B .v4 .v8 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c0 .c3) (.B .v8 .v9 (.D .v1 .v7 .v8) (.F .v3 .v8))) (.P .v2 .v7 .v9)) (.P .v1 .v7 .v9)))) (.P .v1 .v4 .v7)))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v3)))))) (.B .v0 .v1 (.B .v0 .v2 (.D .v0 .v3 .v8) (.B .v2 .v3 (.D .v0 .v3 .v8) (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v4 .v7 (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v1 .v4) (.P .v1 .v2 .v7)) (.P .v2 .v3 .v9))) (.P .v2 .v7 .v9)) (.P .v2 .v7 .v9)))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v8 .v9 (.D .v1 .v7 .v8) (.F .v1 .v4))) (.P .v1 .v2 .v7)) (.P .v2 .v3 .v9))) (.P .v2 .v7 .v9)))) (.B .v4 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v1 .v6 .v9) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v1 .v8)))) (.P .v1 .v2 .v7)) (.P .v2 .v3 .v4))) (.P .v2 .v4 .v7)) (.P .v2 .v4 .v7)))))) (.B .v1 .v3 (.B .v0 .v2 (.D .v0 .v3 .v8) (.B .v2 .v3 (.D .v0 .v3 .v8) (.B .v4 .v5 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v6 .v9) (.B .v4 .v7 (.B .v1 .v2 (.D .v1 .v7 .v8) (.B .v0 .v3 (.B .v5 .v9 (.D .v2 .v3 .v5) (.P .v1 .v2 .v9)) (.P .v0 .v1 .v2))) (.P .v2 .v4 .v7))) (.P .v2 .v7 .v9)))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v1 .v6 .v9) (.P .v2 .v7 .v9)))) (.P .v2 .v5 .v7))) (.B .v1 .v2 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v7 .v9 (.D .v1 .v7 .v8) (.P .v2 .v7 .v9)))) (.B .v4 .v9 (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v7 .v9 (.D .v1 .v6 .v9) (.P .v2 .v4 .v7))) (.P .v2 .v4 .v7))) (.P .v1 .v2 .v4)))))) (.B .v1 .v2 (.B .v4 .v7 (.B .v7 .v9 (.D .v1 .v7 .v8) (.B .v8 .v9 (.D .v1 .v7 .v8) (.B .v5 .v9 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v0 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v4 .v6 (.D .v0 .v1 .v4) (.F .v5 .v6))) (.P .v0 .v1 .v3)))) (.B .v4 .v9 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v0 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.F .v2 .v8)) (.P .v1 .v3 .v9))) (.P .v1 .v7 .v9))))) (.B .v7 .v9 (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v2 .v3 (.D .v2 .v5 .v9) (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v5 .v6))) (.P .v0 .v1 .v3)))) (.B .v4 .v9 (.B .v2 .v3 (.D .v2 .v5 .v9) (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v2 .v8)) (.P .v1 .v3 .v4))) (.P .v1 .v4 .v7)))) (.B .v4 .v5 (.B .v5 .v9 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.P .v0 .v1 .v7))) (.P .v1 .v7 .v9)) (.P .v1 .v4 .v7)))) (.B .v2 .v3 (.B .v4 .v6 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v7 .v9 (.B .v4 .v5 (.D .v2 .v5 .v9) (.B .v4 .v7 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v0 .v3 (.B .v6 .v9 (.D .v1 .v3 .v6) (.P .v1 .v2 .v9)) (.P .v0 .v1 .v2))) (.P .v1 .v4 .v7))) (.P .v1 .v7 .v9)))) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v0 .v2 (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v4 .v7 (.B .v4 .v8 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.P .v1 .v6 .v7))) (.P .v1 .v4 .v6)) (.P .v1 .v4 .v7))) (.P .v1 .v2 .v4))) (.P .v1 .v6 .v7))) (.P .v1 .v2 .v7))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_1_k2 : checkCert10 initPos10_1_1_k2 initMax10_1_1_k2 cert10_1_1_k2 = true := by decide

private def initPos10_1_1_k3 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 290, Mask10.ofNat 324, Mask10.ofNat 392, Mask10.ofNat 481, Mask10.ofNat 513⟩
private def initMax10_1_1_k3 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 47, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1009, Mask10.ofNat 1009⟩
private def cert10_1_1_k3 : Cert := (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v1 .v8) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.D .v0 .v2 .v8) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v0 .v1 (.B .v0 .v2 (.D .v0 .v3 .v8) (.B .v0 .v3 (.D .v0 .v2 .v8) (.B .v2 .v3 (.D .v0 .v2 .v8) (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v1 .v2 (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v2 .v3 .v9)) (.P .v2 .v3 .v9)))) (.B .v1 .v2 (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v2 .v3 .v9)))) (.P .v2 .v3 .v4))) (.B .v1 .v3 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v2 .v3 .v9)))) (.P .v2 .v3 .v4)) (.P .v0 .v2 .v3))))))) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v2 .v3 (.D .v0 .v2 .v8) (.B .v0 .v2 (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v4 .v7) (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v2 .v4 .v7) (.P .v1 .v3 .v9)))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v1 .v3 .v9)))) (.P .v1 .v3 .v4))) (.P .v0 .v1 .v3))))) (.B .v1 .v3 (.B .v0 .v2 (.D .v0 .v1 .v8) (.B .v2 .v3 (.D .v0 .v3 .v8) (.B .v0 .v3 (.B .v4 .v5 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v6 .v9 (.D .v3 .v4 .v6) (.P .v1 .v2 .v9)))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v6 .v9 (.D .v1 .v3 .v6) (.P .v1 .v2 .v9))) (.P .v1 .v2 .v4))) (.P .v0 .v1 .v2)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v7 .v9 (.D .v2 .v5 .v7) (.P .v1 .v3 .v9))) (.P .v1 .v2 .v9)))) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v1 .v3 .v9)))) (.P .v1 .v3 .v4))) (.B .v0 .v3 (.B .v4 .v6 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v9 (.D .v1 .v3 .v6) (.P .v1 .v2 .v9)))) (.P .v1 .v2 .v4)) (.P .v0 .v1 .v2)))) (.P .v1 .v2 .v7))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_1_k3 : checkCert10 initPos10_1_1_k3 initMax10_1_1_k3 cert10_1_1_k3 = true := by decide

private def initPos10_1_2_k0 : Graph10 := ⟨Mask10.ofNat 273, Mask10.ofNat 546, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 257, Mask10.ofNat 514⟩
private def initMax10_1_2_k0 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 559, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 756, Mask10.ofNat 760, Mask10.ofNat 817, Mask10.ofNat 1010⟩
private def cert10_1_2_k0 : Cert := (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.B .v5 .v9 (.B .v4 .v8 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c0 .c1) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.C .c0 .c1 .c2 .c2 .c3 .c1 .c3 .c3 .c0 .c1) (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v8 .v9 (.D .v3 .v4 .v9) (.P .v2 .v5 .v8)))) (.B .v4 .v7 (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v9) (.P .v2 .v5 .v8))) (.S 819)))))))) (.B .v4 .v8 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v7 (.C .c0 .c1 .c2 .c2 .c0 .c3 .c3 .c3 .c0 .c1) (.B .v6 .v9 (.D .v0 .v2 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v8 .v9 (.D .v3 .v5 .v8) (.P .v2 .v4 .v9)))))) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v4 .v9) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v5 .v8 (.D .v1 .v2 .v5) (.F .v1 .v4))) (.S 819)))) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v8 .v9) (.B .v7 .v9 (.D .v2 .v8 .v9) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v5 .v8) (.P .v2 .v4 .v9))) (.S 819)))) (.P .v2 .v4 .v5)))))) (.B .v5 .v8 (.B .v4 .v9 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v5 .v6 (.D .v3 .v4 .v5) (.B .v4 .v5 (.B .v5 .v7 (.D .v1 .v2 .v5) (.B .v6 .v9 (.D .v3 .v8 .v9) (.B .v7 .v9 (.D .v2 .v8 .v9) (.S 819)))) (.P .v2 .v4 .v5))))) (.B .v5 .v6 (.B .v4 .v5 (.D .v1 .v3 .v5) (.B .v6 .v9 (.D .v0 .v2 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.F .v0 .v5)))) (.B .v5 .v7 (.B .v4 .v5 (.D .v1 .v2 .v5) (.B .v6 .v9 (.D .v0 .v6 .v7) (.B .v7 .v9 (.D .v0 .v2 .v7) (.F .v0 .v5)))) (.B .v4 .v5 (.B .v6 .v9 (.B .v8 .v9 (.D .v3 .v4 .v9) (.F .v1 .v4)) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v9) (.B .v4 .v7 (.D .v2 .v4 .v9) (.P .v2 .v4 .v9))) (.P .v2 .v8 .v9))) (.F .v0 .v9))))) (.B .v5 .v6 (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v2 .v6) (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v8 .v9 (.B .v4 .v5 (.D .v2 .v5 .v8) (.F .v1 .v4)) (.P .v2 .v8 .v9)))) (.P .v3 .v5 .v8)) (.P .v2 .v5 .v8))))) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v4 .v8 (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v4 .v9) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v7 (.B .v8 .v9 (.D .v2 .v5 .v8) (.B .v5 .v8 (.B .v0 .v1 (.D .v1 .v2 .v5) (.B .v0 .v2 (.D .v1 .v2 .v5) (.P .v0 .v6 .v9))) (.P .v6 .v8 .v9))) (.P .v6 .v7 .v9))) (.P .v6 .v7 .v9)))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v4 .v5) (.B .v5 .v7 (.D .v2 .v4 .v5) (.B .v6 .v9 (.B .v5 .v8 (.D .v3 .v8 .v9) (.B .v7 .v9 (.B .v8 .v9 (.B .v0 .v1 (.D .v1 .v2 .v9) (.B .v0 .v2 (.D .v1 .v2 .v9) (.P .v0 .v5 .v6))) (.P .v5 .v6 .v8)) (.P .v4 .v5 .v7))) (.P .v5 .v6 .v7)))) (.B .v5 .v6 (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v5 .v8 (.D .v3 .v8 .v9) (.B .v5 .v7 (.B .v0 .v2 (.D .v0 .v7 .v9) (.B .v0 .v3 (.D .v0 .v5 .v6) (.S 273))) (.P .v4 .v5 .v7))))) (.P .v4 .v6 .v9))) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6))))))) (.B .v1 .v2 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v4 .v7) (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v8 .v9 (.D .v2 .v7 .v8) (.B .v0 .v3 (.B .v5 .v6 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v5 .v6) (.P .v4 .v6 .v9))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v0 .v1 (.B .v4 .v5 (.B .v5 .v6 (.D .v0 .v1 .v5) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6)) (.P .v0 .v7 .v9))) (.P .v3 .v8 .v9)))))) (.B .v5 .v6 (.B .v0 .v1 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.P .v6 .v7 .v9)) (.P .v3 .v6 .v9)))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v0 .v2 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v4 .v5 (.B .v7 .v9 (.D .v0 .v5 .v7) (.P .v6 .v7 .v9)) (.P .v4 .v6 .v7))) (.P .v2 .v4 .v7)))) (.B .v7 .v9 (.B .v0 .v2 (.D .v0 .v5 .v7) (.B .v0 .v3 (.D .v0 .v6 .v9) (.P .v0 .v1 .v3))) (.B .v6 .v9 (.B .v0 .v2 (.B .v0 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v4 .v9) (.B .v4 .v9 (.D .v2 .v3 .v4) (.B .v5 .v8 (.D .v1 .v3 .v5) (.B .v8 .v9 (.G .v2 .v5 .v9 .v7 .v0 .v4 .v8 .v3 .v1 .v6) (.P .v1 .v7 .v8))))) (.B .v5 .v8 (.B .v4 .v9 (.G .v2 .v9 .v5 .v7 .v0 .v4 .v8 .v3 .v1 .v6) (.B .v4 .v7 (.B .v8 .v9 (.D .v2 .v3 .v8) (.F .v2 .v4)) (.P .v1 .v4 .v7))) (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v4 .v5) (.F .v2 .v4)) (.P .v4 .v5 .v7)))) (.B .v4 .v7 (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v3 .v4) (.B .v8 .v9 (.G .v5 .v2 .v9 .v3 .v4 .v0 .v8 .v7 .v1 .v6) (.P .v0 .v3 .v9))) (.B .v5 .v8 (.B .v4 .v9 (.G .v9 .v2 .v5 .v3 .v4 .v0 .v8 .v7 .v1 .v6) (.F .v4 .v5)) (.P .v0 .v3 .v5))) (.S 887))) (.B .v0 .v3 (.B .v4 .v7 (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v2 .v4) (.B .v5 .v8 (.D .v1 .v3 .v5) (.F .v0 .v5))) (.B .v4 .v9 (.B .v8 .v9 (.D .v1 .v3 .v9) (.F .v0 .v9)) (.F .v5 .v9))) (.P .v2 .v4 .v7)) (.P .v0 .v1 .v3))) (.P .v3 .v6 .v9))))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v5 .v8 (.D .v3 .v6 .v8) (.B .v4 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)))) (.P .v5 .v6 .v7))) (.P .v3 .v5 .v6))))) (.B .v0 .v2 (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v5 .v7) (.P .v2 .v7 .v9))))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v3 .v4) (.B .v5 .v8 (.D .v1 .v2 .v5) (.B .v0 .v3 (.B .v4 .v6 (.D .v0 .v4 .v9) (.B .v8 .v9 (.G .v3 .v5 .v9 .v6 .v0 .v4 .v8 .v2 .v1 .v7) (.P .v1 .v6 .v8))) (.F .v0 .v5)))) (.B .v4 .v6 (.B .v4 .v9 (.B .v0 .v3 (.D .v0 .v4 .v5) (.B .v8 .v9 (.D .v1 .v2 .v9) (.F .v0 .v9))) (.B .v5 .v8 (.B .v8 .v9 (.D .v2 .v3 .v8) (.F .v2 .v8)) (.F .v2 .v8))) (.B .v0 .v3 (.B .v4 .v9 (.B .v5 .v8 (.G .v3 .v9 .v5 .v6 .v0 .v4 .v8 .v2 .v1 .v7) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v6)) (.P .v3 .v4 .v6))))) (.P .v2 .v7 .v9))) (.P .v2 .v5 .v7)))) (.B .v0 .v1 (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v0 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v2 .v7 .v9)) (.P .v3 .v6 .v9)) (.P .v2 .v3 .v9)))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v6 .v7) (.B .v0 .v3 (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v2 .v7 .v9)) (.P .v3 .v6 .v9))) (.P .v1 .v3 .v6))) (.B .v0 .v3 (.B .v4 .v5 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v2 .v5 .v7)) (.P .v3 .v5 .v6)) (.P .v2 .v5 .v7)) (.P .v2 .v3 .v5)))) (.B .v0 .v3 (.B .v5 .v6 (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.P .v1 .v2 .v7))) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v5 .v6) (.B .v4 .v5 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v2 .v5 .v7)) (.P .v3 .v5 .v6)) (.P .v2 .v5 .v7))) (.P .v1 .v3 .v6))) (.P .v0 .v1 .v3)))) (.B .v0 .v3 (.B .v0 .v1 (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.P .v2 .v7 .v9)) (.P .v2 .v3 .v9)))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v4 .v6 (.B .v5 .v8 (.D .v1 .v5 .v6) (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v3 .v4) (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v2 .v7 .v8))) (.P .v2 .v5 .v8))) (.S 955))) (.P .v2 .v5 .v7))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v4 .v6 (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v2 .v3 .v9)) (.S 955))) (.P .v2 .v3 .v5)))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.B .v5 .v6 (.D .v0 .v6 .v9) (.B .v4 .v6 (.B .v5 .v7 (.B .v4 .v9 (.G .v9 .v3 .v5 .v2 .v4 .v0 .v8 .v6 .v1 .v7) (.B .v8 .v9 (.D .v2 .v3 .v8) (.P .v0 .v2 .v9))) (.P .v2 .v5 .v7)) (.S 955))) (.P .v2 .v7 .v9))) (.B .v7 .v9 (.B .v5 .v6 (.D .v0 .v6 .v9) (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v3 .v4) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v4 .v6 (.B .v8 .v9 (.G .v5 .v3 .v9 .v2 .v4 .v0 .v8 .v6 .v1 .v7) (.P .v0 .v2 .v9)) (.S 955))) (.P .v2 .v5 .v7))) (.P .v0 .v2 .v5))) (.P .v2 .v7 .v8)))) (.P .v0 .v1 .v2))) (.P .v2 .v3 .v8)))))) (.B .v0 .v1 (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v5 .v9 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v5 .v7 (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.B .v1 .v3 (.D .v0 .v1 .v5) (.P .v2 .v3 .v8)) (.P .v2 .v3 .v8))) (.P .v2 .v7 .v8)))) (.B .v0 .v2 (.B .v5 .v7 (.B .v0 .v3 (.D .v0 .v1 .v5) (.B .v1 .v3 (.D .v0 .v1 .v5) (.B .v8 .v9 (.B .v4 .v7 (.D .v2 .v7 .v9) (.B .v4 .v9 (.D .v2 .v7 .v9) (.P .v3 .v4 .v9))) (.P .v3 .v8 .v9)))) (.B .v4 .v6 (.B .v4 .v7 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v5 .v8 (.B .v1 .v2 (.D .v1 .v5 .v7) (.B .v2 .v3 (.B .v4 .v5 (.D .v1 .v3 .v5) (.B .v4 .v9 (.D .v2 .v4 .v5) (.F .v0 .v5))) (.P .v2 .v3 .v9))) (.P .v3 .v5 .v8)))) (.B .v4 .v9 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v8 (.B .v2 .v3 (.D .v3 .v4 .v5) (.B .v1 .v2 (.B .v8 .v9 (.B .v0 .v3 (.D .v3 .v6 .v9) (.F .v2 .v9)) (.P .v7 .v8 .v9)) (.P .v2 .v7 .v9))) (.P .v5 .v7 .v8))) (.P .v4 .v7 .v9))) (.B .v4 .v7 (.B .v4 .v9 (.B .v0 .v3 (.D .v0 .v4 .v5) (.B .v5 .v8 (.B .v1 .v2 (.D .v1 .v5 .v7) (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v0 .v5))) (.P .v6 .v7 .v8))) (.P .v6 .v7 .v9)) (.P .v6 .v7 .v9)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v5 .v8 (.D .v1 .v3 .v5) (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v4 .v6 (.B .v4 .v7 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.P .v3 .v8 .v9))) (.P .v7 .v8 .v9)) (.P .v6 .v8 .v9)) (.P .v2 .v8 .v9)))) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v4 .v6 (.B .v4 .v7 (.B .v1 .v2 (.D .v1 .v5 .v7) (.B .v8 .v9 (.B .v0 .v3 (.D .v3 .v6 .v9) (.B .v1 .v3 (.D .v3 .v4 .v8) (.F .v0 .v5))) (.P .v2 .v8 .v9))) (.P .v4 .v7 .v9)) (.P .v4 .v6 .v9))) (.B .v5 .v7 (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v5) (.B .v1 .v3 (.D .v0 .v1 .v5) (.F .v1 .v4))) (.B .v8 .v9 (.B .v0 .v3 (.B .v4 .v6 (.D .v3 .v6 .v9) (.B .v4 .v9 (.D .v3 .v5 .v9) (.P .v2 .v4 .v9))) (.F .v1 .v4)) (.P .v2 .v8 .v9))) (.P .v5 .v7 .v8)))) (.B .v5 .v7 (.B .v5 .v8 (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v1 .v5) (.B .v1 .v3 (.B .v4 .v5 (.D .v1 .v2 .v5) (.B .v4 .v6 (.D .v1 .v5 .v6) (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v4 .v6) (.P .v2 .v4 .v9)) (.P .v2 .v4 .v7)))) (.P .v2 .v3 .v9))) (.B .v1 .v2 (.B .v1 .v3 (.D .v0 .v1 .v5) (.P .v2 .v3 .v8)) (.P .v2 .v3 .v8))) (.P .v2 .v7 .v8)) (.P .v2 .v7 .v8))))))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v6 .v7) (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v2 .v3 (.D .v0 .v2 .v5) (.P .v3 .v6 .v8))) (.B .v4 .v6 (.B .v4 .v9 (.B .v0 .v2 (.D .v0 .v4 .v7) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v8 (.D .v2 .v4 .v5) (.P .v5 .v6 .v8))) (.B .v0 .v3 (.B .v5 .v8 (.B .v1 .v3 (.D .v1 .v5 .v6) (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v1 .v4) (.F .v0 .v5)) (.P .v2 .v3 .v9))) (.P .v2 .v7 .v8)) (.P .v3 .v6 .v8)))) (.B .v4 .v7 (.B .v8 .v9 (.B .v0 .v2 (.D .v2 .v7 .v9) (.B .v1 .v2 (.D .v2 .v7 .v8) (.B .v2 .v3 (.B .v4 .v5 (.D .v2 .v4 .v9) (.B .v5 .v8 (.B .v1 .v3 (.D .v1 .v5 .v6) (.F .v0 .v5)) (.P .v2 .v5 .v8))) (.P .v2 .v7 .v9)))) (.P .v6 .v8 .v9)) (.P .v6 .v7 .v9))) (.B .v4 .v7 (.B .v4 .v9 (.B .v5 .v8 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v0 .v3 (.B .v1 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v8 .v9 (.B .v0 .v2 (.D .v2 .v7 .v9) (.F .v3 .v9)) (.P .v6 .v8 .v9))) (.P .v3 .v6 .v9)) (.P .v3 .v6 .v8))) (.P .v5 .v6 .v8)) (.P .v4 .v6 .v9)) (.P .v6 .v7 .v9)))))) (.B .v0 .v2 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v0 .v3 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8))) (.B .v2 .v3 (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v9) (.P .v3 .v5 .v8)))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8))) (.P .v3 .v6 .v8)))) (.B .v0 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v7 .v9 (.D .v0 .v4 .v7) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v5 .v6) (.P .v4 .v7 .v9)) (.P .v5 .v7 .v8)))) (.B .v4 .v9 (.B .v6 .v9 (.B .v5 .v8 (.D .v3 .v5 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7)))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v4 .v6) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v2 .v4) (.B .v5 .v8 (.B .v7 .v9 (.D .v2 .v5 .v7) (.P .v4 .v6 .v9)) (.P .v5 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v2 .v3 (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v7 .v9 (.D .v0 .v4 .v7) (.F .v2 .v5))) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v2 .v4) (.B .v8 .v9 (.D .v2 .v4 .v9) (.P .v6 .v7 .v8))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v2 .v4) (.F .v0 .v3)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v5 .v8 (.B .v4 .v5 (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v9) (.B .v4 .v7 (.D .v2 .v4 .v9) (.P .v5 .v6 .v7))) (.P .v3 .v8 .v9))) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v4 .v6 (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v8 .v9 (.B .v1 .v2 (.D .v2 .v4 .v8) (.F .v0 .v9)) (.P .v3 .v8 .v9))) (.P .v4 .v5 .v6))) (.P .v3 .v4 .v5))) (.P .v3 .v5 .v8))) (.B .v6 .v9 (.B .v8 .v9 (.B .v1 .v2 (.B .v4 .v7 (.D .v1 .v7 .v9) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v4 .v5 (.B .v4 .v6 (.B .v7 .v9 (.D .v0 .v4 .v7) (.F .v2 .v5)) (.P .v3 .v4 .v6)) (.P .v4 .v5 .v7)))) (.B .v1 .v3 (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v7 .v9 (.D .v0 .v1 .v9) (.F .v0 .v9))) (.P .v2 .v5 .v7)) (.P .v2 .v5 .v7)) (.P .v2 .v3 .v5))) (.P .v3 .v6 .v8)) (.P .v3 .v6 .v8))))) (.B .v2 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v9) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.P .v3 .v5 .v8))) (.P .v2 .v5 .v8)))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8)))) (.B .v1 .v2 (.B .v0 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v8 .v9 (.D .v3 .v4 .v9) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v5 .v6) (.P .v6 .v7 .v8)) (.P .v5 .v7 .v8)))) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v4 .v6) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v2 .v4) (.F .v3 .v5)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v6 .v7 .v8)) (.P .v5 .v7 .v8)))) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v2 .v4) (.B .v8 .v9 (.D .v1 .v4 .v9) (.P .v6 .v7 .v8))) (.P .v0 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v4 .v5 (.B .v4 .v7 (.B .v4 .v9 (.D .v0 .v2 .v4) (.F .v0 .v3)) (.P .v0 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v5 .v8 (.B .v7 .v9 (.B .v4 .v7 (.D .v2 .v7 .v8) (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v8 .v9) (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v1 .v4))) (.P .v3 .v4 .v5))) (.B .v8 .v9 (.B .v4 .v7 (.D .v2 .v4 .v8) (.B .v4 .v5 (.B .v4 .v6 (.D .v3 .v4 .v9) (.P .v0 .v6 .v7)) (.P .v3 .v4 .v5))) (.P .v3 .v8 .v9))) (.P .v3 .v5 .v8)))) (.B .v5 .v8 (.B .v4 .v9 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v5 .v6 .v7))) (.P .v2 .v4 .v5))) (.B .v4 .v5 (.B .v6 .v9 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v8 .v9 (.D .v3 .v4 .v9) (.F .v1 .v4))) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v9) (.F .v3 .v5)) (.P .v2 .v8 .v9))) (.B .v4 .v6 (.B .v4 .v7 (.B .v1 .v3 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v8 .v9 (.D .v3 .v4 .v8) (.P .v2 .v8 .v9))) (.F .v0 .v9)) (.P .v4 .v5 .v7)) (.P .v2 .v4 .v5)))) (.P .v2 .v5 .v8)))) (.B .v7 .v9 (.B .v8 .v9 (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v6 .v9) (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v4 .v7 (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v4 .v5 (.B .v6 .v9 (.D .v0 .v4 .v6) (.F .v3 .v5)) (.P .v4 .v5 .v6))) (.B .v1 .v2 (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v6 .v9 (.D .v0 .v1 .v9) (.P .v3 .v6 .v8))) (.P .v2 .v3 .v8))) (.P .v2 .v4 .v7)))) (.B .v0 .v3 (.B .v1 .v2 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v4 .v5 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v0 .v9))) (.P .v3 .v5 .v6)) (.P .v3 .v5 .v6))) (.P .v2 .v3 .v5)) (.P .v2 .v3 .v8))) (.P .v2 .v7 .v8)) (.P .v2 .v7 .v8)))))) (.B .v0 .v2 (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v5 .v7 (.B .v0 .v3 (.D .v0 .v1 .v5) (.B .v1 .v3 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v8 .v9 (.B .v4 .v7 (.D .v2 .v7 .v9) (.B .v4 .v9 (.D .v2 .v7 .v9) (.P .v3 .v4 .v9))) (.P .v3 .v8 .v9))))) (.B .v8 .v9 (.B .v0 .v3 (.B .v4 .v6 (.D .v3 .v6 .v9) (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v4 .v7 (.B .v6 .v9 (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v4 .v5 (.D .v0 .v4 .v9) (.B .v5 .v8 (.B .v1 .v2 (.D .v2 .v7 .v8) (.F .v2 .v4)) (.P .v5 .v7 .v8)))) (.P .v6 .v7 .v9)) (.P .v4 .v7 .v9)))) (.B .v1 .v3 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v4 .v7 (.B .v4 .v9 (.B .v5 .v8 (.B .v1 .v2 (.D .v1 .v4 .v5) (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v0 .v1))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v9)) (.P .v6 .v7 .v9)))) (.B .v5 .v8 (.B .v1 .v2 (.B .v4 .v7 (.D .v2 .v7 .v8) (.B .v2 .v3 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v6 (.B .v4 .v9 (.D .v3 .v4 .v5) (.P .v1 .v4 .v7)) (.P .v3 .v4 .v5))) (.S 887))) (.B .v2 .v3 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.F .v2 .v4)) (.P .v0 .v1 .v7))) (.P .v0 .v1 .v3))) (.P .v3 .v5 .v8)))) (.B .v4 .v7 (.B .v4 .v9 (.B .v0 .v3 (.D .v0 .v4 .v5) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v8 (.B .v1 .v2 (.D .v1 .v4 .v5) (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v1 .v4))) (.P .v6 .v7 .v8))) (.P .v3 .v8 .v9))) (.P .v7 .v8 .v9)) (.P .v7 .v8 .v9)))))) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v7 .v9) (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.B .v0 .v3 (.D .v0 .v1 .v9) (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v5 .v8 (.B .v4 .v5 (.D .v2 .v5 .v7) (.B .v2 .v3 (.B .v4 .v7 (.D .v2 .v5 .v7) (.P .v3 .v4 .v5)) (.P .v3 .v5 .v6))) (.P .v3 .v5 .v8)))) (.B .v4 .v5 (.B .v4 .v7 (.B .v0 .v3 (.D .v0 .v4 .v9) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v8 .v9 (.B .v1 .v2 (.D .v1 .v4 .v9) (.B .v2 .v3 (.D .v2 .v4 .v9) (.F .v0 .v1))) (.P .v6 .v7 .v8))) (.B .v5 .v8 (.B .v8 .v9 (.B .v1 .v2 (.D .v2 .v7 .v8) (.B .v2 .v3 (.D .v2 .v4 .v9) (.P .v0 .v1 .v3))) (.P .v3 .v8 .v9)) (.P .v3 .v5 .v8)))) (.B .v4 .v6 (.B .v5 .v8 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v4 .v5) (.F .v0 .v1)) (.S 887)) (.P .v0 .v1 .v7)))) (.P .v5 .v7 .v8)) (.P .v5 .v6 .v7))) (.B .v4 .v6 (.B .v4 .v7 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v4 .v5) (.F .v5 .v6)) (.P .v3 .v5 .v8)) (.P .v3 .v5 .v6)))) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7)))))) (.B .v0 .v3 (.B .v5 .v9 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8)))) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v8 (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v4 .v9 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v1 .v3 (.B .v5 .v7 (.B .v4 .v5 (.D .v1 .v2 .v5) (.F .v0 .v1)) (.P .v6 .v7 .v8)) (.P .v3 .v6 .v9))) (.P .v4 .v6 .v9))) (.P .v5 .v6 .v8))) (.B .v4 .v5 (.B .v4 .v6 (.B .v7 .v9 (.D .v0 .v4 .v9) (.B .v4 .v9 (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v5 .v7 (.D .v0 .v4 .v5) (.P .v6 .v7 .v8))) (.P .v6 .v7 .v9))) (.B .v4 .v9 (.B .v5 .v7 (.B .v5 .v8 (.B .v1 .v3 (.D .v1 .v2 .v5) (.B .v2 .v3 (.D .v1 .v2 .v5) (.F .v1 .v4))) (.P .v5 .v6 .v8)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v9))) (.B .v4 .v6 (.B .v5 .v7 (.B .v4 .v9 (.D .v0 .v4 .v5) (.B .v5 .v8 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v8 .v9 (.B .v1 .v3 (.D .v3 .v6 .v8) (.F .v2 .v8)) (.P .v6 .v8 .v9))) (.P .v4 .v7 .v9)) (.P .v5 .v6 .v8))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6))))) (.B .v2 .v3 (.B .v5 .v9 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v9) (.P .v1 .v7 .v8)))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8)))) (.B .v5 .v8 (.B .v4 .v9 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v4 .v5 (.B .v5 .v7 (.D .v1 .v2 .v5) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v8 .v9 (.B .v4 .v7 (.B .v1 .v2 (.D .v2 .v4 .v8) (.B .v4 .v5 (.D .v2 .v4 .v9) (.B .v4 .v6 (.B .v1 .v3 (.D .v0 .v1 .v4) (.F .v6 .v8)) (.P .v1 .v4 .v6)))) (.B .v4 .v6 (.B .v1 .v3 (.D .v3 .v4 .v8) (.B .v4 .v5 (.D .v3 .v4 .v9) (.B .v1 .v2 (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v3 .v4 .v9)) (.P .v3 .v4 .v5)) (.P .v1 .v3 .v4)))) (.P .v4 .v6 .v9))) (.P .v6 .v8 .v9))) (.B .v4 .v5 (.B .v4 .v6 (.B .v8 .v9 (.D .v3 .v4 .v9) (.B .v1 .v2 (.B .v4 .v7 (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v4 .v9 (.D .v0 .v2 .v4) (.P .v6 .v8 .v9))) (.P .v6 .v7 .v8)) (.P .v1 .v6 .v8))) (.P .v5 .v6 .v8)) (.P .v5 .v6 .v8)))) (.P .v3 .v6 .v8))))) (.B .v0 .v3 (.B .v5 .v9 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v9) (.P .v1 .v6 .v8)))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8)))) (.P .v2 .v7 .v8)))) (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v6 .v9) (.B .v5 .v7 (.B .v1 .v2 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v6 .v9) (.B .v4 .v9 (.D .v3 .v6 .v9) (.P .v2 .v4 .v9))) (.P .v2 .v8 .v9)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v5 .v8 (.D .v1 .v3 .v5) (.B .v4 .v7 (.B .v8 .v9 (.D .v2 .v4 .v9) (.B .v1 .v3 (.B .v4 .v6 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v4 .v9 (.D .v0 .v3 .v4) (.P .v7 .v8 .v9))) (.P .v6 .v7 .v8)) (.P .v1 .v7 .v8))) (.P .v5 .v7 .v8))) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v6 .v9) (.B .v4 .v7 (.B .v1 .v2 (.D .v2 .v4 .v8) (.B .v1 .v3 (.B .v6 .v9 (.D .v0 .v3 .v6) (.P .v2 .v4 .v9)) (.P .v1 .v2 .v4))) (.P .v4 .v5 .v7))) (.P .v7 .v8 .v9))) (.P .v5 .v7 .v8))) (.P .v2 .v7 .v8)))) (.B .v1 .v2 (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v5 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v2 .v3 (.B .v4 .v5 (.B .v5 .v8 (.D .v3 .v5 .v6) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v4 .v9 (.D .v0 .v2 .v4) (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v5 .v6 .v8)))) (.P .v5 .v7 .v8))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v2 .v7 .v8)))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v4 .v9 (.B .v5 .v8 (.B .v1 .v3 (.D .v1 .v4 .v5) (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v0 .v1))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v9))) (.B .v4 .v5 (.B .v7 .v9 (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v4 .v9) (.B .v2 .v3 (.D .v2 .v4 .v9) (.F .v0 .v1))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8)) (.P .v5 .v6 .v7)))) (.B .v5 .v8 (.B .v8 .v9 (.B .v4 .v7 (.D .v2 .v7 .v8) (.B .v4 .v5 (.B .v4 .v9 (.B .v5 .v7 (.B .v2 .v3 (.D .v2 .v4 .v5) (.F .v1 .v4)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v9)) (.P .v4 .v5 .v6))) (.P .v6 .v8 .v9)) (.P .v5 .v6 .v8)))) (.B .v5 .v8 (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v6 (.D .v3 .v5 .v6) (.B .v4 .v7 (.B .v5 .v7 (.D .v0 .v5 .v6) (.P .v2 .v4 .v5)) (.P .v2 .v4 .v5)))) (.B .v8 .v9 (.B .v1 .v3 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v7 (.D .v2 .v4 .v9) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v4 .v5) (.P .v5 .v6 .v7)) (.P .v2 .v4 .v9))) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v5) (.P .v1 .v4 .v6)) (.P .v2 .v4 .v5))) (.S 955))) (.B .v2 .v3 (.B .v4 .v6 (.B .v4 .v5 (.D .v3 .v4 .v9) (.B .v4 .v9 (.D .v3 .v4 .v5) (.F .v3 .v4))) (.P .v0 .v1 .v6)) (.P .v0 .v1 .v2))) (.P .v2 .v8 .v9))) (.P .v2 .v5 .v8))))) (.B .v2 .v3 (.B .v5 .v9 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v6 (.B .v4 .v7 (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v9) (.B .v1 .v2 (.B .v1 .v3 (.D .v0 .v1 .v4) (.P .v1 .v7 .v8)) (.P .v1 .v6 .v8)))) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8)))))) (.B .v1 .v2 (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v4 .v7 (.B .v8 .v9 (.D .v2 .v7 .v8) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v6 (.D .v0 .v1 .v5) (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v4 .v5) (.F .v1 .v4)) (.P .v5 .v6 .v8)))) (.P .v3 .v8 .v9))) (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v8 .v9 (.B .v4 .v5 (.D .v2 .v5 .v8) (.B .v4 .v6 (.B .v1 .v3 (.D .v1 .v4 .v5) (.F .v2 .v5)) (.P .v4 .v7 .v9))) (.P .v0 .v7 .v9))) (.B .v8 .v9 (.B .v4 .v5 (.D .v2 .v5 .v8) (.B .v4 .v9 (.B .v1 .v3 (.B .v5 .v6 (.D .v0 .v1 .v5) (.F .v1 .v4)) (.F .v1 .v4)) (.F .v4 .v9))) (.P .v7 .v8 .v9))))) (.B .v1 .v3 (.B .v6 .v9 (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v8 .v9 (.D .v3 .v4 .v9) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))))) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v7 .v9 (.B .v5 .v6 (.C .c0 .c1 .c1 .c1 .c2 .c2 .c2 .c3 .c0 .c3) (.B .v8 .v9 (.D .v1 .v4 .v9) (.P .v6 .v7 .v8))) (.P .v4 .v7 .v9))) (.B .v5 .v6 (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v7 .v9 (.B .v8 .v9 (.D .v1 .v4 .v9) (.F .v1 .v4)) (.P .v4 .v7 .v9))) (.P .v0 .v5 .v7)) (.P .v5 .v6 .v7)))) (.B .v4 .v7 (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v2 .v4) (.B .v7 .v9 (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v5 .v6 (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v0 .v6 .v9)) (.P .v5 .v6 .v8))) (.P .v6 .v7 .v9))) (.B .v5 .v6 (.B .v5 .v8 (.D .v1 .v4 .v5) (.F .v1 .v4)) (.P .v4 .v5 .v6))) (.P .v0 .v6 .v7)))) (.B .v5 .v8 (.B .v8 .v9 (.B .v4 .v7 (.D .v2 .v4 .v8) (.B .v7 .v9 (.B .v4 .v5 (.D .v2 .v4 .v9) (.B .v4 .v6 (.B .v4 .v9 (.D .v2 .v8 .v9) (.F .v2 .v8)) (.P .v3 .v4 .v5))) (.P .v0 .v1 .v7))) (.B .v7 .v9 (.B .v4 .v7 (.D .v2 .v7 .v8) (.B .v4 .v9 (.D .v2 .v8 .v9) (.F .v1 .v4))) (.P .v3 .v8 .v9))) (.P .v3 .v5 .v8)))) (.B .v1 .v3 (.B .v5 .v8 (.B .v6 .v9 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v4 .v5 (.B .v8 .v9 (.D .v3 .v4 .v9) (.F .v1 .v4)) (.F .v3 .v8))))) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v5 .v6 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v9 (.D .v3 .v4 .v5) (.F .v3 .v5))) (.P .v0 .v1 .v6))) (.P .v2 .v8 .v9))) (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v8 .v9 (.B .v4 .v5 (.D .v3 .v5 .v8) (.F .v1 .v4)) (.P .v2 .v8 .v9))) (.P .v2 .v5 .v8))) (.P .v0 .v1 .v2)))) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.P .v0 .v2 .v7)) (.P .v0 .v3 .v6)) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_2_k0 : checkCert10 initPos10_1_2_k0 initMax10_1_2_k0 cert10_1_2_k0 = true := by decide

private def initPos10_1_2_k1 : Graph10 := ⟨Mask10.ofNat 273, Mask10.ofNat 546, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 324, Mask10.ofNat 136, Mask10.ofNat 321, Mask10.ofNat 514⟩
private def initMax10_1_2_k1 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 559, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 760, Mask10.ofNat 881, Mask10.ofNat 1010⟩
private def cert10_1_2_k1 : Cert := (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v2 .v6) (.B .v4 .v7 (.D .v1 .v6 .v7) (.B .v4 .v8 (.D .v1 .v3 .v8) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v6 .v9 (.D .v0 .v2 .v6) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v8 .v9 (.B .v4 .v5 (.D .v3 .v5 .v8) (.F .v1 .v8)) (.P .v3 .v8 .v9)))) (.P .v2 .v4 .v9)))) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v8 .v9) (.B .v5 .v9 (.D .v3 .v8 .v9) (.B .v4 .v5 (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v6 .v7) (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v8 .v9 (.D .v2 .v5 .v8) (.P .v3 .v8 .v9)))) (.P .v3 .v5 .v8)) (.P .v2 .v4 .v5)))) (.B .v4 .v5 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v6 .v7) (.B .v5 .v8 (.B .v7 .v9 (.B .v8 .v9 (.D .v0 .v3 .v8) (.F .v1 .v8)) (.P .v3 .v4 .v9)) (.P .v3 .v5 .v8))) (.P .v2 .v4 .v9))) (.P .v2 .v4 .v5))))))) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v6 .v7) (.B .v1 .v2 (.D .v1 .v7 .v8) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v4 .v8 (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v0 .v2 (.B .v0 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v5 .v6 (.B .v4 .v9 (.D .v0 .v4 .v5) (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.P .v1 .v2 .v7)))) (.B .v6 .v9 (.B .v4 .v5 (.D .v0 .v4 .v9) (.B .v5 .v7 (.D .v0 .v5 .v6) (.P .v2 .v5 .v7))) (.P .v1 .v3 .v6))))) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2))) (.B .v0 .v2 (.B .v5 .v9 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v8 (.D .v2 .v5 .v7) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v2 .v3 (.B .v0 .v3 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c3 .c2 .c3 .c1) (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v4 .v6 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v8 .v9 (.D .v2 .v4 .v9) (.P .v1 .v3 .v8)))) (.P .v1 .v4 .v6))))) (.P .v1 .v3 .v6))))) (.B .v0 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v6 (.B .v4 .v9 (.D .v0 .v4 .v5) (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v2 .v3 (.B .v5 .v8 (.C .c0 .c1 .c0 .c0 .c2 .c3 .c3 .c2 .c3 .c1) (.B .v8 .v9 (.B .v4 .v5 (.D .v2 .v4 .v9) (.F .v2 .v4)) (.P .v1 .v7 .v8))) (.P .v1 .v2 .v7))))) (.B .v6 .v9 (.B .v4 .v5 (.D .v0 .v4 .v9) (.B .v5 .v7 (.D .v0 .v5 .v6) (.B .v2 .v3 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v4 .v5) (.F .v0 .v9)) (.P .v5 .v6 .v7))) (.P .v2 .v5 .v7)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v5 .v7 (.C .c0 .c1 .c0 .c0 .c2 .c2 .c3 .c2 .c3 .c1) (.B .v7 .v9 (.B .v4 .v9 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c3 .c2 .c3 .c2) (.B .v5 .v8 (.D .v0 .v8 .v9) (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v0 .v9)))) (.P .v1 .v6 .v7))) (.B .v4 .v9 (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v5 .v7 (.B .v7 .v9 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c3 .c2 .c3 .c2) (.B .v8 .v9 (.D .v0 .v5 .v8) (.F .v0 .v5))) (.P .v4 .v5 .v6))) (.P .v1 .v4 .v6))) (.P .v1 .v3 .v6))))) (.B .v2 .v3 (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v4 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v8 .v9 (.B .v4 .v5 (.D .v2 .v4 .v9) (.B .v5 .v7 (.D .v2 .v7 .v9) (.F .v2 .v4))) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v7 .v9) (.F .v2 .v4)) (.P .v3 .v8 .v9))))) (.B .v8 .v9 (.B .v4 .v5 (.D .v2 .v4 .v9) (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v5 .v7) (.F .v2 .v4)) (.P .v3 .v5 .v8)))) (.P .v1 .v3 .v8))) (.P .v0 .v1 .v3)))) (.B .v0 .v3 (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v5 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v8 .v9 (.D .v2 .v4 .v9) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v8 (.D .v2 .v4 .v5) (.F .v0 .v2))) (.B .v7 .v9 (.B .v5 .v6 (.D .v0 .v6 .v9) (.F .v3 .v5)) (.P .v2 .v4 .v9)))))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.F .v3 .v8)) (.P .v2 .v4 .v5))))) (.P .v1 .v2 .v4)))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v2))))))) (.B .v4 .v8 (.B .v1 .v2 (.D .v1 .v3 .v8) (.B .v2 .v3 (.D .v1 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v0 .v2 (.B .v1 .v3 (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v5 .v7) (.P .v2 .v7 .v9))))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v7 .v9 (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v5 .v8 (.D .v1 .v2 .v5) (.F .v5 .v9))) (.B .v4 .v9 (.B .v8 .v9 (.D .v1 .v2 .v9) (.F .v5 .v9)) (.F .v5 .v9))) (.P .v2 .v7 .v9))) (.P .v2 .v5 .v7))) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2)))) (.B .v0 .v2 (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v6 .v9 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v0 .v3 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v5 .v7 (.D .v0 .v1 .v5) (.P .v1 .v2 .v7)))) (.P .v0 .v1 .v3)))) (.P .v2 .v7 .v9))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v1 .v3 (.B .v5 .v8 (.B .v0 .v3 (.D .v0 .v8 .v9) (.B .v4 .v5 (.D .v1 .v2 .v5) (.B .v8 .v9 (.D .v0 .v3 .v8) (.F .v0 .v5)))) (.B .v4 .v9 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v8 .v9 (.D .v1 .v2 .v9) (.F .v2 .v4))) (.B .v0 .v3 (.B .v8 .v9 (.D .v0 .v5 .v8) (.F .v2 .v4)) (.F .v0 .v9)))) (.P .v1 .v3 .v6))) (.P .v2 .v7 .v9))) (.P .v2 .v5 .v7))) (.B .v0 .v3 (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v7 .v9 (.B .v5 .v6 (.D .v0 .v6 .v9) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v1 .v3 (.B .v4 .v9 (.D .v2 .v3 .v4) (.B .v8 .v9 (.G .v9 .v3 .v5 .v2 .v8 .v0 .v4 .v6 .v1 .v7) (.P .v0 .v2 .v9))) (.P .v0 .v1 .v2))) (.P .v2 .v5 .v7))) (.P .v2 .v7 .v9))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v7 (.B .v5 .v8 (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v1 .v3 (.G .v5 .v3 .v9 .v2 .v8 .v0 .v4 .v6 .v1 .v7) (.P .v0 .v1 .v2))) (.P .v2 .v4 .v7))) (.P .v2 .v4 .v5)) (.P .v2 .v5 .v7))) (.P .v2 .v4 .v7))) (.P .v0 .v2 .v7))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v0 .v2 (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v1 .v2 (.B .v6 .v9 (.D .v2 .v3 .v6) (.B .v8 .v9 (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v2 .v3 (.B .v4 .v5 (.D .v3 .v4 .v9) (.B .v5 .v8 (.D .v3 .v4 .v5) (.P .v0 .v5 .v7))) (.S 887))) (.P .v3 .v8 .v9))) (.B .v2 .v3 (.B .v5 .v7 (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v8 .v9 (.D .v2 .v5 .v9) (.P .v1 .v3 .v8)))) (.P .v0 .v1 .v7)) (.P .v0 .v1 .v3)))) (.B .v8 .v9 (.B .v1 .v3 (.D .v3 .v6 .v8) (.B .v6 .v9 (.B .v1 .v2 (.D .v2 .v3 .v6) (.B .v2 .v3 (.B .v4 .v5 (.D .v3 .v4 .v9) (.P .v1 .v3 .v4)) (.P .v0 .v1 .v3))) (.P .v3 .v4 .v9))) (.P .v0 .v7 .v9))))) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v7 .v9) (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v1 .v3 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v6 .v8) (.P .v0 .v5 .v7)) (.P .v4 .v5 .v7))) (.B .v4 .v5 (.B .v5 .v8 (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v8 .v9 (.D .v3 .v4 .v9) (.P .v0 .v7 .v9))) (.S 887)) (.P .v0 .v1 .v7))) (.P .v3 .v5 .v8)) (.P .v3 .v4 .v5))))) (.B .v1 .v2 (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v1 .v3 (.B .v4 .v5 (.D .v1 .v5 .v8) (.B .v5 .v8 (.D .v1 .v4 .v5) (.B .v4 .v9 (.B .v8 .v9 (.D .v2 .v7 .v9) (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v2 .v5) (.F .v2 .v4)) (.P .v7 .v8 .v9))) (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v2 .v5) (.F .v2 .v5)) (.P .v4 .v7 .v9))))) (.B .v4 .v9 (.B .v8 .v9 (.D .v2 .v7 .v9) (.B .v5 .v8 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v5 .v9 (.G .v8 .v2 .v4 .v3 .v5 .v1 .v9 .v7 .v0 .v6) (.P .v3 .v8 .v9))) (.P .v3 .v8 .v9))) (.B .v4 .v5 (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v5 .v8 (.D .v2 .v3 .v5) (.B .v8 .v9 (.G .v4 .v2 .v8 .v3 .v5 .v1 .v9 .v7 .v0 .v6) (.P .v0 .v3 .v9)))) (.P .v3 .v4 .v9)) (.P .v3 .v4 .v9))))) (.B .v1 .v3 (.B .v4 .v9 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v7 .v9 (.D .v1 .v8 .v9) (.B .v5 .v8 (.B .v2 .v3 (.D .v3 .v4 .v5) (.B .v5 .v9 (.G .v2 .v8 .v4 .v7 .v1 .v5 .v9 .v3 .v0 .v6) (.P .v4 .v5 .v7))) (.P .v0 .v5 .v7)))) (.B .v7 .v9 (.B .v8 .v9 (.D .v1 .v4 .v9) (.B .v4 .v5 (.B .v5 .v8 (.D .v2 .v5 .v7) (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v2 .v9) (.F .v2 .v4)) (.P .v5 .v7 .v8))) (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v2 .v9) (.F .v2 .v8)) (.P .v4 .v5 .v7)))) (.B .v4 .v5 (.B .v5 .v9 (.B .v2 .v3 (.D .v3 .v5 .v8) (.B .v5 .v8 (.D .v2 .v3 .v5) (.B .v8 .v9 (.G .v2 .v4 .v8 .v7 .v1 .v5 .v9 .v3 .v0 .v6) (.P .v0 .v7 .v9)))) (.P .v4 .v7 .v9)) (.P .v4 .v5 .v7)))) (.B .v4 .v5 (.B .v2 .v3 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.P .v3 .v4 .v9))) (.P .v3 .v5 .v8))) (.B .v7 .v9 (.B .v5 .v8 (.D .v2 .v5 .v7) (.B .v5 .v9 (.B .v8 .v9 (.G .v8 .v2 .v4 .v3 .v9 .v1 .v5 .v7 .v0 .v6) (.P .v1 .v3 .v8)) (.P .v3 .v5 .v8))) (.S 887))) (.B .v4 .v9 (.B .v5 .v9 (.B .v2 .v3 (.D .v3 .v8 .v9) (.B .v5 .v8 (.B .v7 .v9 (.G .v4 .v2 .v8 .v3 .v9 .v1 .v5 .v7 .v0 .v6) (.S 887)) (.P .v0 .v3 .v5))) (.P .v3 .v4 .v5)) (.P .v3 .v4 .v5))))) (.B .v1 .v3 (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v2 .v3 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v7 .v9 (.B .v5 .v8 (.D .v2 .v5 .v7) (.F .v2 .v4)) (.P .v0 .v7 .v9)))) (.B .v5 .v7 (.B .v5 .v8 (.D .v1 .v2 .v5) (.F .v4 .v8)) (.B .v5 .v9 (.B .v5 .v8 (.D .v2 .v3 .v5) (.F .v1 .v8)) (.P .v2 .v5 .v7))))) (.B .v5 .v8 (.B .v8 .v9 (.D .v0 .v3 .v8) (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v3 .v4 .v5) (.F .v2 .v8))) (.F .v4 .v8))) (.B .v2 .v3 (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v5 .v7 (.B .v4 .v9 (.B .v8 .v9 (.D .v1 .v2 .v9) (.F .v2 .v4)) (.F .v2 .v8)) (.P .v0 .v5 .v7))) (.B .v5 .v7 (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v4 .v9 (.B .v8 .v9 (.D .v2 .v5 .v9) (.P .v7 .v8 .v9)) (.P .v4 .v7 .v9))) (.P .v0 .v5 .v7))) (.F .v4 .v8)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v8 .v9 (.D .v3 .v4 .v9) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v7 (.D .v1 .v2 .v5) (.F .v1 .v3))) (.P .v1 .v3 .v8)))) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v3 .v8 .v9) (.B .v5 .v7 (.B .v8 .v9 (.D .v2 .v5 .v9) (.P .v1 .v3 .v8)) (.P .v0 .v5 .v7)))) (.P .v1 .v3 .v4))) (.P .v0 .v1 .v3)))))) (.B .v2 .v3 (.B .v5 .v9 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v1 .v3 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v1 .v2 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v0 .v5 .v7))) (.P .v0 .v2 .v5))) (.P .v3 .v4 .v5)))))) (.B .v1 .v2 (.B .v4 .v5 (.B .v8 .v9 (.D .v3 .v4 .v9) (.B .v7 .v9 (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v8 .v9) (.B .v1 .v3 (.B .v5 .v6 (.C .c0 .c1 .c1 .c1 .c0 .c2 .c2 .c3 .c2 .c3) (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v2 .v9))) (.F .v2 .v9))) (.B .v5 .v6 (.B .v1 .v3 (.C .c0 .c1 .c1 .c1 .c2 .c2 .c2 .c3 .c0 .c3) (.F .v2 .v4)) (.P .v5 .v7 .v8)))) (.B .v4 .v9 (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v5 .v7 (.B .v5 .v8 (.D .v2 .v4 .v5) (.F .v2 .v4)) (.P .v0 .v1 .v7))) (.P .v0 .v7 .v9)))) (.B .v7 .v9 (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v8 (.B .v4 .v9 (.D .v2 .v8 .v9) (.B .v5 .v6 (.B .v1 .v3 (.C .c0 .c1 .c1 .c1 .c0 .c2 .c2 .c3 .c2 .c3) (.F .v2 .v8)) (.P .v4 .v5 .v7))) (.P .v0 .v5 .v7))) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v6 .v9 (.B .v1 .v3 (.D .v3 .v6 .v8) (.F .v2 .v5)) (.P .v4 .v7 .v9))) (.B .v5 .v7 (.B .v1 .v3 (.B .v5 .v6 (.D .v0 .v1 .v5) (.F .v2 .v5)) (.F .v2 .v5)) (.P .v0 .v5 .v7))))) (.B .v1 .v3 (.B .v4 .v5 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v8 .v9 (.D .v3 .v4 .v8) (.P .v0 .v2 .v9)))) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.B .v8 .v9 (.D .v3 .v6 .v8) (.P .v0 .v2 .v9)) (.P .v4 .v7 .v9)))) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v7 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.B .v8 .v9 (.D .v0 .v3 .v8) (.P .v0 .v2 .v9)) (.P .v4 .v7 .v9))) (.P .v4 .v5 .v7))) (.P .v0 .v2 .v5)))) (.P .v0 .v1 .v2)))) (.P .v0 .v2 .v7))))) (.B .v0 .v1 (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v5 .v9 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v5 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v7 (.D .v0 .v1 .v5) (.P .v2 .v4 .v7))) (.P .v2 .v3 .v4)) (.P .v0 .v2 .v7))) (.P .v2 .v4 .v7)))) (.B .v4 .v9 (.B .v0 .v3 (.D .v3 .v6 .v9) (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v8 .v9 (.B .v0 .v2 (.B .v5 .v7 (.D .v0 .v7 .v8) (.B .v2 .v3 (.B .v4 .v5 (.D .v3 .v5 .v8) (.P .v3 .v4 .v5)) (.S 887))) (.B .v2 .v3 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v5 .v7 (.B .v5 .v8 (.D .v0 .v3 .v8) (.F .v1 .v8)) (.P .v3 .v4 .v5))) (.P .v2 .v3 .v4))) (.P .v3 .v8 .v9)))) (.B .v4 .v5 (.B .v5 .v7 (.B .v1 .v3 (.D .v1 .v5 .v6) (.B .v0 .v3 (.B .v0 .v2 (.D .v0 .v1 .v5) (.B .v1 .v2 (.D .v0 .v1 .v5) (.P .v2 .v4 .v9))) (.P .v3 .v4 .v9))) (.P .v4 .v7 .v9)) (.P .v4 .v7 .v9)))))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v6 .v7) (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v4 .v5 (.B .v1 .v3 (.D .v1 .v5 .v6) (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v8 .v9 (.B .v0 .v2 (.D .v0 .v5 .v8) (.B .v2 .v3 (.D .v2 .v5 .v8) (.F .v0 .v5))) (.P .v6 .v7 .v9))) (.B .v2 .v3 (.B .v5 .v8 (.D .v1 .v2 .v5) (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v4 .v9 (.B .v8 .v9 (.D .v2 .v5 .v8) (.P .v3 .v8 .v9)) (.P .v3 .v4 .v9)))) (.P .v3 .v4 .v6)))) (.P .v4 .v6 .v7)))) (.B .v6 .v9 (.B .v5 .v9 (.B .v0 .v2 (.D .v0 .v3 .v9) (.B .v2 .v3 (.D .v0 .v3 .v9) (.B .v4 .v9 (.B .v0 .v3 (.D .v3 .v6 .v9) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v2 .v4 .v7))) (.P .v2 .v3 .v4)) (.P .v0 .v2 .v7))) (.P .v2 .v4 .v7)))) (.B .v4 .v5 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v8 (.B .v0 .v2 (.B .v7 .v9 (.D .v0 .v7 .v8) (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v8 .v9) (.P .v3 .v4 .v9)) (.S 887))) (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v7 .v9 (.B .v8 .v9 (.D .v0 .v3 .v8) (.F .v1 .v8)) (.P .v3 .v4 .v9))) (.P .v2 .v3 .v4))) (.P .v3 .v5 .v8)))) (.B .v4 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v1 .v6 .v9) (.B .v0 .v3 (.B .v0 .v2 (.D .v0 .v1 .v9) (.B .v1 .v2 (.D .v0 .v1 .v9) (.P .v2 .v4 .v5))) (.P .v3 .v4 .v5))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)))) (.B .v4 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v1 .v6 .v9) (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v5 .v8 (.B .v0 .v2 (.D .v0 .v7 .v8) (.B .v2 .v3 (.D .v2 .v8 .v9) (.F .v0 .v9))) (.P .v5 .v6 .v7))) (.B .v2 .v3 (.B .v5 .v8 (.D .v2 .v8 .v9) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v3 .v5 .v8))) (.P .v3 .v4 .v6)))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))))) (.B .v0 .v2 (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v5 .v7 (.B .v0 .v3 (.D .v0 .v1 .v5) (.B .v1 .v3 (.D .v0 .v1 .v5) (.B .v4 .v9 (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v8 .v9 (.D .v2 .v7 .v9) (.P .v3 .v8 .v9))) (.P .v3 .v4 .v9)))) (.B .v4 .v5 (.B .v4 .v9 (.B .v0 .v3 (.D .v3 .v6 .v9) (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v1 .v2 (.B .v2 .v3 (.B .v5 .v8 (.D .v3 .v4 .v5) (.B .v8 .v9 (.D .v3 .v5 .v8) (.P .v1 .v7 .v8))) (.S 887)) (.P .v0 .v1 .v7)))) (.P .v4 .v7 .v9)) (.P .v4 .v5 .v7))))) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v7 .v9) (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v4 .v5 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v8 (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v8 .v9) (.P .v3 .v4 .v9)) (.S 887)) (.P .v0 .v1 .v7))) (.P .v3 .v5 .v8)))) (.B .v4 .v9 (.B .v7 .v9 (.B .v0 .v3 (.D .v0 .v1 .v9) (.B .v1 .v3 (.D .v0 .v1 .v9) (.P .v3 .v4 .v5))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))) (.B .v4 .v5 (.B .v2 .v3 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v8 (.D .v3 .v8 .v9) (.B .v5 .v7 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v7) (.F .v2 .v4)) (.P .v6 .v7 .v9)) (.P .v5 .v6 .v7)))) (.P .v4 .v6 .v9)))) (.B .v0 .v3 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v5 .v7 (.B .v8 .v9 (.D .v0 .v5 .v8) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v1 .v2 (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v3 .v6 .v9)) (.P .v1 .v3 .v6))) (.P .v4 .v6 .v9))) (.B .v1 .v2 (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v8 (.B .v7 .v9 (.D .v0 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v3 .v5 .v6))) (.P .v4 .v6 .v7)) (.P .v2 .v5 .v7)))) (.P .v3 .v4 .v6))) (.B .v4 .v9 (.B .v7 .v9 (.B .v0 .v3 (.B .v5 .v8 (.D .v0 .v8 .v9) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v4 .v5 .v6))) (.B .v2 .v3 (.B .v5 .v8 (.D .v2 .v5 .v9) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v4 .v5 .v6))) (.P .v3 .v4 .v6))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))))) (.B .v0 .v3 (.B .v5 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7))) (.P .v2 .v4 .v5))) (.P .v2 .v4 .v7)))) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v7 .v9 (.D .v0 .v6 .v9) (.B .v4 .v5 (.B .v5 .v7 (.B .v1 .v2 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v5 .v6) (.P .v2 .v4 .v9))) (.P .v4 .v7 .v9)) (.P .v4 .v7 .v9)))) (.B .v1 .v2 (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v4 .v5 (.B .v1 .v3 (.D .v1 .v5 .v8) (.B .v8 .v9 (.B .v2 .v3 (.D .v2 .v5 .v8) (.F .v0 .v1)) (.P .v6 .v7 .v9))) (.P .v4 .v6 .v7)))) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v8 (.B .v2 .v3 (.D .v3 .v8 .v9) (.F .v0 .v1)) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))) (.B .v4 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v1 .v8 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v5 .v8 (.B .v2 .v3 (.D .v2 .v8 .v9) (.F .v0 .v1)) (.P .v4 .v5 .v6)))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)))) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v2 .v3 (.B .v5 .v8 (.D .v3 .v8 .v9) (.B .v5 .v7 (.B .v8 .v9 (.D .v2 .v5 .v8) (.F .v0 .v2)) (.P .v5 .v6 .v7))) (.P .v0 .v1 .v2))) (.P .v2 .v4 .v9))) (.P .v2 .v4 .v5))))) (.B .v2 .v3 (.B .v5 .v9 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v1 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7)) (.P .v3 .v4 .v5))) (.P .v2 .v4 .v5))))) (.B .v1 .v2 (.B .v4 .v5 (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v8 (.D .v3 .v8 .v9) (.F .v4 .v6))) (.B .v7 .v9 (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v8 (.B .v1 .v3 (.B .v5 .v6 (.C .c0 .c1 .c1 .c1 .c0 .c2 .c2 .c3 .c2 .c3) (.B .v6 .v9 (.D .v0 .v1 .v9) (.P .v4 .v6 .v7))) (.F .v1 .v8)) (.F .v5 .v8))) (.P .v0 .v7 .v9)))) (.B .v4 .v9 (.B .v5 .v8 (.D .v3 .v8 .v9) (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.B .v8 .v9 (.B .v1 .v3 (.B .v5 .v6 (.D .v0 .v1 .v5) (.F .v1 .v8)) (.F .v1 .v8)) (.F .v8 .v9))) (.P .v0 .v5 .v7))) (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v4 .v7 .v9)) (.P .v4 .v5 .v7)))) (.B .v1 .v3 (.B .v4 .v5 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v6 .v9 (.D .v3 .v4 .v6) (.P .v2 .v4 .v9))) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v3 .v6) (.P .v2 .v4 .v9)) (.P .v4 .v5 .v7))) (.P .v2 .v4 .v5))) (.P .v0 .v1 .v2)))) (.P .v0 .v2 .v7)))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_2_k1 : checkCert10 initPos10_1_2_k1 initMax10_1_2_k1 cert10_1_2_k1 = true := by decide

private def initPos10_1_2_k2 : Graph10 := ⟨Mask10.ofNat 273, Mask10.ofNat 546, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 324, Mask10.ofNat 392, Mask10.ofNat 449, Mask10.ofNat 514⟩
private def initMax10_1_2_k2 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 559, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1009, Mask10.ofNat 1010⟩
private def cert10_1_2_k2 : Cert := (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v0 .v1 (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v2 .v6) (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c3 .c1) (.B .v4 .v5 (.B .v8 .v9 (.D .v2 .v5 .v8) (.B .v4 .v9 (.B .v5 .v8 (.D .v2 .v8 .v9) (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v2 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.F .v0 .v5))) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v6 .v7) (.B .v7 .v9 (.D .v0 .v2 .v7) (.F .v0 .v5))) (.F .v0 .v9)))) (.B .v6 .v9 (.B .v5 .v6 (.D .v0 .v2 .v6) (.B .v5 .v7 (.D .v0 .v6 .v7) (.F .v1 .v8))) (.P .v2 .v4 .v9)))) (.B .v5 .v6 (.B .v5 .v7 (.B .v5 .v8 (.C .c0 .c1 .c2 .c2 .c0 .c3 .c3 .c3 .c3 .c1) (.B .v6 .v9 (.D .v0 .v2 .v6) (.B .v4 .v9 (.B .v7 .v9 (.D .v0 .v2 .v7) (.F .v1 .v8)) (.P .v2 .v4 .v9)))) (.P .v3 .v4 .v5)) (.P .v2 .v4 .v5))))))) (.P .v0 .v2 .v3)) (.P .v0 .v1 .v2)))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v1 .v3 (.D .v1 .v6 .v8) (.B .v0 .v2 (.B .v2 .v3 (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v8 .v9 (.D .v2 .v5 .v8) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v5 .v8 (.D .v2 .v8 .v9) (.F .v2 .v8))) (.B .v6 .v9 (.B .v5 .v7 (.D .v0 .v7 .v9) (.F .v2 .v5)) (.P .v3 .v4 .v9)))))) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v5 .v8 (.D .v2 .v8 .v9) (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v5 .v7) (.F .v2 .v8)) (.P .v3 .v4 .v5))))) (.P .v1 .v3 .v4))))) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2)))))) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v2 (.D .v1 .v7 .v8) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v0 .v3 (.B .v2 .v3 (.B .v4 .v8 (.D .v1 .v2 .v4) (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v8 .v9 (.D .v2 .v4 .v9) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v8 (.D .v2 .v4 .v5) (.F .v3 .v8))) (.B .v7 .v9 (.B .v5 .v6 (.D .v0 .v6 .v9) (.F .v3 .v5)) (.P .v2 .v4 .v9)))))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v5 .v9 (.D .v2 .v8 .v9) (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.F .v3 .v8)) (.P .v2 .v4 .v5))))) (.P .v1 .v2 .v4)))) (.P .v0 .v1 .v2)) (.P .v0 .v1 .v2)))))) (.B .v4 .v8 (.B .v1 .v2 (.D .v1 .v3 .v8) (.B .v1 .v3 (.D .v1 .v2 .v8) (.B .v2 .v3 (.D .v1 .v2 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v0 .v1 (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v6 .v7) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.P .v2 .v3 .v9)) (.P .v2 .v3 .v9)))) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v6 .v9 (.D .v0 .v6 .v7) (.P .v1 .v3 .v6))) (.P .v2 .v3 .v5))) (.B .v0 .v3 (.B .v5 .v7 (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v2 .v3 .v9))) (.P .v2 .v3 .v5)) (.P .v0 .v2 .v3)))) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.P .v0 .v1 .v3)) (.P .v0 .v1 .v2))))))) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v5 .v9 (.B .v4 .v5 (.D .v2 .v5 .v7) (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v2 .v5) (.P .v3 .v4 .v5))) (.P .v3 .v4 .v6)))) (.B .v4 .v5 (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v4 .v9 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v2 .v3 (.B .v5 .v8 (.D .v2 .v8 .v9) (.B .v8 .v9 (.D .v2 .v5 .v8) (.F .v2 .v8))) (.B .v0 .v1 (.B .v5 .v6 (.B .v6 .v9 (.D .v0 .v3 .v6) (.P .v2 .v3 .v9)) (.P .v2 .v3 .v5)) (.P .v0 .v1 .v3))))) (.P .v3 .v4 .v9))) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v1 .v2 (.D .v0 .v2 .v7) (.P .v1 .v3 .v4))) (.P .v3 .v4 .v9))) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v5)))))) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v9 (.D .v2 .v4 .v7) (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v7 .v9 (.D .v2 .v4 .v7) (.P .v3 .v4 .v9)))) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v4 .v7) (.B .v5 .v8 (.D .v2 .v4 .v8) (.B .v0 .v1 (.B .v5 .v9 (.D .v2 .v8 .v9) (.P .v3 .v4 .v5)) (.P .v0 .v3 .v5)))) (.B .v5 .v7 (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v3 .v4 .v9))) (.P .v3 .v4 .v5)))) (.P .v2 .v3 .v4)))) (.B .v0 .v3 (.B .v5 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.P .v2 .v4 .v5)) (.P .v2 .v4 .v7)))) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v2 .v3 (.B .v5 .v8 (.D .v2 .v8 .v9) (.B .v8 .v9 (.D .v2 .v5 .v8) (.F .v3 .v8))) (.B .v0 .v1 (.B .v5 .v7 (.B .v7 .v9 (.D .v0 .v2 .v7) (.P .v2 .v3 .v9)) (.P .v2 .v3 .v5)) (.P .v0 .v1 .v2))))) (.P .v2 .v4 .v9))) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v2 .v3 (.B .v6 .v9 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v1 .v3 (.D .v0 .v3 .v6) (.P .v1 .v2 .v4))) (.P .v2 .v4 .v9)) (.P .v2 .v4 .v7))) (.P .v2 .v4 .v5)))) (.B .v2 .v3 (.B .v5 .v9 (.B .v4 .v5 (.D .v2 .v5 .v8) (.B .v4 .v9 (.D .v2 .v8 .v9) (.B .v5 .v6 (.D .v0 .v3 .v5) (.P .v2 .v4 .v5)))) (.B .v4 .v5 (.B .v8 .v9 (.D .v2 .v5 .v8) (.B .v6 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v0 .v1 (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v7 (.D .v0 .v6 .v7) (.F .v6 .v7))) (.P .v0 .v1 .v2))) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v0 .v1 (.B .v5 .v8 (.D .v2 .v8 .v9) (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v6 .v7) (.F .v0 .v5)) (.F .v3 .v8))) (.P .v0 .v1 .v2))) (.P .v2 .v4 .v9)))) (.B .v5 .v6 (.B .v0 .v1 (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v4 .v9 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v7 (.B .v5 .v8 (.D .v2 .v4 .v5) (.B .v7 .v9 (.D .v0 .v2 .v7) (.F .v1 .v8))) (.P .v3 .v4 .v5))) (.P .v2 .v4 .v9))) (.B .v1 .v3 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v6 .v9 (.D .v0 .v3 .v6) (.P .v2 .v4 .v9))) (.P .v0 .v1 .v2))) (.P .v2 .v4 .v5)))) (.P .v2 .v3 .v4)))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_1_2_k2 : checkCert10 initPos10_1_2_k2 initMax10_1_2_k2 cert10_1_2_k2 = true := by decide

private def initPos10_3_3 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 259, Mask10.ofNat 515⟩
private def initMax10_3_3 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1011, Mask10.ofNat 1011⟩
private def cert10_3_3 : Cert := (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v0 .v2 (.B .v1 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v1 .v6 .v8) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v5 .v7 (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v8 .v9 (.D .v6 .v7 .v8) (.B .v4 .v8 (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.F .v3 .v8)) (.F .v4 .v8))))) (.P .v2 .v5 .v7)))))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v6 .v8 (.D .v1 .v7 .v8) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v5 .v6 (.B .v7 .v8 (.D .v0 .v6 .v8) (.B .v7 .v9 (.D .v0 .v6 .v9) (.B .v8 .v9 (.D .v6 .v7 .v8) (.B .v4 .v8 (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.F .v2 .v8)) (.F .v4 .v8))))) (.P .v3 .v5 .v6))))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v5 (.D .v1 .v3 .v5) (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v0 .v6 .v8) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v7 .v9 (.D .v0 .v6 .v9) (.P .v2 .v4 .v7))))) (.P .v2 .v4 .v7)))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.B .v4 .v5 (.D .v1 .v2 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.D .v0 .v7 .v9) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v6))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v2 .v3 (.B .v4 .v8 (.B .v5 .v9 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c0 .c1) (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v4 .v9) (.B .v7 .v9 (.D .v2 .v4 .v9) (.S 819))) (.B .v5 .v8 (.B .v4 .v9 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c1 .c0) (.B .v6 .v9 (.D .v2 .v6 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.S 819)))) (.P .v2 .v4 .v5)))))) (.B .v4 .v5 (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c1 .c0) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v7 .v9 (.D .v1 .v2 .v9) (.S 819)))))) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v7 .v9 (.D .v2 .v5 .v9) (.S 819))))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v8 (.D .v2 .v5 .v8) (.B .v7 .v9 (.D .v0 .v2 .v9) (.S 819))))) (.B .v0 .v1 (.B .v8 .v9 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c0 .c0) (.B .v6 .v8 (.B .v7 .v8 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c3 .c0) (.F .v2 .v9)) (.F .v6 .v8))) (.F .v0 .v1))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c1 .c0) (.B .v5 .v9 (.B .v6 .v8 (.D .v2 .v6 .v9) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v8 (.D .v2 .v7 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.S 819))))) (.P .v2 .v4 .v5))) (.P .v2 .v4 .v5)))) (.P .v0 .v2 .v3)))))) (.B .v4 .v8 (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v2 .v3 (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v4 .v9) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v5 .v8 (.D .v3 .v6 .v8) (.P .v4 .v5 .v6)))) (.P .v5 .v6 .v7)))) (.B .v1 .v2 (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v1 .v3 (.B .v1 .v0 (.M .v1) (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v0 .v2 (.B .v0 .v3 (.B .v5 .v8 (.D .v3 .v6 .v8) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v6)) (.P .v2 .v4 .v7)))) (.P .v5 .v6 .v7)))) (.P .v3 .v5 .v6))) (.B .v5 .v8 (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v2 .v8) (.P .v3 .v4 .v6)) (.S 955)))) (.P .v2 .v5 .v7)))) (.P .v2 .v5 .v7))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v2 .v3 (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v6 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v6 .v7)))) (.B .v1 .v2 (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v0 .v3 (.B .v1 .v3 (.B .v1 .v0 (.M .v1) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v0 .v2 (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v3 .v6 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v6 .v7)) (.P .v2 .v4 .v7)))) (.P .v3 .v5 .v6)) (.P .v3 .v4 .v6))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v7 .v8 (.D .v2 .v7 .v9) (.B .v7 .v9 (.B .v9 .v6 (.M .v9) (.B .v9 .v8 (.M .v9) (.P .v6 .v7 .v8))) (.P .v2 .v5 .v7)))) (.P .v2 .v5 .v7))))) (.B .v2 .v3 (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v6 .v7))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v5 .v8) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6))) (.B .v4 .v5 (.B .v8 .v9 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c0) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v9 (.D .v3 .v4 .v9) (.P .v4 .v6 .v7)))) (.B .v6 .v8 (.B .v0 .v3 (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v7 .v8 (.B .v0 .v2 (.D .v0 .v1 .v8) (.B .v1 .v2 (.D .v0 .v1 .v8) (.F .v3 .v8))) (.P .v4 .v6 .v7))) (.B .v1 .v3 (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v7 .v8 (.B .v0 .v2 (.D .v0 .v1 .v8) (.B .v1 .v2 (.D .v0 .v1 .v8) (.F .v0 .v3))) (.P .v4 .v6 .v7))) (.B .v0 .v1 (.B .v6 .v9 (.B .v7 .v8 (.B .v7 .v9 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v4 .v7) (.F .v6 .v7))) (.F .v2 .v8)) (.F .v2 .v9)) (.F .v6 .v9)) (.F .v0 .v1)))) (.B .v6 .v9 (.B .v7 .v9 (.B .v0 .v2 (.B .v0 .v3 (.D .v0 .v1 .v9) (.B .v1 .v3 (.D .v0 .v1 .v9) (.F .v6 .v8))) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v9) (.B .v1 .v3 (.D .v0 .v1 .v9) (.F .v6 .v8))) (.F .v3 .v9))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7)))) (.P .v4 .v5 .v6)))) (.B .v0 .v2 (.B .v0 .v3 (.B .v0 .v1 (.M .v0) (.B .v6 .v8 (.B .v5 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v6 .v7)))) (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v1 .v3 (.B .v4 .v5 (.B .v5 .v8 (.D .v3 .v5 .v6) (.B .v1 .v2 (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v6 .v7)) (.P .v2 .v5 .v7))) (.P .v4 .v5 .v6)) (.P .v3 .v5 .v6))) (.P .v4 .v6 .v7)))) (.P .v3 .v4 .v6)) (.P .v2 .v4 .v7))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_3_3 : checkCert10 initPos10_3_3 initMax10_3_3 cert10_3_3 = true := by decide

private def initPos10_7_7 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 836, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 263, Mask10.ofNat 519⟩
private def initMax10_7_7 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 847, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1015, Mask10.ofNat 1015⟩
private def cert10_7_7 : Cert := (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v7 (.D .v2 .v7 .v8) (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v6 .v7 (.D .v1 .v7 .v8) (.B .v6 .v8 (.D .v1 .v7 .v8) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v0 .v3 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v5 .v6 (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v8 .v9 (.D .v5 .v7 .v8) (.B .v1 .v2 (.B .v4 .v8 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c0 .c1) (.F .v3 .v9)) (.F .v1 .v2))))) (.P .v0 .v5 .v6)))) (.B .v4 .v5 (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v4 .v6 (.B .v4 .v8 (.D .v3 .v4 .v9) (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v5 .v6 (.G .v0 .v1 .v2 .v3 .v4 .v5 .v6 .v7 .v8 .v9) (.P .v1 .v3 .v6)))) (.P .v0 .v3 .v6))) (.P .v0 .v3 .v5))))))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v1 .v3 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v6 (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v0 .v2 (.B .v5 .v8 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c1 .c0) (.F .v3 .v9)) (.F .v0 .v2)))))) (.P .v3 .v4 .v6))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v4 .v6 (.B .v5 .v6 (.G .v1 .v0 .v2 .v3 .v5 .v4 .v6 .v7 .v8 .v9) (.P .v1 .v3 .v6)) (.P .v0 .v3 .v6))) (.P .v1 .v3 .v4)))))))))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v4 .v9 (.D .v1 .v7 .v9) (.B .v5 .v8 (.D .v0 .v7 .v8) (.B .v5 .v9 (.D .v0 .v7 .v9) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v5 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v0 .v1 (.B .v6 .v8 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c1 .c0) (.F .v3 .v9)) (.F .v0 .v1)))))) (.P .v3 .v4 .v5))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v4 .v5 (.B .v5 .v6 (.G .v2 .v0 .v1 .v3 .v6 .v4 .v5 .v7 .v8 .v9) (.P .v2 .v3 .v5)) (.P .v0 .v3 .v5))) (.P .v2 .v3 .v4))))))))))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v0 .v1 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v6 .v8 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c1 .c0) (.B .v6 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c1) (.B .v2 .v3 (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))) (.P .v0 .v3 .v6)))))) (.B .v4 .v6 (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v4 .v8 (.D .v3 .v4 .v9) (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v7 .v8 (.D .v4 .v7 .v9) (.B .v7 .v9 (.D .v4 .v7 .v8) (.S 887)))))) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v6 .v9 (.D .v3 .v4 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.P .v5 .v6 .v7)) (.P .v0 .v3 .v6)))))) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v5 .v6 (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v9 (.D .v1 .v3 .v9) (.P .v0 .v3 .v6))) (.P .v2 .v3 .v5)))) (.P .v2 .v3 .v4)))))))))) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c2) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c0 .c1) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v0 .v3 (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v6 (.D .v1 .v3 .v6) (.F .v1 .v2))) (.P .v0 .v3 .v5)))))) (.P .v5 .v6 .v7)))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v0 .v3 (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v6 (.D .v1 .v3 .v6) (.F .v1 .v2))) (.P .v0 .v3 .v5)))))) (.P .v5 .v6 .v7)))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v1 .v3 (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v5 .v9 (.B .v0 .v2 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c0 .c1) (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v6 .v9 (.D .v0 .v3 .v9) (.F .v0 .v2)))) (.P .v4 .v5 .v7))))) (.P .v1 .v3 .v4))))) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c2) (.P .v4 .v6 .v7))) (.B .v5 .v9 (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c1) (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v7))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_7_7 : checkCert10 initPos10_7_7 initMax10_7_7 cert10_7_7 = true := by decide

private def initPos10_15_15 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 836, Mask10.ofNat 904, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 271, Mask10.ofNat 527⟩
private def initMax10_15_15 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 847, Mask10.ofNat 911, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1023, Mask10.ofNat 1023⟩
private def cert10_15_15 : Cert := (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v4 .v7 (.D .v2 .v4 .v8) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v7 (.D .v2 .v5 .v8) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v9 (.D .v3 .v4 .v9) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v6 .v7 (.B .v4 .v8 (.D .v1 .v6 .v8) (.B .v4 .v9 (.D .v1 .v6 .v9) (.B .v5 .v8 (.D .v0 .v6 .v8) (.B .v5 .v9 (.D .v0 .v6 .v9) (.B .v8 .v9 (.D .v4 .v6 .v8) (.B .v0 .v1 (.B .v2 .v3 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c0 .c1) (.F .v2 .v3)) (.F .v0 .v1))))))) (.P .v0 .v6 .v7)))))))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v4 .v8) (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v5 .v8 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v4 .v9) (.B .v6 .v7 (.D .v1 .v6 .v8) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v5 .v7 (.B .v4 .v8 (.D .v2 .v5 .v8) (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v6 .v8 (.D .v0 .v5 .v8) (.B .v6 .v9 (.D .v0 .v5 .v9) (.B .v8 .v9 (.D .v4 .v5 .v8) (.B .v0 .v2 (.B .v1 .v3 (.C .c0 .c1 .c0 .c1 .c2 .c3 .c2 .c3 .c0 .c1) (.F .v1 .v3)) (.F .v0 .v2))))))) (.P .v0 .v5 .v7))))))))))))) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v7 (.D .v2 .v7 .v8) (.B .v5 .v8 (.D .v2 .v4 .v8) (.B .v5 .v9 (.D .v2 .v4 .v9) (.B .v6 .v7 (.D .v1 .v7 .v8) (.B .v6 .v8 (.D .v1 .v4 .v8) (.B .v6 .v9 (.D .v1 .v4 .v9) (.B .v5 .v6 (.B .v4 .v8 (.D .v3 .v5 .v8) (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v8 .v9 (.D .v4 .v5 .v8) (.B .v0 .v3 (.B .v1 .v2 (.C .c0 .c1 .c1 .c0 .c2 .c3 .c3 .c2 .c0 .c1) (.F .v1 .v2)) (.F .v0 .v3))))))) (.P .v0 .v5 .v6)))))))))))) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v7 (.D .v2 .v5 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v4 .v9 (.B .v9 .v6 (.M .v9) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))))))) (.B .v4 .v9 (.B .v9 .v5 (.M .v9) (.B .v9 .v6 (.M .v9) (.B .v9 .v7 (.M .v9) (.B .v9 .v8 (.M .v9) (.B .v5 .v6 (.D .v3 .v5 .v9) (.B .v5 .v7 (.D .v2 .v5 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.P .v4 .v5 .v6)))))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v5 .v8) (.B .v6 .v7 (.D .v0 .v6 .v8) (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v5 .v9 (.B .v9 .v6 (.M .v9) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v7))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v5 .v8) (.B .v5 .v9 (.B .v9 .v6 (.M .v9) (.P .v1 .v4 .v6)) (.P .v4 .v5 .v6)))))))) (.B .v5 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.B .v9 .v6 (.M .v9) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))) (.B .v5 .v9 (.B .v9 .v6 (.M .v9) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_15_15 : checkCert10 initPos10_15_15 initMax10_15_15 cert10_15_15 = true := by decide

private def initPos10_3_1 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 290, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 259, Mask10.ofNat 513⟩
private def initMax10_3_1 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 303, Mask10.ofNat 79, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1011, Mask10.ofNat 1009⟩
private def cert10_3_1 : Cert := (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v1 .v5) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v0 .v6 .v8) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v4 .v7) (.P .v2 .v7 .v9))))) (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v8 .v9 (.D .v6 .v7 .v8) (.F .v5 .v8))) (.P .v2 .v7 .v9))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v7 .v9 (.B .v4 .v8 (.D .v6 .v7 .v8) (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v5 .v8))) (.P .v2 .v4 .v7)))) (.P .v2 .v4 .v7))))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v4 .v6 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v8 .v9 (.D .v6 .v7 .v8) (.F .v5 .v8))) (.P .v3 .v6 .v9)))))) (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v3 .v6 .v9)))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.B .v4 .v8 (.D .v6 .v7 .v8) (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v1 .v9) (.F .v5 .v8)))) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v6)))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v2 .v3 (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v8 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c1 .c0) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v7 .v8 (.D .v2 .v4 .v8) (.S 819))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v7 .v8 (.D .v2 .v8 .v9) (.S 819))) (.P .v2 .v4 .v5)))))))) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v4 .v6 (.B .v4 .v7 (.C .c0 .c1 .c2 .c2 .c3 .c1 .c3 .c3 .c1 .c0) (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v9 (.D .v2 .v6 .v8) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v2 .v6 .v8) (.P .v2 .v5 .v9)))))) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v4 .v7 (.B .v0 .v1 (.D .v0 .v2 .v4) (.B .v5 .v9 (.D .v2 .v4 .v5) (.F .v0 .v5))) (.S 819)))) (.B .v4 .v8 (.B .v6 .v9 (.D .v2 .v6 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v3 .v8) (.P .v2 .v5 .v9))) (.S 819)))) (.P .v2 .v4 .v5)))))) (.B .v4 .v5 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v7 .v8 (.D .v2 .v5 .v8) (.B .v0 .v1 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.S 819))))) (.B .v4 .v6 (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v8 .v9 (.D .v3 .v4 .v8) (.F .v0 .v5))) (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v8) (.F .v0 .v5))) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v8 .v9) (.B .v8 .v9 (.D .v3 .v5 .v9) (.F .v0 .v5))) (.B .v7 .v9 (.B .v4 .v8 (.D .v2 .v8 .v9) (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v0 .v5))) (.S 819)))))))) (.B .v6 .v9 (.B .v7 .v9 (.B .v0 .v1 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c0 .c3) (.B .v4 .v8 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c0 .c3) (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v4 .v8)))) (.P .v3 .v5 .v9)) (.P .v2 .v5 .v9))) (.B .v4 .v6 (.B .v4 .v7 (.B .v8 .v9 (.C .c0 .c1 .c2 .c2 .c3 .c1 .c3 .c3 .c0 .c0) (.B .v0 .v1 (.B .v5 .v9 (.C .c0 .c0 .c1 .c1 .c2 .c3 .c2 .c2 .c0 .c3) (.B .v6 .v9 (.D .v1 .v2 .v6) (.P .v2 .v5 .v9))) (.B .v5 .v9 (.B .v4 .v8 (.D .v2 .v4 .v5) (.F .v8 .v9)) (.P .v0 .v2 .v5)))) (.P .v3 .v4 .v5)) (.P .v2 .v4 .v5))))) (.P .v0 .v2 .v3)))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v8 .v9) (.B .v4 .v8 (.B .v7 .v8 (.B .v8 .v9 (.M .v8) (.P .v5 .v6 .v9)) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)))) (.P .v5 .v6 .v7)))))) (.B .v1 .v2 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v4 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)))) (.P .v5 .v6 .v7)))) (.P .v3 .v5 .v6)))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v7 .v9 (.D .v1 .v2 .v9) (.P .v2 .v5 .v7))) (.P .v2 .v5 .v7))) (.B .v0 .v2 (.B .v0 .v3 (.B .v0 .v1 (.M .v0) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v1 .v2 .v7)) (.P .v1 .v3 .v6))) (.P .v2 .v3 .v5)) (.P .v2 .v3 .v5)))))) (.B .v0 .v1 (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v4 .v5 (.B .v0 .v2 (.D .v0 .v3 .v4) (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v7 .v8 (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v6 .v8) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v0 .v2 .v8) (.B .v6 .v8 (.D .v0 .v1 .v8) (.F .v1 .v4)))) (.P .v2 .v3 .v5)) (.P .v2 .v3 .v9))) (.P .v2 .v7 .v9)) (.P .v2 .v7 .v9)))) (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v2 .v3 (.B .v5 .v8 (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v4 .v7 (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v3 .v5 .v9))) (.P .v5 .v6 .v7))))) (.B .v1 .v3 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7))) (.B .v4 .v7 (.B .v5 .v9 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v1 .v4)) (.F .v2 .v4)))) (.P .v3 .v5 .v9)) (.P .v3 .v4 .v5)))) (.B .v6 .v8 (.B .v5 .v8 (.D .v0 .v3 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v5 .v7))) (.P .v4 .v5 .v7))) (.P .v3 .v5 .v6)) (.P .v2 .v5 .v7))) (.P .v3 .v6 .v9)))) (.B .v2 .v3 (.B .v5 .v8 (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v4 .v7 (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v5 .v6 .v9)) (.P .v5 .v6 .v7))))) (.B .v5 .v9 (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v4 .v7 (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v7 .v8 (.D .v2 .v7 .v9) (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v0 .v2))))) (.B .v1 .v3 (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v8 .v9 (.D .v3 .v4 .v9) (.F .v1 .v4))) (.B .v7 .v8 (.B .v8 .v9 (.B .v0 .v3 (.B .v6 .v8 (.D .v3 .v5 .v6) (.F .v3 .v4)) (.F .v6 .v7)) (.F .v8 .v9)) (.F .v7 .v8)))) (.P .v4 .v5 .v7))) (.B .v1 .v2 (.B .v6 .v8 (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v3 .v5 .v9))) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v9)) (.P .v2 .v5 .v9)))) (.B .v7 .v8 (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v6 .v8) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v5 .v8 (.D .v0 .v2 .v8) (.P .v3 .v5 .v6))) (.P .v2 .v3 .v5)) (.P .v2 .v3 .v9))) (.P .v2 .v7 .v9)) (.P .v2 .v7 .v9))))))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.B .v4 .v5 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v6 .v8 (.B .v8 .v9 (.B .v1 .v2 (.D .v1 .v7 .v8) (.B .v0 .v2 (.B .v1 .v3 (.B .v5 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v1 .v8) (.F .v1 .v4))) (.P .v2 .v3 .v5)) (.P .v2 .v3 .v9))) (.P .v3 .v6 .v9)) (.P .v3 .v6 .v9)))) (.B .v5 .v8 (.B .v8 .v9 (.D .v2 .v7 .v8) (.B .v6 .v8 (.B .v0 .v2 (.D .v0 .v3 .v8) (.B .v2 .v3 (.D .v0 .v3 .v8) (.P .v2 .v7 .v9))) (.P .v6 .v7 .v9))) (.B .v4 .v8 (.B .v6 .v8 (.B .v7 .v8 (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v7 .v9) (.P .v2 .v4 .v5))) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))))) (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v2 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v5)))) (.P .v4 .v6 .v7))) (.P .v3 .v4 .v6))) (.B .v2 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v1 .v3 (.B .v4 .v8 (.D .v3 .v5 .v8) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v5))) (.P .v5 .v6 .v7)))) (.B .v4 .v5 (.B .v6 .v9 (.B .v8 .v9 (.D .v3 .v5 .v9) (.B .v7 .v9 (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v4 .v8 (.D .v2 .v4 .v7) (.F .v1 .v9)) (.F .v2 .v9)))) (.P .v5 .v7 .v9))) (.B .v6 .v8 (.B .v7 .v8 (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v7 .v9 (.D .v2 .v5 .v7) (.P .v3 .v5 .v9))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v1 .v3 (.B .v4 .v8 (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v5)))) (.B .v4 .v8 (.B .v6 .v8 (.B .v1 .v2 (.B .v7 .v9 (.D .v1 .v7 .v8) (.B .v8 .v9 (.D .v1 .v3 .v8) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v3 .v6 .v9)) (.P .v5 .v7 .v9)))) (.B .v1 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v8 (.D .v0 .v1 .v8) (.F .v1 .v9))) (.P .v2 .v5 .v7)) (.P .v2 .v3 .v5))) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6))))) (.B .v2 .v3 (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v5)))) (.P .v4 .v6 .v7)))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v4 .v8 (.D .v3 .v5 .v8) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v5))) (.P .v5 .v6 .v7)))) (.B .v4 .v5 (.B .v6 .v9 (.B .v8 .v9 (.D .v3 .v5 .v9) (.B .v7 .v9 (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v1 .v9) (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v4 .v8 (.D .v2 .v4 .v7) (.F .v1 .v9)))) (.B .v1 .v3 (.B .v4 .v8 (.D .v3 .v4 .v6) (.F .v1 .v9)) (.B .v4 .v8 (.B .v7 .v8 (.B .v0 .v3 (.B .v6 .v8 (.D .v3 .v5 .v6) (.F .v3 .v9)) (.F .v6 .v7)) (.F .v7 .v8)) (.F .v4 .v8)))) (.P .v5 .v7 .v9))) (.B .v1 .v2 (.B .v6 .v8 (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v7 .v9 (.D .v2 .v4 .v7) (.P .v3 .v5 .v9)))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v2 .v5 .v9))) (.B .v1 .v2 (.B .v4 .v8 (.B .v6 .v8 (.B .v7 .v8 (.B .v8 .v9 (.M .v8) (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v3 .v4 .v5)))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v5))))) (.B .v4 .v8 (.B .v7 .v8 (.B .v1 .v3 (.B .v6 .v9 (.D .v1 .v6 .v8) (.B .v8 .v9 (.D .v1 .v2 .v8) (.B .v7 .v9 (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v2 .v9) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v6 .v8 (.D .v0 .v1 .v8) (.P .v3 .v4 .v6))) (.P .v2 .v3 .v4))) (.P .v5 .v6 .v9))) (.P .v2 .v7 .v9)))) (.B .v0 .v3 (.B .v1 .v2 (.B .v5 .v8 (.D .v0 .v2 .v8) (.B .v5 .v9 (.B .v6 .v8 (.D .v0 .v1 .v8) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.F .v1 .v9)) (.P .v3 .v5 .v6))) (.P .v3 .v5 .v6))) (.P .v2 .v3 .v5)) (.P .v2 .v3 .v4))) (.P .v2 .v4 .v7)) (.P .v2 .v4 .v7)))))) (.B .v0 .v2 (.B .v4 .v7 (.B .v7 .v9 (.D .v1 .v2 .v7) (.B .v5 .v8 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v2 .v7 .v8) (.B .v1 .v2 (.B .v4 .v5 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v2 .v3 (.D .v0 .v2 .v4) (.P .v3 .v6 .v9)) (.P .v3 .v5 .v9))) (.P .v5 .v6 .v9)) (.P .v1 .v6 .v9)))))) (.B .v4 .v6 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v8 .v9 (.D .v2 .v7 .v9) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v2 .v4) (.F .v0 .v1)) (.P .v3 .v6 .v9)))) (.B .v2 .v3 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v8 .v9 (.D .v2 .v4 .v8) (.F .v0 .v5))) (.F .v2 .v4))) (.P .v1 .v2 .v3)))) (.P .v3 .v5 .v9)))) (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v7 .v9) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v2 .v3 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v5 .v8) (.F .v2 .v4)) (.P .v1 .v6 .v7))) (.P .v1 .v2 .v7))) (.B .v0 .v3 (.B .v2 .v3 (.B .v4 .v5 (.B .v6 .v8 (.D .v0 .v4 .v8) (.B .v7 .v8 (.B .v4 .v8 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c3 .c2 .c2 .c3) (.B .v8 .v9 (.D .v2 .v4 .v8) (.F .v2 .v4))) (.P .v1 .v6 .v7))) (.B .v4 .v8 (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.P .v3 .v5 .v6)) (.P .v3 .v5 .v9))))) (.B .v7 .v8 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v6 .v8 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v3 .v5 .v9))) (.P .v5 .v6 .v9))) (.B .v4 .v5 (.B .v6 .v8 (.B .v0 .v3 (.D .v0 .v4 .v8) (.B .v8 .v9 (.B .v1 .v2 (.D .v1 .v7 .v8) (.B .v2 .v3 (.D .v2 .v4 .v8) (.F .v0 .v1))) (.P .v6 .v7 .v9))) (.P .v6 .v7 .v9)) (.P .v5 .v6 .v7))))))) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v4 .v6 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v2 .v8) (.B .v2 .v3 (.D .v0 .v2 .v8) (.P .v3 .v6 .v9))) (.P .v6 .v7 .v9)))) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v6)))) (.P .v4 .v6 .v7))) (.B .v2 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v6)))) (.P .v4 .v6 .v7))) (.P .v3 .v4 .v6))))) (.B .v0 .v3 (.B .v6 .v9 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v4 .v8 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v5 .v9 (.B .v2 .v3 (.D .v3 .v8 .v9) (.B .v1 .v2 (.B .v7 .v8 (.D .v0 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v1 .v3 .v6))) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))) (.B .v4 .v8 (.B .v7 .v8 (.B .v1 .v3 (.D .v1 .v6 .v8) (.B .v5 .v9 (.D .v0 .v8 .v9) (.B .v2 .v3 (.B .v6 .v8 (.D .v0 .v1 .v8) (.P .v4 .v5 .v6)) (.P .v3 .v5 .v6)))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v5 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v4 .v6 (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v7 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v2 .v3 (.B .v4 .v8 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c2 .c3 .c2 .c3) (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v2 .v9))) (.P .v1 .v2 .v7))) (.P .v5 .v7 .v9))) (.P .v5 .v6 .v7))) (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v5 .v6) (.B .v4 .v8 (.B .v2 .v3 (.D .v3 .v5 .v8) (.B .v1 .v3 (.B .v7 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v7)) (.P .v3 .v5 .v6))) (.P .v4 .v5 .v6))) (.P .v4 .v5 .v7)))) (.B .v4 .v5 (.B .v4 .v6 (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v7 .v8 (.D .v0 .v4 .v8) (.B .v1 .v2 (.B .v7 .v9 (.D .v1 .v4 .v7) (.P .v6 .v7 .v9)) (.P .v1 .v6 .v7)))) (.B .v4 .v8 (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v5 .v7) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v4 .v6 (.B .v5 .v9 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v1 .v3 (.D .v1 .v6 .v9) (.B .v2 .v3 (.B .v4 .v8 (.D .v2 .v8 .v9) (.F .v2 .v8)) (.P .v1 .v3 .v6)))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6))))) (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v4 .v8 (.B .v7 .v8 (.B .v6 .v8 (.D .v0 .v1 .v8) (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v5 .v8) (.B .v1 .v2 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v3 .v6 .v9)) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)))) (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v4 .v6) (.B .v4 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v0 .v5 .v7)) (.P .v4 .v5 .v6))) (.P .v5 .v6 .v7)))) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v8 (.B .v5 .v9 (.B .v2 .v3 (.D .v3 .v5 .v8) (.B .v7 .v9 (.B .v1 .v2 (.D .v1 .v7 .v8) (.F .v0 .v1)) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v8 (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v5 .v7) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v6))))) (.B .v4 .v5 (.B .v7 .v9 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v4 .v6 (.D .v1 .v4 .v7) (.B .v4 .v8 (.D .v2 .v4 .v7) (.B .v2 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v0 .v1)) (.P .v3 .v4 .v6)))) (.B .v2 .v3 (.B .v8 .v9 (.D .v2 .v5 .v9) (.B .v4 .v8 (.B .v5 .v9 (.D .v2 .v8 .v9) (.F .v2 .v9)) (.F .v2 .v9))) (.P .v1 .v2 .v3)))) (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v4 .v6 (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v6 .v9 (.B .v8 .v9 (.D .v3 .v4 .v8) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8))) (.P .v4 .v6 .v7)) (.P .v1 .v6 .v7))) (.S 887))) (.P .v3 .v5 .v9))) (.P .v3 .v4 .v5)))))) (.B .v0 .v3 (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v5 .v8 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v2 .v3 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v1 .v6 .v9))) (.P .v6 .v7 .v9))) (.P .v2 .v7 .v9))))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v5 (.B .v7 .v8 (.B .v2 .v3 (.D .v2 .v5 .v8) (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v4 .v8) (.F .v0 .v1)) (.P .v2 .v7 .v9))) (.P .v6 .v7 .v9)) (.P .v5 .v6 .v7)))) (.B .v1 .v3 (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v8 .v9 (.D .v3 .v6 .v9) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.F .v0 .v1)) (.P .v2 .v7 .v9)))) (.B .v2 .v3 (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v8) (.B .v4 .v7 (.B .v8 .v9 (.D .v2 .v4 .v8) (.F .v0 .v5)) (.P .v1 .v6 .v7))) (.F .v3 .v4))) (.P .v1 .v2 .v3))))) (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v7 .v8 (.B .v6 .v8 (.D .v0 .v1 .v8) (.B .v4 .v5 (.B .v8 .v9 (.B .v1 .v3 (.D .v1 .v4 .v8) (.B .v2 .v3 (.D .v2 .v4 .v8) (.F .v0 .v1))) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v7))) (.P .v5 .v7 .v9)))) (.P .v2 .v5 .v9))))) (.B .v5 .v8 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v4 .v7 (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v2 .v3 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v6 .v8 (.D .v0 .v3 .v8) (.P .v6 .v7 .v9))) (.P .v2 .v7 .v9)))) (.B .v2 .v3 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v6)))) (.P .v4 .v6 .v7))) (.P .v2 .v4 .v7)))) (.B .v1 .v2 (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v4 .v8 (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v1 .v3 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v2 .v7 .v9)) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))) (.B .v7 .v9 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v6 .v8 (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v2 .v3 (.B .v4 .v5 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v7))) (.P .v5 .v6 .v7)))) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v5 .v6) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v7)) (.P .v2 .v4 .v7))) (.B .v4 .v8 (.B .v5 .v9 (.B .v6 .v9 (.B .v2 .v3 (.D .v3 .v8 .v9) (.B .v7 .v8 (.B .v1 .v3 (.D .v1 .v6 .v8) (.F .v0 .v1)) (.P .v2 .v4 .v7))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))))) (.B .v4 .v5 (.B .v6 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v4 .v6) (.B .v4 .v8 (.D .v3 .v4 .v6) (.B .v2 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.F .v0 .v1)) (.P .v2 .v4 .v7)))) (.B .v2 .v3 (.B .v8 .v9 (.D .v3 .v5 .v9) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v8 .v9) (.F .v3 .v9)) (.F .v3 .v9))) (.P .v1 .v2 .v3)))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v2 .v3 (.B .v7 .v8 (.D .v2 .v5 .v8) (.B .v1 .v3 (.B .v4 .v7 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v6 .v7 .v8)) (.P .v6 .v7 .v8))) (.P .v4 .v6 .v7)) (.P .v1 .v6 .v7))) (.S 955))) (.P .v2 .v5 .v9))) (.P .v2 .v4 .v5))))) (.B .v2 .v3 (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v9) (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v4 .v6 (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v2 .v4) (.B .v5 .v9 (.D .v2 .v4 .v5) (.F .v0 .v5))) (.P .v6 .v7 .v9))) (.P .v6 .v7 .v9)))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v4 .v7 (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7)))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v4 .v8 (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6))) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v6))) (.P .v4 .v6 .v7))))))) (.B .v1 .v2 (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v4 .v8 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7)) (.P .v0 .v5 .v6))) (.P .v4 .v5 .v6))) (.B .v5 .v9 (.B .v4 .v8 (.D .v2 .v4 .v5) (.B .v4 .v6 (.B .v7 .v8 (.D .v2 .v7 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v0 .v1)))) (.P .v4 .v5 .v6))) (.P .v0 .v3 .v5))))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v4 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v1 .v3 (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v6 .v8 (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v4 .v5 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6))) (.P .v5 .v6 .v7))) (.B .v4 .v5 (.B .v4 .v8 (.D .v2 .v4 .v7) (.F .v0 .v1)) (.P .v0 .v3 .v5))))) (.B .v1 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v8 (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v6 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v7))) (.B .v6 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v6 .v7)))) (.P .v4 .v6 .v7)))) (.B .v4 .v8 (.B .v7 .v8 (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v6 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))) (.B .v4 .v5 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v7 .v8 (.D .v2 .v5 .v8) (.F .v0 .v2))) (.P .v3 .v5 .v9)) (.P .v3 .v4 .v5))))) (.B .v1 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v0 .v3 .v9) (.F .v0 .v3))) (.B .v6 .v9 (.B .v4 .v7 (.D .v1 .v4 .v6) (.B .v4 .v8 (.D .v3 .v4 .v6) (.F .v0 .v1))) (.P .v2 .v5 .v9)))) (.B .v4 .v6 (.B .v5 .v9 (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v4 .v7 (.B .v8 .v9 (.D .v3 .v4 .v9) (.F .v0 .v1)) (.P .v4 .v5 .v7)))))) (.P .v0 .v2 .v5)) (.P .v2 .v4 .v5))) (.F .v6 .v7)))) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v1 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v7 .v8 (.B .v6 .v8 (.D .v0 .v1 .v8) (.B .v6 .v9 (.D .v1 .v6 .v8) (.P .v3 .v6 .v9))) (.P .v0 .v2 .v7)))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v7 .v9 (.D .v1 .v7 .v8) (.P .v2 .v7 .v9))) (.P .v0 .v3 .v6))) (.B .v4 .v8 (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v2 .v4 .v7)) (.P .v3 .v4 .v6)) (.P .v2 .v4 .v7)))) (.P .v0 .v2 .v3)) (.P .v0 .v2 .v3))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_3_1 : checkCert10 initPos10_3_1 initMax10_3_1 cert10_3_1 = true := by decide

private def initPos10_7_1 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 290, Mask10.ofNat 324, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 263, Mask10.ofNat 513⟩
private def initMax10_7_1 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 303, Mask10.ofNat 335, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1015, Mask10.ofNat 1009⟩
private def cert10_7_1 : Cert := (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v4 .v6 (.B .v4 .v9 (.D .v4 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v5 .v6 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v5 .v9 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v7 (.D .v5 .v7 .v8) (.B .v4 .v8 (.D .v3 .v5 .v8) (.P .v1 .v3 .v4)))) (.P .v3 .v6 .v9)))) (.P .v3 .v6 .v9))))) (.B .v6 .v9 (.B .v4 .v7 (.D .v6 .v7 .v8) (.B .v4 .v8 (.D .v6 .v7 .v8) (.B .v0 .v2 (.B .v4 .v9 (.D .v7 .v8 .v9) (.B .v4 .v5 (.B .v5 .v6 (.D .v0 .v3 .v5) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6))) (.P .v2 .v3 .v4)))) (.B .v0 .v2 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v1 .v3 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v3 .v6 .v9)))) (.P .v3 .v4 .v6)) (.P .v1 .v3 .v6))) (.P .v0 .v3 .v6)))))))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v5 .v8 (.D .v0 .v7 .v8) (.B .v4 .v5 (.B .v4 .v9 (.D .v4 .v7 .v8) (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v6 .v9 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v4 .v7 (.D .v6 .v7 .v8) (.B .v4 .v8 (.D .v3 .v6 .v8) (.P .v2 .v3 .v4)))) (.P .v3 .v5 .v9)))) (.P .v3 .v5 .v9))))) (.B .v5 .v9 (.B .v4 .v7 (.D .v5 .v7 .v8) (.B .v4 .v8 (.D .v5 .v7 .v8) (.B .v0 .v1 (.B .v4 .v9 (.D .v7 .v8 .v9) (.B .v4 .v6 (.B .v5 .v6 (.D .v0 .v3 .v6) (.P .v3 .v4 .v5)) (.P .v3 .v4 .v5))) (.P .v1 .v3 .v4)))) (.B .v0 .v1 (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v2 .v3 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.P .v3 .v5 .v9)))) (.P .v3 .v4 .v5)) (.P .v2 .v3 .v5))) (.P .v0 .v3 .v5))))))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v5 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v2 .v4) (.B .v4 .v6 (.D .v0 .v4 .v8) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.D .v0 .v4 .v8) (.F .v0 .v5))) (.P .v1 .v7 .v9)))) (.P .v1 .v7 .v9))) (.P .v1 .v3 .v9))))) (.B .v4 .v6 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v4 .v9 (.B .v5 .v8 (.D .v0 .v4 .v8) (.B .v5 .v9 (.D .v5 .v7 .v8) (.F .v0 .v6))) (.P .v2 .v7 .v9))) (.P .v2 .v7 .v9))) (.P .v2 .v3 .v9))))) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v5 .v7 .v8) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v4 .v9 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.F .v1 .v2)) (.P .v1 .v7 .v9))) (.P .v1 .v3 .v9)))))) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v0 .v3 (.B .v5 .v8 (.B .v8 .v6 (.M .v8) (.P .v6 .v7 .v9)) (.P .v5 .v7 .v9)) (.P .v1 .v3 .v9)))))) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v4 .v9 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v7 .v9 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v8 .v9) (.F .v0 .v5)) (.F .v0 .v6)) (.P .v1 .v4 .v7))))) (.P .v1 .v4 .v7))) (.P .v1 .v3 .v4)))))))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.D .v1 .v3 .v9) (.P .v4 .v5 .v6))))) (.B .v1 .v3 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.B .v2 .v3 (.D .v1 .v3 .v9) (.B .v7 .v8 (.D .v1 .v8 .v9) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))))) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v8 .v9) (.P .v1 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v0 .v1 (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.P .v1 .v3 .v6)) (.P .v2 .v3 .v5)) (.P .v1 .v3 .v6))))))) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v4 .v6 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v4 .v7 (.B .v0 .v3 (.D .v0 .v4 .v8) (.B .v2 .v3 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v1 .v3 (.B .v0 .v2 (.D .v0 .v1 .v4) (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v0 .v1 (.B .v4 .v5 (.D .v0 .v2 .v4) (.P .v5 .v6 .v9)) (.P .v1 .v6 .v9)))) (.P .v3 .v5 .v9))) (.P .v3 .v6 .v9))) (.P .v6 .v7 .v9))))) (.B .v4 .v7 (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v7 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v9 (.M .v8) (.P .v6 .v7 .v9))) (.P .v6 .v7 .v9)))) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)))) (.P .v4 .v6 .v7))) (.B .v2 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v1 .v3 (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v3 .v4 .v5)))) (.P .v4 .v6 .v7))) (.P .v3 .v4 .v6)))))) (.B .v0 .v1 (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v4 .v5 (.B .v0 .v2 (.D .v0 .v3 .v4) (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v0 .v3 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v5 .v9 (.D .v2 .v3 .v5) (.P .v5 .v7 .v9))) (.P .v3 .v6 .v9))))) (.B .v4 .v7 (.B .v1 .v3 (.B .v0 .v2 (.D .v0 .v1 .v4) (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v8 .v9 (.D .v1 .v4 .v8) (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v0 .v3 (.B .v6 .v8 (.D .v3 .v5 .v6) (.F .v1 .v4)) (.P .v2 .v3 .v9))) (.P .v2 .v5 .v9))))) (.B .v2 .v3 (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v0 .v3 (.B .v0 .v2 (.M .v0) (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v9)))) (.P .v3 .v5 .v9))) (.P .v3 .v5 .v6))) (.B .v4 .v8 (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7)))))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.B .v4 .v5 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v6 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v8 .v9 (.D .v1 .v4 .v8) (.P .v3 .v6 .v9)))) (.P .v3 .v6 .v9)) (.P .v3 .v5 .v6)))) (.B .v4 .v8 (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))) (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v1 .v3 (.B .v6 .v8 (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v3 .v5 .v9)))) (.B .v1 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v4 .v8 (.B .v6 .v8 (.D .v3 .v5 .v8) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.B .v4 .v8 (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.P .v3 .v4 .v5)))) (.B .v0 .v3 (.B .v5 .v9 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v4 .v8 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v5 .v7)))) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v5 .v6) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7))) (.B .v4 .v5 (.B .v6 .v9 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v1 .v9) (.B .v2 .v3 (.D .v2 .v5 .v9) (.B .v1 .v3 (.B .v4 .v8 (.D .v1 .v8 .v9) (.F .v1 .v9)) (.P .v2 .v3 .v5)))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v2 .v3 (.B .v1 .v3 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.B .v7 .v9 (.D .v0 .v2 .v9) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v5 .v8) (.B .v4 .v8 (.D .v3 .v5 .v8) (.P .v4 .v5 .v6))) (.P .v5 .v6 .v7)))) (.B .v4 .v5 (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v6 .v8 (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v7))) (.B .v4 .v8 (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))) (.B .v4 .v5 (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v4 .v8 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))) (.P .v3 .v5 .v9))) (.P .v3 .v4 .v5))) (.B .v4 .v8 (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v4 .v6) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7)) (.P .v3 .v5 .v6)) (.P .v2 .v5 .v7))))) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6))))))) (.B .v0 .v2 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v4 .v7 (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v1 .v3 (.B .v6 .v9 (.D .v1 .v4 .v6) (.P .v5 .v6 .v9)) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7)))) (.B .v4 .v7 (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v2 .v4) (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v6 .v8 (.D .v0 .v4 .v8) (.B .v6 .v9 (.B .v1 .v3 (.D .v1 .v4 .v6) (.F .v2 .v4)) (.P .v1 .v6 .v9))))) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v1 .v4 .v6) (.P .v5 .v6 .v9))) (.P .v3 .v5 .v9))) (.P .v5 .v7 .v9))))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.B .v7 .v8 (.B .v8 .v9 (.B .v8 .v4 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v4 .v6 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.P .v3 .v5 .v9))) (.P .v4 .v5 .v6)))) (.P .v5 .v7 .v9)) (.P .v5 .v7 .v9)))) (.B .v5 .v9 (.B .v4 .v8 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v8 .v9) (.B .v4 .v6 (.B .v2 .v3 (.D .v3 .v4 .v5) (.B .v1 .v3 (.B .v7 .v9 (.D .v1 .v6 .v9) (.P .v5 .v6 .v7)) (.P .v3 .v5 .v6))) (.P .v4 .v5 .v6)))) (.B .v7 .v9 (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v6 .v8 (.D .v0 .v8 .v9) (.B .v4 .v6 (.B .v1 .v3 (.D .v1 .v6 .v9) (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v2 .v9)) (.P .v1 .v3 .v6))) (.P .v1 .v4 .v6)))) (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v6 .v9) (.B .v2 .v3 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v6 .v8 (.B .v6 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v6))) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v5))) (.P .v4 .v5 .v7))) (.B .v4 .v8 (.B .v7 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v6 (.B .v6 .v9 (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v3 (.D .v1 .v6 .v8) (.P .v3 .v4 .v5))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))) (.B .v0 .v3 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v1 .v2 (.B .v4 .v7 (.D .v0 .v2 .v4) (.B .v7 .v9 (.D .v2 .v4 .v7) (.B .v7 .v8 (.B .v4 .v6 (.D .v0 .v4 .v8) (.B .v6 .v8 (.D .v0 .v1 .v8) (.P .v5 .v6 .v7))) (.P .v5 .v7 .v9)))) (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v9 (.B .v2 .v3 (.D .v3 .v5 .v9) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v4 .v6) (.B .v4 .v8 (.D .v3 .v4 .v6) (.F .v0 .v1))) (.P .v1 .v3 .v6))) (.P .v5 .v6 .v9)))) (.B .v6 .v9 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v4 .v6) (.B .v4 .v8 (.D .v3 .v4 .v6) (.F .v0 .v1))) (.B .v2 .v3 (.B .v7 .v9 (.D .v2 .v5 .v9) (.F .v0 .v2)) (.P .v1 .v3 .v6))))) (.P .v2 .v5 .v9))))) (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v1 .v3 (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v7 .v8 (.B .v8 .v9 (.D .v1 .v4 .v8) (.F .v0 .v1)) (.P .v2 .v5 .v7)))) (.P .v5 .v6 .v7))) (.B .v2 .v3 (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v4 .v8 (.D .v3 .v4 .v5) (.B .v7 .v8 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v9) (.F .v0 .v2)) (.P .v4 .v5 .v7)) (.P .v1 .v4 .v7)))) (.P .v3 .v5 .v6)))) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v7 .v9 (.D .v1 .v7 .v8) (.P .v5 .v7 .v9)) (.P .v2 .v5 .v7))) (.P .v4 .v5 .v7))) (.P .v5 .v6 .v9)))) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v4 .v8 (.B .v8 .v9 (.M .v8) (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v7 .v9) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v7 .v9 (.D .v1 .v7 .v8) (.P .v1 .v7 .v9)) (.P .v2 .v3 .v5)))) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v6))) (.B .v5 .v9 (.B .v4 .v8 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v1 .v3 (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v7)) (.P .v1 .v4 .v7)) (.P .v2 .v4 .v5))) (.P .v4 .v5 .v7)))) (.B .v5 .v9 (.B .v6 .v9 (.B .v4 .v7 (.D .v7 .v8 .v9) (.B .v4 .v8 (.D .v3 .v8 .v9) (.B .v1 .v2 (.B .v7 .v8 (.D .v0 .v8 .v9) (.B .v1 .v3 (.B .v2 .v3 (.D .v0 .v3 .v9) (.P .v2 .v4 .v7)) (.P .v1 .v4 .v7))) (.P .v1 .v4 .v6)))) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))) (.B .v1 .v2 (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v6 .v8 (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v5 (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v7 .v9 (.D .v1 .v7 .v8) (.F .v0 .v2))) (.P .v5 .v6 .v7))) (.P .v5 .v6 .v9))) (.B .v4 .v5 (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v4 .v6 (.B .v7 .v9 (.D .v1 .v4 .v7) (.P .v3 .v5 .v9)) (.P .v3 .v5 .v6))) (.P .v0 .v3 .v5))))) (.B .v7 .v9 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v4 .v7) (.B .v6 .v9 (.D .v0 .v1 .v9) (.B .v4 .v8 (.B .v6 .v8 (.D .v1 .v7 .v8) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))) (.P .v3 .v4 .v5))) (.B .v4 .v5 (.B .v8 .v9 (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v2 .v3 (.B .v4 .v8 (.B .v8 .v7 (.M .v8) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7)) (.P .v3 .v4 .v6)))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v6 .v9 (.B .v4 .v8 (.D .v3 .v8 .v9) (.B .v4 .v6 (.B .v1 .v3 (.G .v5 .v6 .v0 .v7 .v1 .v2 .v8 .v3 .v4 .v9) (.B .v2 .v3 (.G .v6 .v5 .v0 .v7 .v2 .v1 .v8 .v3 .v4 .v9) (.B .v7 .v8 (.G .v0 .v5 .v6 .v3 .v8 .v1 .v2 .v7 .v4 .v9) (.S 887)))) (.P .v4 .v6 .v7))) (.P .v6 .v7 .v9))) (.P .v5 .v7 .v9))) (.B .v1 .v3 (.B .v4 .v8 (.B .v7 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v5 .v8) (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v6 .v8) (.P .v3 .v6 .v9)) (.P .v3 .v4 .v6))) (.P .v5 .v6 .v7)))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)) (.P .v3 .v4 .v5))))) (.B .v1 .v3 (.B .v4 .v6 (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v4 .v5 (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v6 .v9 (.B .v4 .v7 (.D .v1 .v4 .v6) (.B .v4 .v8 (.D .v3 .v4 .v6) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v1 .v6 .v8) (.P .v2 .v5 .v7))) (.P .v5 .v7 .v9)))) (.P .v2 .v3 .v9)))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v8 .v9 (.D .v1 .v4 .v8) (.B .v2 .v3 (.B .v5 .v9 (.D .v2 .v4 .v5) (.P .v2 .v5 .v9)) (.P .v2 .v3 .v9)))) (.B .v4 .v8 (.B .v7 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v5 .v8) (.B .v6 .v9 (.D .v1 .v6 .v8) (.P .v2 .v3 .v9))) (.P .v5 .v6 .v7)))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))) (.B .v4 .v5 (.B .v6 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v0 .v1 .v8) (.B .v4 .v7 (.B .v7 .v9 (.D .v1 .v7 .v8) (.B .v8 .v9 (.D .v1 .v4 .v8) (.P .v2 .v5 .v9))) (.P .v5 .v6 .v7))))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v5 .v9 (.D .v2 .v4 .v5) (.P .v5 .v6 .v9)) (.P .v0 .v3 .v6))) (.B .v2 .v3 (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v4 .v8 (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))) (.P .v3 .v4 .v6)))) (.B .v4 .v8 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v6))) (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.F .v0 .v3))) (.P .v4 .v5 .v6))) (.P .v2 .v4 .v5)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v5 .v9 (.B .v4 .v7 (.D .v2 .v4 .v5) (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v7 .v8 (.D .v2 .v5 .v8) (.P .v1 .v6 .v7)))) (.P .v3 .v5 .v9))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v4 .v5) (.P .v0 .v3 .v5)) (.P .v3 .v4 .v5))) (.P .v2 .v3 .v5))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_7_1 : checkCert10 initPos10_7_1 initMax10_7_1 cert10_7_1 = true := by decide

private def initPos10_15_1 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 290, Mask10.ofNat 324, Mask10.ofNat 392, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 271, Mask10.ofNat 513⟩
private def initMax10_15_1 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 303, Mask10.ofNat 335, Mask10.ofNat 399, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1023, Mask10.ofNat 1009⟩
private def cert10_15_1 : Cert := (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v5 .v8) (.B .v6 .v7 (.D .v0 .v6 .v8) (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v4 .v5 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v4 .v7 (.B .v4 .v6 (.D .v0 .v4 .v8) (.B .v4 .v9 (.D .v2 .v4 .v8) (.P .v1 .v7 .v9))) (.P .v1 .v7 .v9))))) (.B .v4 .v6 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v4 .v8) (.P .v2 .v7 .v9)) (.P .v2 .v7 .v9))))) (.B .v4 .v7 (.B .v4 .v9 (.D .v4 .v5 .v8) (.B .v5 .v9 (.D .v4 .v5 .v8) (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v5 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v6 (.M .v8) (.P .v6 .v7 .v9))) (.P .v5 .v7 .v9)))))) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v4 .v9 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v6 .v9 (.D .v3 .v6 .v8) (.F .v1 .v2))) (.P .v4 .v5 .v7)))))) (.B .v4 .v9 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v7 .v9 (.D .v5 .v8 .v9) (.P .v1 .v4 .v7))))) (.P .v1 .v4 .v7))))))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v5 .v8) (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v6 .v9 (.D .v5 .v6 .v8) (.B .v8 .v9 (.D .v2 .v5 .v8) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v4 .v9 (.D .v3 .v4 .v8) (.P .v1 .v6 .v9))) (.P .v1 .v6 .v9))))) (.B .v4 .v6 (.B .v4 .v9 (.D .v4 .v5 .v8) (.B .v5 .v9 (.D .v4 .v5 .v8) (.B .v6 .v9 (.D .v5 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v5 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.P .v1 .v6 .v9)))) (.P .v5 .v6 .v9)))))) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v6 .v9 (.D .v5 .v6 .v8) (.P .v1 .v6 .v9)))))) (.B .v4 .v9 (.B .v1 .v3 (.C .c0 .c1 .c2 .c1 .c0 .c3 .c2 .c3 .c1 .c0) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.D .v5 .v8 .v9) (.P .v1 .v4 .v6)))) (.P .v1 .v4 .v6))))))))))) (.B .v5 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v7 (.D .v0 .v6 .v8) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.P .v6 .v7 .v9)))) (.B .v4 .v7 (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v4 .v5 (.B .v5 .v9 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v7 .v9) (.B .v1 .v3 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v7 .v9 (.D .v2 .v7 .v8) (.P .v2 .v7 .v9))) (.P .v1 .v6 .v7))))) (.P .v5 .v6 .v9)) (.P .v4 .v5 .v6))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7)))))))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v5 (.B .v4 .v9 (.D .v4 .v6 .v8) (.B .v5 .v9 (.D .v5 .v6 .v8) (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v6 .v8) (.P .v2 .v5 .v9)))))) (.B .v4 .v6 (.B .v5 .v9 (.D .v5 .v6 .v8) (.B .v6 .v9 (.D .v1 .v6 .v8) (.B .v8 .v9 (.D .v1 .v6 .v8) (.P .v2 .v5 .v9)))) (.B .v4 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.D .v5 .v6 .v8) (.B .v6 .v9 (.D .v1 .v6 .v8) (.P .v2 .v5 .v9)))))) (.B .v4 .v9 (.B .v2 .v3 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c2 .c0) (.B .v5 .v9 (.D .v6 .v8 .v9) (.P .v2 .v4 .v5))) (.P .v2 .v4 .v5))))))))) (.B .v6 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v4 .v5 (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.P .v5 .v7 .v9)))) (.B .v4 .v7 (.B .v5 .v9 (.D .v4 .v5 .v8) (.B .v4 .v6 (.B .v6 .v9 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v7 .v9) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v7 .v9 (.D .v1 .v7 .v8) (.P .v1 .v7 .v9)) (.P .v2 .v5 .v7)))))) (.P .v5 .v6 .v9)) (.P .v4 .v5 .v6))) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)))))))) (.B .v7 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c3 .c0) (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v4 .v8) (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v6 .v9 (.D .v4 .v6 .v8) (.P .v5 .v6 .v9)))) (.B .v4 .v6 (.B .v5 .v9 (.D .v4 .v5 .v8) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v6 .v8) (.P .v5 .v6 .v9)) (.P .v4 .v5 .v7))) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))))) (.B .v4 .v8 (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.B .v6 .v9 (.D .v3 .v8 .v9) (.B .v7 .v9 (.D .v2 .v8 .v9) (.B .v4 .v6 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v6 .v9) (.B .v2 .v3 (.D .v3 .v4 .v5) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v4 .v7 (.D .v0 .v4 .v8) (.P .v2 .v7 .v9))) (.P .v3 .v5 .v6))))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v2 .v3 (.B .v4 .v7 (.D .v2 .v4 .v5) (.P .v0 .v6 .v7)) (.P .v3 .v6 .v9)))) (.P .v5 .v6 .v7))))) (.B .v6 .v9 (.B .v7 .v9 (.D .v1 .v8 .v9) (.B .v4 .v5 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v2 .v3 (.D .v3 .v5 .v9) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v4 .v7 (.D .v0 .v4 .v8) (.P .v1 .v7 .v9))) (.P .v3 .v5 .v6))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v4 .v6) (.P .v0 .v5 .v7)) (.P .v3 .v5 .v9)))) (.P .v5 .v6 .v7)))) (.B .v4 .v5 (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.P .v5 .v7 .v9)))) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v8) (.P .v5 .v6 .v9)) (.P .v5 .v6 .v7))) (.B .v4 .v6 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v4 .v8) (.P .v5 .v6 .v9)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6)))))) (.B .v0 .v1 (.B .v4 .v6 (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v4 .v5 (.B .v0 .v2 (.D .v0 .v3 .v4) (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v1 .v2 (.B .v4 .v9 (.D .v1 .v3 .v4) (.P .v6 .v7 .v9)) (.P .v2 .v5 .v7))))) (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v4 .v8) (.B .v5 .v9 (.D .v4 .v5 .v8) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7))))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.B .v4 .v5 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v2 .v4) (.P .v6 .v7 .v9)) (.P .v3 .v5 .v6)))) (.P .v5 .v6 .v7)))) (.B .v4 .v9 (.B .v5 .v9 (.B .v1 .v2 (.D .v2 .v3 .v9) (.B .v1 .v3 (.D .v2 .v3 .v9) (.B .v4 .v5 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v1 .v6 .v7))))) (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v3 .v9) (.B .v2 .v3 (.D .v1 .v3 .v9) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v4 .v5 (.D .v4 .v8 .v9) (.B .v5 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))))) (.B .v0 .v2 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v7 .v9 (.D .v2 .v5 .v7) (.B .v4 .v6 (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v1 .v2 (.B .v4 .v9 (.D .v1 .v3 .v4) (.P .v5 .v7 .v9)) (.P .v1 .v6 .v7)))) (.B .v4 .v7 (.B .v4 .v9 (.D .v2 .v4 .v8) (.B .v6 .v9 (.D .v4 .v6 .v8) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7))))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v1 .v2 .v7) (.B .v4 .v6 (.B .v0 .v3 (.D .v0 .v1 .v4) (.B .v1 .v3 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v2 .v4) (.P .v5 .v7 .v9)) (.P .v3 .v5 .v6)))) (.P .v5 .v6 .v7)))) (.B .v1 .v3 (.B .v4 .v9 (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v3 .v9) (.B .v2 .v3 (.D .v1 .v3 .v9) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))) (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v6 .v9) (.B .v1 .v2 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v6))) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v7 .v9 (.B .v2 .v3 (.D .v1 .v2 .v9) (.B .v5 .v9 (.D .v2 .v8 .v9) (.P .v3 .v5 .v6))) (.P .v1 .v4 .v7)) (.P .v1 .v4 .v7))))) (.B .v0 .v3 (.B .v4 .v5 (.B .v5 .v9 (.D .v2 .v3 .v5) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v4 .v6 (.B .v4 .v7 (.D .v0 .v4 .v8) (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.P .v5 .v7 .v9)))) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v2 .v4) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v2 .v4) (.P .v5 .v6 .v9)) (.P .v1 .v6 .v7))) (.P .v5 .v6 .v7))))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v4 .v7 (.B .v1 .v2 (.D .v0 .v1 .v4) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v2 .v4) (.P .v5 .v6 .v9)) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7)))) (.B .v1 .v2 (.B .v4 .v9 (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.D .v1 .v3 .v9) (.P .v0 .v5 .v6))) (.B .v5 .v9 (.B .v4 .v7 (.D .v2 .v7 .v9) (.B .v1 .v3 (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v7)) (.P .v1 .v4 .v7))) (.P .v4 .v5 .v6))) (.B .v4 .v9 (.B .v5 .v9 (.B .v1 .v3 (.D .v2 .v3 .v9) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v1 .v4 .v6))) (.P .v2 .v4 .v5)) (.P .v1 .v4 .v6))))) (.B .v1 .v2 (.B .v4 .v9 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.D .v1 .v3 .v9) (.P .v0 .v5 .v6))))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v4 .v5 (.B .v2 .v3 (.D .v0 .v2 .v4) (.B .v4 .v6 (.D .v0 .v4 .v8) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v9)))) (.B .v4 .v5 (.B .v7 .v9 (.D .v2 .v4 .v7) (.B .v4 .v6 (.B .v5 .v9 (.B .v1 .v3 (.D .v3 .v6 .v9) (.B .v2 .v3 (.D .v3 .v4 .v5) (.B .v6 .v9 (.G .v0 .v5 .v6 .v7 .v8 .v1 .v2 .v3 .v4 .v9) (.P .v6 .v7 .v9)))) (.P .v5 .v7 .v9)) (.P .v4 .v6 .v7))) (.B .v1 .v3 (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v6 .v9) (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)) (.P .v2 .v4 .v7))) (.P .v4 .v5 .v7)) (.P .v1 .v4 .v7))))) (.B .v1 .v3 (.B .v4 .v9 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.P .v2 .v4 .v5)) (.P .v2 .v5 .v7))))) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v4 .v5 (.B .v2 .v3 (.D .v0 .v3 .v4) (.B .v4 .v7 (.D .v0 .v4 .v8) (.P .v2 .v5 .v7))) (.P .v5 .v7 .v9)))) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v4 .v6) (.B .v4 .v7 (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v4 .v5) (.B .v7 .v9 (.G .v0 .v5 .v7 .v6 .v8 .v1 .v3 .v2 .v4 .v9) (.P .v6 .v7 .v9))) (.P .v5 .v6 .v9)) (.P .v4 .v6 .v7))) (.P .v1 .v4 .v6)))) (.B .v4 .v6 (.B .v4 .v7 (.B .v4 .v5 (.D .v0 .v4 .v8) (.B .v4 .v9 (.D .v1 .v4 .v8) (.B .v5 .v9 (.D .v4 .v5 .v8) (.B .v2 .v3 (.B .v6 .v9 (.B .v7 .v9 (.G .v0 .v6 .v7 .v5 .v8 .v2 .v3 .v1 .v4 .v9) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v9)) (.P .v2 .v5 .v7))))) (.B .v6 .v9 (.B .v7 .v9 (.B .v4 .v5 (.D .v4 .v7 .v8) (.B .v4 .v9 (.D .v1 .v8 .v9) (.P .v1 .v4 .v7))) (.P .v1 .v6 .v7)) (.P .v1 .v6 .v7))) (.B .v6 .v9 (.B .v7 .v9 (.B .v4 .v5 (.D .v4 .v8 .v9) (.B .v4 .v9 (.D .v1 .v8 .v9) (.P .v1 .v4 .v6))) (.P .v1 .v6 .v7)) (.P .v1 .v6 .v7)))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_15_1 : checkCert10 initPos10_15_1 initMax10_15_1 cert10_15_1 = true := by decide

private def initPos10_7_3 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 324, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 263, Mask10.ofNat 515⟩
private def initMax10_7_3 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 335, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1015, Mask10.ofNat 1011⟩
private def cert10_7_3 : Cert := (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v6 .v7 (.D .v1 .v7 .v8) (.B .v6 .v8 (.D .v1 .v7 .v8) (.B .v5 .v6 (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v8 (.D .v6 .v7 .v9) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v5 .v7 .v8) (.B .v0 .v3 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v9 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.F .v0 .v5)) (.P .v6 .v7 .v9))) (.B .v1 .v2 (.B .v4 .v6 (.D .v1 .v3 .v4) (.P .v0 .v3 .v6)) (.P .v2 .v3 .v9))))))) (.B .v4 .v5 (.B .v4 .v6 (.B .v0 .v3 (.D .v0 .v4 .v8) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v5 .v8 (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v1 .v3 .v6)) (.P .v2 .v3 .v5))))) (.P .v3 .v5 .v6)) (.P .v3 .v5 .v6))))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v4 .v6 (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v8 (.D .v6 .v7 .v9) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v0 .v2 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v1 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v9 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c0 .c1) (.P .v6 .v7 .v9))) (.P .v1 .v3 .v6))) (.B .v1 .v3 (.B .v5 .v6 (.D .v0 .v3 .v6) (.F .v1 .v4)) (.P .v2 .v3 .v9))))))) (.B .v4 .v5 (.B .v5 .v6 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v0 .v3 .v6))) (.P .v2 .v3 .v4)))) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6)))))))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v5 .v8 (.D .v0 .v7 .v8) (.B .v2 .v3 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v4 .v5 (.B .v4 .v9 (.D .v4 .v7 .v8) (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v0 .v1 (.B .v6 .v8 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c1 .c0) (.F .v6 .v8)) (.F .v0 .v1)))))) (.B .v4 .v9 (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v2 .v4 .v5)) (.P .v2 .v4 .v5))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v5 .v6 (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v8 (.D .v6 .v7 .v9) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.P .v2 .v3 .v9)))))) (.P .v2 .v3 .v5))) (.P .v2 .v3 .v4))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v1 .v3 (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v6 .v7 .v9)))) (.P .v2 .v5 .v7))))) (.B .v5 .v6 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v8 (.D .v6 .v7 .v9) (.B .v7 .v9 (.D .v6 .v7 .v8) (.S 887)))))) (.B .v5 .v8 (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v1 .v3 .v6)))) (.P .v2 .v3 .v5)))))))) (.B .v6 .v8 (.B .v4 .v8 (.D .v1 .v3 .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v5 .v8 (.D .v0 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c1) (.B .v4 .v5 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c1 .c0) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v5 .v6 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v1 .v2 (.D .v1 .v3 .v5) (.B .v6 .v9 (.D .v3 .v5 .v6) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v2 .v4 .v7)))) (.P .v2 .v3 .v4))))) (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.F .v0 .v1))) (.P .v4 .v6 .v7)))))) (.P .v4 .v5 .v7)))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v7 .v9 (.D .v0 .v6 .v9) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v6 .v7 .v9))) (.P .v2 .v4 .v7)))) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v0 .v3 .v6))) (.P .v2 .v3 .v4))))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v3 .v9) (.B .v2 .v3 (.D .v1 .v3 .v9) (.B .v1 .v3 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v7 .v8 (.D .v1 .v8 .v9) (.P .v2 .v5 .v7))) (.P .v3 .v5 .v6)))) (.P .v5 .v6 .v7)))) (.B .v5 .v9 (.B .v4 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v6 .v9 (.B .v0 .v2 (.D .v0 .v3 .v9) (.B .v2 .v3 (.D .v0 .v3 .v9) (.B .v0 .v3 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v7 .v8 (.D .v0 .v8 .v9) (.P .v2 .v4 .v7))) (.P .v3 .v4 .v6)))) (.P .v4 .v6 .v7))) (.B .v4 .v5 (.B .v7 .v9 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v2 .v3 (.D .v2 .v4 .v9) (.B .v0 .v3 (.B .v1 .v3 (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v6 .v9 (.D .v1 .v8 .v9) (.P .v5 .v6 .v7))) (.B .v6 .v9 (.B .v5 .v8 (.D .v0 .v8 .v9) (.B .v7 .v8 (.B .v0 .v1 (.B .v8 .v9 (.C .c0 .c0 .c1 .c0 .c2 .c2 .c1 .c3 .c3 .c3) (.F .v8 .v9)) (.F .v0 .v1)) (.P .v2 .v4 .v7))) (.P .v4 .v6 .v7))) (.P .v3 .v5 .v6)) (.P .v3 .v4 .v6))))) (.B .v4 .v8 (.B .v5 .v8 (.B .v8 .v7 (.M .v8) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v4 .v8 (.B .v5 .v8 (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.P .v4 .v6 .v7)))) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_7_3 : checkCert10 initPos10_7_3 initMax10_7_3 cert10_7_3 = true := by decide

private def initPos10_15_3 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 324, Mask10.ofNat 392, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 271, Mask10.ofNat 515⟩
private def initMax10_15_3 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 335, Mask10.ofNat 399, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1023, Mask10.ofNat 1011⟩
private def cert10_15_3 : Cert := (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v6 (.D .v1 .v6 .v8) (.B .v4 .v7 (.D .v1 .v7 .v8) (.B .v4 .v8 (.D .v1 .v6 .v8) (.B .v5 .v6 (.D .v0 .v6 .v8) (.B .v5 .v7 (.D .v0 .v7 .v8) (.B .v5 .v8 (.D .v0 .v6 .v8) (.B .v4 .v5 (.B .v4 .v9 (.D .v4 .v6 .v8) (.B .v5 .v9 (.D .v5 .v6 .v8) (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v6 .v8) (.B .v2 .v3 (.B .v0 .v1 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c1 .c0) (.B .v6 .v8 (.B .v8 .v7 (.M .v8) (.F .v0 .v1)) (.F .v0 .v1))) (.F .v2 .v3))))))) (.B .v4 .v9 (.B .v2 .v3 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c2 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v2 .v4 .v5))) (.P .v2 .v4 .v5))))))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v4 .v8) (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v6 .v8 (.D .v0 .v5 .v8) (.B .v6 .v9 (.D .v5 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.P .v6 .v7 .v9))))) (.B .v5 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.P .v6 .v7 .v9))) (.P .v4 .v5 .v7)))))) (.P .v2 .v5 .v7))))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v7 (.D .v2 .v7 .v9) (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v5 .v6 (.D .v0 .v5 .v8) (.B .v6 .v8 (.D .v0 .v5 .v8) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v5 .v6 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.P .v6 .v7 .v9))) (.P .v4 .v5 .v6)))))) (.P .v3 .v4 .v6)))))))))) (.B .v6 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v5 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v7 (.D .v1 .v4 .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c1) (.B .v4 .v5 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c1 .c0) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v5 .v6 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.P .v2 .v4 .v7)))) (.P .v4 .v6 .v7)))) (.P .v4 .v5 .v7))))))))) (.B .v7 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v5 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c3 .c0) (.B .v5 .v6 (.D .v0 .v5 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c3 .c1) (.B .v4 .v5 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c2 .c0) (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v4 .v7 (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.P .v3 .v5 .v6)))) (.P .v4 .v6 .v7)))) (.P .v4 .v5 .v6)))))))) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v6 .v9) (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.P .v6 .v7 .v9)))) (.B .v5 .v8 (.B .v8 .v4 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v4 .v9 (.D .v2 .v4 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v4 .v6 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.P .v6 .v7 .v9))) (.P .v4 .v5 .v6))))) (.P .v3 .v5 .v6)))))))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v3 .v9) (.B .v2 .v3 (.D .v1 .v3 .v9) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v4 .v5 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.P .v6 .v7 .v9))) (.P .v4 .v5 .v7))))) (.P .v2 .v4 .v7)))))) (.B .v6 .v9 (.B .v7 .v9 (.B .v4 .v5 (.D .v4 .v8 .v9) (.B .v4 .v8 (.D .v1 .v8 .v9) (.B .v5 .v8 (.D .v0 .v8 .v9) (.B .v5 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v6))))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_15_3 : checkCert10 initPos10_15_3 initMax10_15_3 cert10_15_3 = true := by decide

private def initPos10_15_7 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 836, Mask10.ofNat 392, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 271, Mask10.ofNat 519⟩
private def initMax10_15_7 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 847, Mask10.ofNat 399, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1023, Mask10.ofNat 1015⟩
private def cert10_15_7 : Cert := (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v4 .v5 (.D .v2 .v4 .v8) (.B .v4 .v6 (.D .v1 .v4 .v8) (.B .v5 .v7 (.D .v2 .v7 .v8) (.B .v5 .v8 (.D .v2 .v4 .v8) (.B .v5 .v9 (.D .v2 .v7 .v9) (.B .v6 .v7 (.D .v1 .v7 .v8) (.B .v6 .v8 (.D .v1 .v4 .v8) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v4 .v5 .v8) (.B .v0 .v3 (.B .v1 .v2 (.C .c0 .c1 .c1 .c0 .c2 .c3 .c3 .c2 .c0 .c1) (.F .v1 .v2)) (.F .v0 .v3))))))) (.P .v3 .v5 .v6))))))))))))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v5 .v9) (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v6 .v7 (.D .v1 .v7 .v9) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v3 .v4 .v8) (.P .v5 .v6 .v7)))))) (.P .v5 .v6 .v7))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v5 (.D .v2 .v5 .v8) (.B .v4 .v8 (.D .v2 .v5 .v8) (.B .v5 .v6 (.D .v0 .v5 .v8) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v5 .v8) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v4 .v9) (.B .v6 .v9 (.D .v0 .v7 .v9) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v5 .v8) (.B .v0 .v2 (.B .v1 .v3 (.C .c0 .c1 .c0 .c1 .c2 .c3 .c2 .c3 .c1 .c0) (.F .v0 .v5)) (.F .v0 .v2))))))) (.P .v3 .v4 .v6))))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v4 .v5 (.D .v3 .v4 .v9) (.B .v5 .v6 (.D .v3 .v6 .v9) (.B .v5 .v9 (.D .v3 .v4 .v9) (.B .v6 .v7 (.D .v1 .v6 .v8) (.B .v7 .v8 (.D .v1 .v4 .v8) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))))))))) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v6 .v7 (.D .v1 .v6 .v8) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v5 .v6 (.D .v3 .v5 .v9) (.B .v2 .v3 (.B .v6 .v9 (.D .v3 .v4 .v9) (.P .v4 .v6 .v7)) (.P .v3 .v5 .v6))))))) (.P .v4 .v5 .v7)))))))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v5 .v6 (.D .v3 .v5 .v9) (.B .v6 .v9 (.D .v3 .v4 .v9) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v6 .v7 (.B .v5 .v8 (.D .v0 .v6 .v8) (.B .v5 .v9 (.D .v0 .v7 .v9) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v6 .v8) (.B .v0 .v1 (.B .v2 .v3 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c1 .c0) (.F .v0 .v6)) (.F .v0 .v1)))))) (.P .v4 .v6 .v7))))))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v6 .v7 (.D .v0 .v6 .v8) (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v5 .v9 (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c1) (.B .v0 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7)) (.P .v3 .v4 .v6))) (.P .v4 .v5 .v7)))))))) (.B .v5 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v7 (.M .v8) (.B .v8 .v9 (.M .v8) (.B .v5 .v9 (.B .v6 .v7 (.D .v0 .v6 .v8) (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v5 .v6))))) (.B .v5 .v9 (.B .v6 .v7 (.D .v0 .v7 .v9) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c1) (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)))) (.P .v4 .v5 .v6))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_15_7 : checkCert10 initPos10_15_7 initMax10_15_7 cert10_15_7 = true := by decide

private def initPos10_3_5 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 290, Mask10.ofNat 580, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 259, Mask10.ofNat 517⟩
private def initMax10_3_5 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 303, Mask10.ofNat 591, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1011, Mask10.ofNat 1013⟩
private def cert10_3_5 : Cert := (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v6 .v7 (.D .v0 .v1 .v7) (.B .v6 .v9 (.D .v1 .v7 .v9) (.B .v4 .v5 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v6 .v8 (.B .v5 .v9 (.D .v7 .v8 .v9) (.B .v7 .v9 (.D .v1 .v7 .v8) (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v6 (.G .v5 .v8 .v2 .v3 .v4 .v0 .v9 .v7 .v1 .v6) (.P .v3 .v5 .v6))) (.P .v3 .v5 .v9)))) (.P .v3 .v6 .v8))))) (.B .v5 .v6 (.B .v7 .v8 (.D .v5 .v7 .v9) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v5 .v7 .v9) (.B .v0 .v3 (.B .v4 .v6 (.D .v0 .v1 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v7 .v8 .v9) (.F .v1 .v9)) (.F .v2 .v8))) (.B .v5 .v9 (.B .v6 .v8 (.D .v7 .v8 .v9) (.B .v4 .v6 (.B .v4 .v8 (.G .v6 .v9 .v1 .v3 .v4 .v0 .v8 .v7 .v2 .v5) (.P .v3 .v6 .v8)) (.P .v0 .v3 .v6))) (.P .v0 .v3 .v5)))))) (.P .v3 .v5 .v6))))))) (.P .v1 .v2 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v1 .v3 (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v4 .v6 (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v8 .v9 (.D .v6 .v7 .v8) (.B .v0 .v2 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v5 .v8 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c1 .c0) (.B .v6 .v8 (.D .v0 .v7 .v8) (.F .v5 .v8)))) (.B .v6 .v8 (.B .v4 .v9 (.D .v7 .v8 .v9) (.B .v5 .v9 (.D .v3 .v6 .v9) (.F .v0 .v6))) (.B .v4 .v5 (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.F .v5 .v8)) (.F .v4 .v9)) (.F .v4 .v5))))))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v8 (.D .v7 .v8 .v9) (.B .v6 .v9 (.D .v1 .v3 .v9) (.P .v3 .v4 .v6)))) (.P .v3 .v4 .v6)))))) (.P .v1 .v2 .v3)))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v7 .v9) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v4 .v5 (.B .v5 .v8 (.D .v5 .v7 .v9) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v8 .v9 (.D .v5 .v7 .v9) (.B .v0 .v1 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v5 .v9 (.D .v0 .v7 .v9) (.B .v6 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c1) (.F .v6 .v9)))) (.B .v5 .v9 (.B .v4 .v8 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v5 .v8) (.F .v0 .v5))) (.B .v4 .v6 (.B .v4 .v8 (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c2) (.F .v6 .v9)) (.F .v4 .v8)) (.F .v4 .v6))))))) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.P .v3 .v4 .v5)) (.P .v3 .v4 .v5))))) (.P .v1 .v2 .v3)))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v1 .v2 (.B .v5 .v8 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v8 (.D .v2 .v3 .v8) (.B .v0 .v3 (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c2) (.B .v7 .v8 (.D .v0 .v2 .v8) (.P .v1 .v4 .v7)))) (.P .v1 .v3 .v4)))) (.B .v6 .v9 (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v0 .v3 (.B .v7 .v8 (.D .v0 .v6 .v8) (.B .v4 .v5 (.B .v5 .v9 (.D .v1 .v3 .v5) (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v2 .v4 .v7)))) (.P .v1 .v4 .v7))) (.P .v2 .v3 .v4))))) (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v6 .v8) (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v4 .v8 (.B .v4 .v9 (.D .v5 .v7 .v9) (.B .v4 .v6 (.B .v5 .v9 (.G .v1 .v9 .v6 .v3 .v8 .v0 .v4 .v7 .v2 .v5) (.P .v0 .v3 .v5)) (.P .v2 .v3 .v4))) (.P .v1 .v3 .v4)))) (.B .v0 .v3 (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v4 .v5 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v5 .v9 (.D .v1 .v3 .v5) (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v6 .v8 (.G .v8 .v5 .v2 .v7 .v0 .v4 .v9 .v3 .v1 .v6) (.P .v6 .v7 .v8))) (.P .v5 .v7 .v9)))) (.B .v4 .v8 (.B .v5 .v9 (.B .v4 .v6 (.G .v9 .v6 .v1 .v7 .v0 .v4 .v8 .v3 .v2 .v5) (.B .v4 .v9 (.B .v6 .v8 (.D .v3 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v2 .v4 .v7))) (.P .v5 .v7 .v9)) (.P .v1 .v4 .v7)))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v4 .v7) (.B .v4 .v8 (.D .v6 .v7 .v8) (.B .v4 .v5 (.B .v4 .v9 (.B .v6 .v8 (.G .v2 .v8 .v5 .v3 .v9 .v0 .v4 .v7 .v1 .v6) (.P .v0 .v3 .v6)) (.P .v2 .v3 .v4)) (.P .v1 .v3 .v4)))) (.S 887)))))) (.P .v1 .v2 .v3)))))) (.B .v5 .v8 (.B .v4 .v8 (.D .v2 .v3 .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c2) (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v2 .v8) (.B .v2 .v3 (.D .v0 .v2 .v8) (.B .v4 .v6 (.B .v0 .v2 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c1 .c0) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v1 .v3 (.B .v6 .v8 (.D .v0 .v1 .v8) (.F .v0 .v2)) (.P .v3 .v4 .v5))) (.B .v1 .v3 (.B .v0 .v1 (.B .v4 .v5 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.F .v4 .v9)) (.F .v0 .v6)) (.F .v4 .v5)) (.F .v0 .v1)) (.P .v1 .v2 .v3)))))) (.P .v3 .v4 .v6)))) (.B .v4 .v6 (.B .v0 .v2 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c1 .c0) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v4 .v5 (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v6 .v8 (.B .v2 .v3 (.D .v0 .v3 .v8) (.B .v1 .v3 (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v1 .v2 (.B .v8 .v9 (.D .v3 .v4 .v9) (.P .v5 .v7 .v9)) (.P .v2 .v5 .v7))) (.S 887))) (.P .v6 .v7 .v8))) (.P .v4 .v5 .v7)))) (.P .v4 .v6 .v7)))))) (.B .v6 .v9 (.B .v4 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c2) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v7 .v9 (.B .v0 .v3 (.D .v0 .v1 .v9) (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c1) (.B .v7 .v8 (.D .v5 .v7 .v9) (.B .v8 .v9 (.D .v3 .v5 .v9) (.B .v1 .v2 (.B .v4 .v6 (.D .v1 .v4 .v7) (.B .v2 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v0 .v1)) (.P .v3 .v4 .v6))) (.B .v2 .v3 (.B .v0 .v2 (.B .v4 .v6 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.F .v0 .v5)) (.F .v4 .v8)) (.F .v4 .v6)) (.F .v0 .v2)) (.P .v1 .v2 .v3)))))) (.P .v3 .v4 .v5)))) (.B .v4 .v5 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c1) (.B .v7 .v8 (.D .v5 .v7 .v9) (.B .v4 .v6 (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v5 .v9 (.B .v1 .v3 (.D .v0 .v3 .v9) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v8 .v9 (.D .v3 .v4 .v8) (.P .v6 .v7 .v8)) (.P .v1 .v6 .v7))) (.S 887))) (.P .v5 .v7 .v9))) (.P .v4 .v6 .v7)))) (.P .v4 .v5 .v7))))) (.B .v0 .v1 (.B .v0 .v2 (.B .v0 .v3 (.M .v0) (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v5 .v9 (.B .v4 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v4 .v8 (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v5 .v8) (.P .v1 .v6 .v7)) (.P .v3 .v5 .v6)))) (.P .v4 .v6 .v7))) (.P .v5 .v6 .v7)))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v6 .v7) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v4 .v8 (.B .v6 .v8 (.D .v1 .v8 .v9) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v2 .v9) (.P .v3 .v4 .v5)) (.P .v3 .v5 .v6)))) (.B .v6 .v8 (.B .v7 .v8 (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v2 .v3 (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v9 (.D .v2 .v8 .v9) (.P .v3 .v4 .v5))) (.P .v3 .v4 .v5))) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v4 .v6 (.B .v7 .v9 (.D .v1 .v6 .v7) (.B .v2 .v3 (.B .v4 .v5 (.D .v0 .v3 .v4) (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v4 .v8 (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v8 (.B .v7 .v8 (.D .v1 .v2 .v8) (.P .v4 .v5 .v7)) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)))) (.B .v4 .v5 (.B .v1 .v2 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v5 .v9 (.B .v6 .v8 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v6 .v9) (.S 887))) (.P .v6 .v7 .v8)) (.P .v5 .v7 .v9))))) (.B .v5 .v9 (.B .v4 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v1 .v3 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v7 .v8 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v4 .v9)) (.P .v6 .v7 .v8)))) (.B .v0 .v3 (.B .v6 .v8 (.D .v3 .v5 .v6) (.F .v4 .v9)) (.P .v1 .v2 .v3)))) (.P .v2 .v5 .v7))) (.B .v1 .v3 (.B .v6 .v8 (.B .v5 .v9 (.D .v3 .v6 .v9) (.B .v1 .v2 (.B .v4 .v8 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v8 (.D .v0 .v1 .v8) (.P .v4 .v5 .v7))) (.P .v4 .v5 .v7)) (.P .v2 .v5 .v7))) (.P .v5 .v6 .v7)) (.P .v3 .v5 .v6))))) (.B .v6 .v8 (.B .v5 .v9 (.B .v4 .v8 (.D .v3 .v8 .v9) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v4 .v5 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v2 .v3 (.D .v3 .v5 .v8) (.P .v3 .v4 .v6))) (.P .v4 .v5 .v6)))) (.B .v7 .v8 (.B .v1 .v3 (.B .v1 .v2 (.D .v0 .v1 .v8) (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v4 .v5 (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v0 .v3 (.B .v4 .v9 (.D .v1 .v8 .v9) (.F .v1 .v9)) (.P .v3 .v4 .v6))) (.P .v4 .v5 .v6)))) (.B .v2 .v3 (.B .v4 .v5 (.D .v2 .v4 .v8) (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v1 .v8) (.B .v4 .v8 (.D .v1 .v2 .v8) (.P .v4 .v5 .v6))) (.P .v3 .v4 .v5))) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7))) (.B .v5 .v9 (.B .v7 .v9 (.B .v0 .v3 (.D .v0 .v2 .v9) (.B .v2 .v3 (.D .v0 .v2 .v9) (.P .v3 .v4 .v6))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v0 .v2 (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v1 .v2 .v9) (.P .v4 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7)))) (.B .v4 .v6 (.B .v1 .v2 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v5 .v9 (.B .v6 .v8 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v2 .v3 (.D .v3 .v5 .v8) (.S 887))) (.P .v6 .v7 .v8)) (.P .v5 .v7 .v9))))) (.B .v6 .v8 (.B .v4 .v8 (.C .c0 .c1 .c0 .c2 .c3 .c1 .c3 .c2 .c3 .c0) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v4 .v8)) (.P .v5 .v7 .v9)))) (.B .v0 .v3 (.B .v5 .v9 (.D .v3 .v5 .v6) (.F .v4 .v8)) (.P .v1 .v2 .v3)))) (.P .v1 .v6 .v7))) (.B .v2 .v3 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v4 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))) (.P .v1 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v3 .v5 .v6))))) (.B .v5 .v9 (.B .v6 .v8 (.B .v4 .v8 (.D .v3 .v8 .v9) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v4 .v6 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v6 .v9) (.P .v3 .v4 .v5))) (.P .v4 .v5 .v6)))) (.B .v7 .v9 (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v4 .v9) (.B .v4 .v9 (.D .v1 .v2 .v9) (.P .v4 .v5 .v6))) (.B .v2 .v3 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v4 .v8 (.D .v2 .v8 .v9) (.B .v0 .v3 (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v2 .v9) (.F .v2 .v8)) (.P .v1 .v4 .v6)) (.P .v1 .v3 .v4)))) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7))) (.B .v6 .v8 (.B .v7 .v8 (.B .v0 .v3 (.D .v0 .v1 .v8) (.B .v1 .v3 (.D .v0 .v1 .v8) (.P .v3 .v4 .v5))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v0 .v3 (.B .v1 .v2 (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v6 .v8 (.D .v0 .v1 .v8) (.B .v5 .v9 (.B .v4 .v9 (.D .v2 .v7 .v9) (.B .v4 .v6 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6))) (.P .v5 .v6 .v7)))) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v4 .v5 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.P .v6 .v7 .v8)) (.P .v5 .v7 .v9))) (.P .v4 .v5 .v7)))) (.B .v5 .v9 (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v1 .v3 (.B .v4 .v8 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v4 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v4 .v9 (.B .v7 .v9 (.D .v1 .v2 .v9) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6)))) (.P .v5 .v6 .v7)))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v4 .v9) (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v4 .v5 (.B .v6 .v8 (.B .v5 .v9 (.D .v0 .v8 .v9) (.F .v0 .v1)) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6)))) (.B .v4 .v5 (.B .v2 .v3 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v3 .v5 .v6) (.F .v0 .v1))) (.P .v4 .v6 .v7))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v4 .v6 (.B .v7 .v8 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v0 .v1)) (.P .v6 .v7 .v8)) (.P .v4 .v6 .v7))) (.P .v2 .v5 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))) (.B .v2 .v3 (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v4 .v6 (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v0 .v2)) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v7)))) (.P .v1 .v6 .v7))) (.B .v7 .v8 (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v0 .v8 .v9) (.F .v0 .v2)) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.D .v2 .v8 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v2 .v4)))) (.B .v5 .v9 (.B .v6 .v8 (.B .v4 .v6 (.D .v3 .v5 .v6) (.B .v4 .v8 (.D .v3 .v5 .v8) (.B .v4 .v9 (.D .v3 .v8 .v9) (.P .v1 .v2 .v4)))) (.P .v1 .v6 .v7)) (.P .v5 .v6 .v7)))) (.P .v1 .v2 .v3)))) (.B .v1 .v2 (.B .v4 .v5 (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v5 .v9 (.B .v6 .v8 (.B .v1 .v3 (.D .v3 .v6 .v9) (.F .v0 .v2)) (.P .v6 .v7 .v8)) (.P .v5 .v7 .v9)))) (.B .v2 .v3 (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v0 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7)) (.P .v3 .v4 .v6))))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v4 .v7) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v4 .v8 (.B .v6 .v8 (.D .v1 .v7 .v8) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v2 .v9) (.P .v3 .v4 .v5)) (.P .v3 .v5 .v6)))) (.B .v6 .v8 (.B .v7 .v8 (.B .v1 .v3 (.D .v0 .v1 .v8) (.B .v2 .v3 (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.F .v0 .v1)) (.P .v3 .v4 .v5))) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v1 .v3 (.B .v4 .v8 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v5 .v9 (.B .v4 .v6 (.D .v3 .v4 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v2 .v3 (.B .v4 .v9 (.B .v7 .v9 (.D .v1 .v2 .v9) (.P .v0 .v6 .v7)) (.P .v4 .v5 .v6)) (.P .v0 .v3 .v6)))) (.P .v5 .v6 .v7)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v4 .v6 (.D .v0 .v3 .v4) (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v1 .v2 .v9) (.P .v0 .v6 .v7))) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7)))) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.F .v0 .v2)) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.P .v1 .v4 .v6)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))) (.B .v4 .v6 (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v6 .v9) (.B .v4 .v5 (.B .v7 .v8 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v0 .v1)) (.P .v6 .v7 .v8)) (.P .v5 .v6 .v7))) (.P .v2 .v5 .v7))) (.P .v3 .v4 .v6)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v4 .v6 (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v0 .v2)) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v7)))) (.P .v1 .v6 .v7))) (.B .v4 .v8 (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v8) (.F .v0 .v3)) (.P .v0 .v3 .v5))) (.P .v3 .v4 .v5)) (.P .v1 .v3 .v4))) (.P .v1 .v2 .v3)))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_3_5 : checkCert10 initPos10_3_5 initMax10_3_5 cert10_3_5 = true := by decide

private def initPos10_7_9 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 290, Mask10.ofNat 324, Mask10.ofNat 648, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 263, Mask10.ofNat 521⟩
private def initMax10_7_9 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 303, Mask10.ofNat 335, Mask10.ofNat 655, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1015, Mask10.ofNat 1017⟩
private def cert10_7_9 : Cert := (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v7 (.D .v2 .v5 .v9) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v7 .v9 (.D .v2 .v5 .v9) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v6 .v9) (.B .v5 .v8 (.D .v0 .v7 .v8) (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v2 .v3 (.B .v6 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v8 .v9 (.D .v3 .v5 .v9) (.F .v2 .v9)))) (.P .v5 .v6 .v9)) (.P .v2 .v3 .v5))))) (.B .v7 .v8 (.B .v6 .v9 (.D .v4 .v8 .v9) (.B .v2 .v3 (.B .v4 .v9 (.D .v2 .v4 .v8) (.B .v5 .v8 (.D .v0 .v2 .v8) (.B .v4 .v7 (.B .v0 .v1 (.D .v0 .v2 .v4) (.B .v5 .v9 (.D .v2 .v4 .v5) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7)))) (.P .v1 .v3 .v6))) (.P .v1 .v6 .v7)))))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v5 .v8 (.D .v3 .v4 .v8) (.B .v6 .v7 (.D .v1 .v6 .v9) (.B .v7 .v9 (.D .v1 .v6 .v9) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v1 .v3 (.B .v5 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v8 .v9 (.D .v3 .v6 .v9) (.F .v1 .v9)))) (.P .v5 .v6 .v9)) (.P .v1 .v3 .v6))))) (.B .v7 .v8 (.B .v5 .v9 (.D .v4 .v8 .v9) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v4 .v8) (.B .v6 .v8 (.D .v0 .v1 .v8) (.B .v4 .v7 (.B .v0 .v2 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v1 .v4 .v6) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7)))) (.P .v2 .v3 .v5))) (.P .v2 .v5 .v7))))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v7 .v8) (.B .v4 .v8 (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v6 .v9 (.D .v5 .v8 .v9) (.B .v1 .v3 (.B .v4 .v7 (.B .v0 .v2 (.D .v2 .v3 .v7) (.B .v5 .v9 (.G .v1 .v9 .v7 .v6 .v8 .v0 .v4 .v2 .v3 .v5) (.P .v0 .v5 .v6))) (.P .v3 .v4 .v6)) (.P .v1 .v3 .v6))))) (.B .v5 .v6 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v2 .v7 .v8) (.B .v8 .v9 (.D .v2 .v7 .v8) (.F .v0 .v5))))) (.P .v1 .v3 .v4)))) (.P .v1 .v4 .v6)))))))))) (.B .v5 .v8 (.B .v4 .v8 (.D .v2 .v3 .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v7 (.D .v0 .v7 .v8) (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c3) (.B .v4 .v7 (.B .v0 .v3 (.C .c0 .c1 .c2 .c0 .c3 .c1 .c2 .c3 .c1 .c0) (.B .v6 .v9 (.D .v4 .v8 .v9) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v2 .v7 .v8) (.F .v0 .v7))))))) (.P .v4 .v5 .v6)))) (.P .v4 .v6 .v7))))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v8 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v4 .v9 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v6 .v7 (.D .v0 .v1 .v7) (.B .v7 .v9 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c2) (.B .v4 .v7 (.B .v0 .v3 (.C .c0 .c1 .c1 .c0 .c2 .c3 .c3 .c2 .c1 .c0) (.B .v5 .v9 (.D .v2 .v4 .v9) (.B .v6 .v9 (.D .v1 .v4 .v9) (.B .v8 .v9 (.D .v5 .v7 .v8) (.F .v0 .v7))))) (.P .v4 .v5 .v7))))) (.B .v4 .v9 (.B .v6 .v7 (.D .v1 .v6 .v9) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v7 .v8 (.D .v5 .v8 .v9) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.F .v1 .v2))) (.P .v1 .v4 .v7)))))) (.B .v0 .v3 (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v0 .v5 .v8) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v6 .v8 (.C .c0 .c1 .c2 .c0 .c3 .c1 .c2 .c3 .c2 .c0) (.B .v6 .v9 (.D .v6 .v7 .v8) (.F .v1 .v2)))) (.P .v1 .v4 .v7)))) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v5 .v7 .v8) (.F .v0 .v6))))) (.P .v1 .v3 .v4)))))))))) (.B .v4 .v9 (.B .v6 .v7 (.D .v1 .v6 .v9) (.B .v6 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v5 .v9 (.B .v1 .v2 (.D .v2 .v3 .v9) (.B .v1 .v3 (.D .v2 .v3 .v9) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v5 .v6 .v7)))) (.P .v5 .v6 .v7))))) (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v8 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v2 .v3 (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v3 .v7) (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v6 .v9 (.G .v2 .v9 .v7 .v5 .v8 .v0 .v4 .v1 .v3 .v6) (.P .v0 .v5 .v6)))) (.P .v3 .v4 .v5)) (.P .v2 .v3 .v5))) (.P .v2 .v4 .v5)))))) (.B .v4 .v8 (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v5 .v9 (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))) (.B .v5 .v9 (.B .v6 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v7 .v8 (.D .v0 .v8 .v9) (.B .v7 .v9 (.D .v0 .v8 .v9) (.P .v4 .v5 .v7)))) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_7_9 : checkCert10 initPos10_7_9 initMax10_7_9 cert10_7_9 = true := by decide

private def initPos10_7_11 : Graph10 := ⟨Mask10.ofNat 785, Mask10.ofNat 802, Mask10.ofNat 324, Mask10.ofNat 648, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 263, Mask10.ofNat 523⟩
private def initMax10_7_11 : Graph10 := ⟨Mask10.ofNat 799, Mask10.ofNat 815, Mask10.ofNat 335, Mask10.ofNat 655, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1015, Mask10.ofNat 1019⟩
private def cert10_7_11 : Cert := (.B .v6 .v7 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v6 (.D .v1 .v6 .v9) (.B .v4 .v7 (.D .v1 .v7 .v8) (.B .v4 .v8 (.D .v1 .v7 .v8) (.B .v4 .v9 (.D .v1 .v6 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v5 .v8 (.D .v0 .v7 .v8) (.B .v4 .v5 (.B .v5 .v9 (.D .v0 .v6 .v9) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v7 .v9 (.D .v2 .v4 .v9) (.B .v8 .v9 (.D .v4 .v6 .v9) (.B .v0 .v1 (.B .v6 .v9 (.B .v7 .v8 (.D .v4 .v8 .v9) (.F .v2 .v9)) (.F .v3 .v8)) (.F .v0 .v1)))))) (.P .v2 .v4 .v5))))) (.P .v2 .v3 .v4)))))))))) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v4 .v8) (.B .v4 .v7 (.D .v1 .v7 .v8) (.B .v4 .v8 (.D .v1 .v3 .v8) (.B .v4 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c0) (.B .v5 .v7 (.D .v0 .v7 .v8) (.B .v5 .v8 (.D .v0 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c1) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v6 (.D .v3 .v6 .v8) (.P .v4 .v5 .v7)))))) (.P .v4 .v5 .v7))))))))) (.B .v7 .v9 (.B .v4 .v5 (.D .v2 .v4 .v9) (.B .v4 .v6 (.D .v1 .v6 .v9) (.B .v4 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c3) (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v5 .v6 (.D .v0 .v6 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c3) (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v7 (.D .v2 .v7 .v8) (.P .v4 .v5 .v6)))))) (.P .v4 .v5 .v6))))))))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v4 .v7 (.D .v2 .v4 .v9) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v7 (.D .v2 .v5 .v9) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.P .v5 .v6 .v7))) (.B .v4 .v9 (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v5 .v8 (.D .v3 .v4 .v8) (.B .v5 .v7 (.B .v4 .v7 (.D .v2 .v7 .v9) (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v8 (.D .v6 .v7 .v9) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v0 .v2 (.B .v1 .v3 (.C .c0 .c1 .c0 .c1 .c2 .c3 .c2 .c3 .c0 .c1) (.F .v0 .v5)) (.F .v0 .v2))))))) (.B .v7 .v8 (.B .v1 .v3 (.D .v1 .v4 .v8) (.B .v5 .v9 (.D .v4 .v8 .v9) (.P .v2 .v3 .v5))) (.P .v2 .v5 .v7))))))))) (.B .v4 .v8 (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v5 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c1) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v1 .v3 (.C .c0 .c1 .c2 .c1 .c0 .c3 .c2 .c3 .c0 .c1) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v7 (.D .v2 .v7 .v9) (.B .v4 .v9 (.D .v2 .v5 .v9) (.P .v4 .v5 .v6)))))))) (.P .v5 .v6 .v7))))) (.B .v0 .v1 (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v4 .v9 (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v4 .v5 .v7)))) (.P .v4 .v6 .v7)))) (.B .v0 .v2 (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v5 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v4 .v5 .v7)))) (.P .v4 .v6 .v7)))) (.B .v1 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v5 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v4 .v5 .v7)))) (.P .v4 .v6 .v7)))) (.B .v2 .v3 (.B .v4 .v7 (.D .v1 .v2 .v4) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v4 .v9 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.P .v4 .v5 .v7)))) (.P .v4 .v6 .v7)))) (.B .v4 .v9 (.B .v5 .v7 (.D .v2 .v5 .v9) (.B .v5 .v8 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v3 .v9) (.B .v4 .v7 (.B .v5 .v6 (.B .v1 .v2 (.C .c0 .c1 .c1 .c2 .c0 .c3 .c3 .c2 .c1 .c0) (.B .v6 .v9 (.D .v6 .v7 .v8) (.F .v1 .v2))) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v7))))) (.B .v0 .v3 (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v4 .v7 (.B .v5 .v8 (.C .c0 .c1 .c2 .c0 .c3 .c1 .c2 .c3 .c1 .c0) (.B .v5 .v9 (.D .v2 .v4 .v9) (.B .v5 .v6 (.B .v1 .v2 (.C .c0 .c1 .c1 .c0 .c2 .c3 .c3 .c2 .c1 .c0) (.B .v6 .v9 (.D .v6 .v7 .v8) (.F .v1 .v2))) (.P .v4 .v5 .v6)))) (.P .v4 .v6 .v7))) (.B .v4 .v7 (.B .v5 .v7 (.D .v2 .v7 .v9) (.B .v5 .v9 (.D .v2 .v4 .v9) (.B .v5 .v6 (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v8 (.D .v6 .v7 .v9) (.F .v0 .v3))) (.P .v4 .v5 .v6)))) (.P .v2 .v3 .v4))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_7_11 : checkCert10 initPos10_7_11 initMax10_7_11 cert10_7_11 = true := by decide

private def initPos10_3_4 : Graph10 := ⟨Mask10.ofNat 273, Mask10.ofNat 290, Mask10.ofNat 580, Mask10.ofNat 136, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 259, Mask10.ofNat 516⟩
private def initMax10_3_4 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 303, Mask10.ofNat 591, Mask10.ofNat 143, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1011, Mask10.ofNat 1012⟩
private def cert10_3_4 : Cert := (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v5 (.D .v0 .v2 .v4) (.B .v5 .v7 (.D .v0 .v2 .v5) (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v4 .v6 (.B .v4 .v9 (.D .v0 .v1 .v4) (.B .v6 .v9 (.D .v1 .v3 .v6) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v5 .v9 (.B .v6 .v7 (.D .v0 .v5 .v6) (.B .v5 .v6 (.B .v6 .v8 (.D .v2 .v3 .v6) (.B .v8 .v9 (.D .v3 .v6 .v8) (.F .v1 .v6))) (.P .v3 .v5 .v6))) (.P .v3 .v5 .v9))))) (.B .v4 .v9 (.B .v6 .v7 (.D .v1 .v4 .v7) (.B .v6 .v9 (.D .v1 .v3 .v9) (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v8 .v9 (.D .v2 .v3 .v9) (.F .v1 .v9))) (.P .v3 .v5 .v9))) (.P .v3 .v5 .v6)))) (.B .v5 .v6 (.B .v6 .v7 (.D .v0 .v2 .v6) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v5 .v9 (.B .v6 .v8 (.D .v7 .v8 .v9) (.F .v1 .v9)) (.P .v3 .v5 .v9))))) (.B .v5 .v9 (.B .v6 .v7 (.D .v0 .v5 .v6) (.B .v6 .v8 (.D .v7 .v8 .v9) (.B .v6 .v9 (.D .v7 .v8 .v9) (.P .v0 .v5 .v6)))) (.B .v6 .v7 (.B .v6 .v8 (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v3 .v5 .v9))) (.P .v0 .v5 .v6)) (.P .v3 .v5 .v6))))))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v0 .v2 (.B .v1 .v3 (.B .v4 .v5 (.D .v1 .v2 .v5) (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v1 .v5) (.B .v6 .v9 (.D .v0 .v3 .v6) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v4 .v9 (.B .v6 .v7 (.D .v1 .v4 .v6) (.B .v4 .v6 (.B .v6 .v8 (.D .v2 .v3 .v6) (.B .v8 .v9 (.D .v3 .v6 .v8) (.F .v0 .v6))) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v9))))) (.B .v4 .v6 (.B .v6 .v7 (.D .v1 .v2 .v6) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v4 .v9 (.B .v6 .v8 (.D .v7 .v8 .v9) (.B .v8 .v9 (.D .v6 .v7 .v8) (.F .v0 .v9))) (.P .v3 .v4 .v9))))) (.B .v4 .v9 (.B .v6 .v7 (.D .v1 .v4 .v6) (.B .v6 .v8 (.D .v7 .v8 .v9) (.B .v6 .v9 (.D .v7 .v8 .v9) (.P .v1 .v4 .v6)))) (.B .v6 .v7 (.B .v5 .v9 (.D .v0 .v5 .v7) (.B .v6 .v8 (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v3 .v4 .v9))) (.P .v1 .v4 .v6))) (.P .v3 .v4 .v6))))))) (.P .v1 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c2) (.B .v1 .v3 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v4 .v9) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v6 .v7 (.B .v0 .v1 (.D .v1 .v2 .v6) (.B .v0 .v2 (.D .v1 .v2 .v6) (.B .v2 .v3 (.D .v2 .v6 .v8) (.B .v8 .v9 (.D .v1 .v6 .v8) (.P .v0 .v5 .v9))))) (.P .v5 .v7 .v9))) (.P .v5 .v7 .v9)))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v4 .v6) (.B .v6 .v7 (.D .v1 .v4 .v6) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v7 .v9 (.B .v0 .v1 (.D .v1 .v2 .v9) (.B .v0 .v2 (.D .v1 .v2 .v9) (.P .v0 .v5 .v6))) (.P .v4 .v6 .v7))) (.P .v5 .v6 .v7)))) (.B .v5 .v6 (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v6 .v7 (.B .v2 .v3 (.D .v2 .v6 .v8) (.B .v5 .v9 (.D .v7 .v8 .v9) (.B .v8 .v9 (.D .v1 .v6 .v8) (.P .v4 .v5 .v9)))) (.P .v4 .v5 .v7))) (.B .v5 .v9 (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.P .v4 .v5 .v6))) (.P .v4 .v5 .v7))))))) (.B .v5 .v6 (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v2 .v3 (.B .v4 .v9 (.D .v3 .v4 .v5) (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v6 .v7 (.D .v2 .v6 .v8) (.P .v5 .v7 .v9)))) (.B .v5 .v9 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.F .v1 .v6)) (.F .v1 .v9))) (.B .v0 .v1 (.B .v0 .v3 (.B .v7 .v8 (.B .v4 .v5 (.B .v4 .v6 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c3 .c2 .c0 .c1) (.F .v1 .v9)) (.F .v4 .v5)) (.P .v1 .v2 .v7)) (.P .v0 .v2 .v3)) (.P .v1 .v2 .v3)))))) (.B .v4 .v5 (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v0 .v1 (.B .v0 .v3 (.B .v4 .v6 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c3 .c2 .c0 .c1) (.B .v4 .v9 (.B .v6 .v7 (.D .v0 .v2 .v6) (.B .v7 .v8 (.B .v0 .v2 (.D .v2 .v5 .v7) (.F .v0 .v6)) (.P .v1 .v7 .v9))) (.P .v3 .v5 .v9))) (.P .v1 .v3 .v9)) (.P .v1 .v3 .v9))) (.P .v3 .v5 .v9)))))) (.B .v5 .v9 (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v2 .v3 (.B .v4 .v6 (.D .v3 .v4 .v5) (.B .v4 .v9 (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v7 .v9 (.D .v0 .v2 .v9) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v6))) (.P .v3 .v5 .v6))) (.B .v7 .v8 (.B .v2 .v3 (.D .v1 .v2 .v8) (.B .v0 .v1 (.B .v0 .v3 (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v4 .v6 (.B .v4 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v7 .v9 (.D .v0 .v2 .v9) (.F .v0 .v9))) (.P .v3 .v5 .v6))) (.P .v3 .v5 .v6)) (.P .v1 .v3 .v6)) (.P .v1 .v3 .v6))) (.P .v1 .v6 .v7))))) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v3 .v4) (.B .v2 .v3 (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v7) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v2 .v6) (.B .v0 .v2 (.D .v1 .v2 .v6) (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v5 .v7 .v9)))) (.P .v4 .v5 .v7))) (.P .v5 .v6 .v7))) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v3 .v5 .v9))) (.P .v3 .v5 .v6)))) (.B .v7 .v8 (.B .v2 .v3 (.D .v1 .v2 .v8) (.B .v0 .v2 (.B .v4 .v5 (.D .v2 .v5 .v7) (.B .v6 .v7 (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v3 .v5 .v9)) (.P .v3 .v5 .v6))) (.P .v2 .v3 .v5))) (.B .v4 .v5 (.B .v6 .v7 (.B .v0 .v2 (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v4 .v9 (.B .v0 .v1 (.D .v0 .v4 .v6) (.B .v8 .v9 (.B .v2 .v3 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c3 .c3 .c2 .c2) (.F .v0 .v6)) (.P .v1 .v7 .v9))) (.P .v5 .v7 .v9))) (.B .v2 .v3 (.B .v4 .v9 (.B .v0 .v1 (.D .v0 .v4 .v6) (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v6 .v8 (.D .v3 .v4 .v8) (.F .v3 .v9)))) (.B .v7 .v9 (.B .v4 .v6 (.B .v0 .v1 (.D .v0 .v4 .v9) (.B .v8 .v9 (.D .v3 .v4 .v8) (.F .v3 .v6))) (.B .v6 .v8 (.B .v8 .v9 (.D .v1 .v3 .v8) (.F .v3 .v6)) (.F .v3 .v9))) (.P .v5 .v7 .v9))) (.P .v2 .v3 .v5))) (.B .v4 .v6 (.B .v6 .v8 (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v4 .v9) (.B .v0 .v2 (.C .c0 .c1 .c0 .c0 .c2 .c1 .c2 .c3 .c2 .c3) (.F .v6 .v7))) (.P .v5 .v7 .v9))) (.B .v0 .v2 (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v4 .v7) (.F .v0 .v9)) (.P .v2 .v5 .v7)) (.P .v2 .v3 .v5))) (.P .v1 .v6 .v7)) (.P .v5 .v6 .v7))) (.B .v6 .v7 (.B .v7 .v9 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v2 .v3 (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v2 .v6) (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v8 .v9 (.G .v9 .v3 .v6 .v5 .v8 .v0 .v4 .v1 .v2 .v7) (.P .v0 .v5 .v9)))) (.B .v4 .v9 (.B .v0 .v1 (.D .v1 .v2 .v9) (.B .v6 .v8 (.G .v6 .v3 .v9 .v5 .v8 .v0 .v4 .v1 .v2 .v7) (.P .v0 .v5 .v6))) (.P .v2 .v4 .v5))) (.P .v2 .v3 .v5))) (.P .v5 .v7 .v9)) (.P .v5 .v6 .v7))))) (.B .v4 .v5 (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v2 .v3 (.B .v7 .v8 (.D .v1 .v2 .v8) (.B .v6 .v7 (.B .v7 .v9 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v0 .v1 (.B .v4 .v6 (.D .v1 .v2 .v6) (.B .v4 .v9 (.D .v1 .v2 .v9) (.F .v6 .v9))) (.F .v6 .v9))) (.B .v4 .v9 (.B .v0 .v1 (.D .v1 .v7 .v9) (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v6 .v8 (.D .v3 .v4 .v8) (.F .v0 .v3)))) (.P .v5 .v7 .v9))) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v6 .v8 (.B .v7 .v9 (.B .v0 .v1 (.D .v1 .v6 .v7) (.B .v8 .v9 (.D .v1 .v3 .v8) (.F .v0 .v3))) (.P .v5 .v7 .v9)) (.P .v1 .v6 .v7))) (.P .v5 .v6 .v7)))) (.P .v2 .v3 .v5))) (.P .v3 .v4 .v5)))))))) (.B .v5 .v8 (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c2) (.B .v0 .v3 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v4 .v6 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v5 .v6 (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v6 .v7 (.B .v0 .v1 (.D .v0 .v2 .v6) (.B .v1 .v2 (.D .v0 .v2 .v6) (.P .v1 .v4 .v9))) (.P .v4 .v7 .v9))) (.P .v5 .v7 .v9))))) (.B .v4 .v9 (.B .v5 .v6 (.D .v3 .v5 .v9) (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v5 .v9 (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v2 .v9) (.B .v1 .v2 (.D .v0 .v2 .v9) (.P .v1 .v4 .v6))) (.P .v4 .v6 .v7)) (.P .v4 .v5 .v6))))) (.B .v6 .v7 (.B .v5 .v9 (.D .v0 .v5 .v6) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v2 .v6) (.B .v1 .v2 (.D .v0 .v2 .v6) (.B .v1 .v3 (.B .v7 .v9 (.D .v0 .v5 .v9) (.P .v4 .v7 .v9)) (.P .v1 .v4 .v7)))) (.P .v4 .v5 .v7))) (.P .v4 .v6 .v7)))))) (.B .v4 .v6 (.B .v7 .v9 (.D .v6 .v7 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v5 .v9 (.D .v3 .v4 .v5) (.B .v6 .v7 (.D .v2 .v6 .v8) (.P .v4 .v7 .v9)))) (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v0 .v2 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.F .v0 .v6)) (.F .v0 .v9))) (.B .v0 .v1 (.B .v1 .v3 (.B .v7 .v8 (.B .v4 .v5 (.B .v5 .v6 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c3 .c2 .c0 .c1) (.F .v0 .v9)) (.F .v4 .v5)) (.P .v0 .v2 .v7)) (.P .v0 .v2 .v3)) (.P .v0 .v2 .v3)))))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v1 (.B .v1 .v3 (.B .v5 .v6 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c3 .c2 .c0 .c1) (.B .v5 .v9 (.B .v6 .v7 (.D .v0 .v7 .v9) (.B .v7 .v8 (.B .v1 .v2 (.D .v2 .v4 .v7) (.F .v1 .v6)) (.P .v0 .v7 .v9))) (.P .v3 .v4 .v9))) (.P .v0 .v3 .v9)) (.P .v0 .v3 .v9))) (.P .v3 .v4 .v9)))))) (.B .v4 .v9 (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v0 .v2 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v2 .v3 (.B .v5 .v6 (.D .v3 .v4 .v5) (.B .v5 .v9 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v7 .v9 (.D .v1 .v2 .v9) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v6))) (.P .v3 .v4 .v6))) (.B .v7 .v8 (.B .v2 .v3 (.D .v0 .v2 .v8) (.B .v0 .v1 (.B .v1 .v3 (.B .v4 .v5 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v5 .v6 (.B .v5 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v7 .v9 (.D .v0 .v6 .v7) (.F .v1 .v9))) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v6)) (.P .v0 .v3 .v6)) (.P .v0 .v3 .v6))) (.P .v0 .v6 .v7))))) (.B .v1 .v3 (.B .v0 .v2 (.B .v4 .v5 (.D .v2 .v3 .v5) (.B .v2 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v7 (.B .v5 .v9 (.D .v0 .v5 .v7) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v2 .v6) (.B .v1 .v2 (.D .v0 .v2 .v6) (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v4 .v7 .v9)))) (.P .v4 .v5 .v7))) (.P .v4 .v6 .v7))) (.B .v6 .v7 (.B .v5 .v9 (.D .v0 .v5 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v3 .v4 .v9))) (.P .v3 .v4 .v6)))) (.B .v7 .v8 (.B .v2 .v3 (.D .v0 .v2 .v8) (.B .v1 .v2 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v6 .v7 (.B .v7 .v9 (.D .v0 .v1 .v7) (.P .v3 .v4 .v9)) (.P .v3 .v4 .v6))) (.P .v2 .v3 .v4))) (.B .v4 .v5 (.B .v6 .v7 (.B .v1 .v2 (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v5 .v9 (.B .v0 .v1 (.D .v0 .v7 .v9) (.B .v8 .v9 (.B .v2 .v3 (.C .c0 .c1 .c1 .c1 .c0 .c2 .c3 .c3 .c2 .c2) (.F .v1 .v6)) (.P .v0 .v7 .v9))) (.P .v4 .v7 .v9))) (.B .v2 .v3 (.B .v5 .v9 (.B .v0 .v1 (.D .v0 .v7 .v9) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v6 .v8 (.D .v3 .v5 .v8) (.F .v3 .v9)))) (.B .v7 .v9 (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v2 .v6) (.B .v8 .v9 (.D .v3 .v5 .v8) (.F .v3 .v6))) (.B .v6 .v8 (.B .v8 .v9 (.D .v0 .v3 .v8) (.F .v3 .v6)) (.F .v3 .v9))) (.P .v4 .v7 .v9))) (.P .v2 .v3 .v4))) (.B .v5 .v6 (.B .v6 .v8 (.B .v2 .v3 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v6 .v7) (.B .v1 .v2 (.C .c0 .c1 .c1 .c1 .c0 .c2 .c2 .c3 .c2 .c3) (.F .v6 .v7))) (.P .v4 .v7 .v9))) (.B .v1 .v2 (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v6 .v7) (.F .v1 .v9)) (.P .v2 .v4 .v7)) (.P .v2 .v3 .v4))) (.P .v0 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v6 .v7 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v2 .v3 (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v2 .v6) (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v8 .v9 (.G .v9 .v3 .v6 .v4 .v8 .v1 .v5 .v0 .v2 .v7) (.P .v1 .v4 .v9)))) (.B .v5 .v9 (.B .v0 .v1 (.D .v0 .v2 .v9) (.B .v6 .v8 (.G .v6 .v3 .v9 .v4 .v8 .v1 .v5 .v0 .v2 .v7) (.P .v1 .v4 .v6))) (.P .v2 .v4 .v5))) (.P .v2 .v3 .v4))) (.P .v4 .v7 .v9)) (.P .v4 .v6 .v7))))) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v2 .v3 (.B .v7 .v8 (.D .v0 .v2 .v8) (.B .v6 .v7 (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v0 .v1 (.B .v5 .v6 (.D .v0 .v2 .v6) (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v6 .v9))) (.F .v6 .v9))) (.B .v5 .v9 (.B .v0 .v1 (.D .v0 .v7 .v9) (.B .v5 .v6 (.D .v0 .v3 .v5) (.B .v6 .v8 (.D .v3 .v5 .v8) (.F .v1 .v3)))) (.P .v4 .v7 .v9))) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v6 .v8 (.B .v7 .v9 (.B .v0 .v1 (.D .v0 .v6 .v7) (.B .v8 .v9 (.D .v0 .v3 .v8) (.F .v1 .v3))) (.P .v4 .v7 .v9)) (.P .v0 .v6 .v7))) (.P .v4 .v6 .v7)))) (.P .v2 .v3 .v4))) (.P .v3 .v4 .v5))))))) (.B .v0 .v1 (.B .v6 .v9 (.B .v4 .v5 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c1) (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v9 (.D .v0 .v3 .v9) (.P .v4 .v5 .v6)))))) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v7 .v9) (.B .v5 .v9 (.D .v0 .v7 .v9) (.B .v4 .v6 (.B .v1 .v3 (.D .v1 .v2 .v6) (.B .v2 .v3 (.D .v1 .v2 .v6) (.B .v7 .v9 (.D .v1 .v6 .v7) (.P .v3 .v5 .v9)))) (.B .v4 .v5 (.B .v7 .v8 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v0 .v3 (.B .v5 .v6 (.D .v0 .v2 .v6) (.B .v1 .v3 (.B .v6 .v8 (.C .c0 .c0 .c1 .c0 .c2 .c2 .c3 .c3 .c3 .c1) (.F .v3 .v9)) (.P .v2 .v3 .v5))) (.P .v2 .v3 .v4))))) (.B .v7 .v9 (.B .v0 .v2 (.D .v0 .v1 .v7) (.B .v1 .v2 (.D .v0 .v1 .v7) (.B .v5 .v6 (.D .v0 .v6 .v7) (.B .v2 .v3 (.B .v6 .v8 (.B .v8 .v9 (.D .v3 .v4 .v8) (.F .v3 .v6)) (.F .v3 .v9)) (.F .v7 .v8))))) (.P .v4 .v7 .v9))) (.P .v4 .v5 .v9))))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v6 .v7) (.B .v5 .v6 (.D .v0 .v6 .v7) (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v4 .v5 (.B .v6 .v8 (.B .v7 .v8 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v2 .v9) (.F .v0 .v9)) (.P .v2 .v3 .v5))))) (.P .v5 .v6 .v7)) (.P .v5 .v6 .v7)) (.P .v4 .v5 .v6))) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v4 .v5 (.B .v5 .v9 (.D .v0 .v2 .v9) (.B .v6 .v8 (.B .v7 .v8 (.D .v2 .v4 .v8) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v6))) (.P .v3 .v4 .v6))))) (.B .v7 .v8 (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v4 .v6 (.B .v5 .v6 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c3 .c2 .c0 .c1) (.B .v5 .v9 (.B .v4 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v0 .v3 (.B .v6 .v8 (.D .v0 .v8 .v9) (.B .v1 .v3 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v0 .v9)) (.F .v0 .v9))) (.B .v1 .v3 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v1 .v6)) (.P .v0 .v2 .v3)))) (.P .v2 .v5 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v5 .v6 (.B .v0 .v3 (.B .v8 .v9 (.D .v0 .v6 .v8) (.B .v1 .v3 (.B .v6 .v8 (.D .v1 .v8 .v9) (.F .v0 .v6)) (.F .v0 .v6))) (.B .v1 .v3 (.B .v6 .v8 (.D .v1 .v8 .v9) (.F .v1 .v9)) (.P .v0 .v2 .v3))) (.P .v2 .v5 .v7))) (.P .v2 .v4 .v7)))))) (.B .v4 .v6 (.B .v5 .v6 (.B .v2 .v3 (.D .v2 .v6 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v6 .v8 (.D .v3 .v8 .v9) (.F .v4 .v5))) (.P .v5 .v7 .v9))) (.P .v4 .v7 .v9)))) (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v1 .v3 (.B .v5 .v9 (.B .v6 .v8 (.D .v1 .v8 .v9) (.P .v5 .v6 .v7)) (.P .v2 .v5 .v7)) (.P .v3 .v5 .v6)))) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.B .v2 .v3 (.D .v2 .v8 .v9) (.B .v0 .v3 (.B .v6 .v8 (.D .v0 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v3 .v4 .v6))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)))) (.B .v6 .v8 (.B .v8 .v9 (.B .v4 .v6 (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v4 .v5 (.B .v1 .v3 (.D .v3 .v4 .v9) (.B .v2 .v3 (.D .v3 .v4 .v8) (.B .v0 .v3 (.B .v5 .v9 (.D .v3 .v5 .v6) (.B .v1 .v2 (.B .v4 .v9 (.D .v1 .v3 .v4) (.P .v3 .v5 .v9)) (.P .v2 .v5 .v7))) (.S 887)))) (.P .v5 .v6 .v7))) (.B .v4 .v5 (.B .v2 .v3 (.D .v3 .v4 .v8) (.B .v5 .v6 (.B .v0 .v3 (.D .v3 .v5 .v9) (.B .v1 .v3 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v0 .v2 (.B .v5 .v9 (.D .v0 .v3 .v5) (.P .v3 .v4 .v9)) (.P .v2 .v4 .v7))) (.S 887))) (.P .v4 .v6 .v7))) (.P .v4 .v6 .v7))) (.P .v7 .v8 .v9)) (.P .v6 .v7 .v8)))))) (.B .v0 .v2 (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v9 (.D .v0 .v5 .v7) (.B .v4 .v6 (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v8 .v9 (.D .v3 .v6 .v8) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v6 .v7 (.B .v1 .v3 (.D .v1 .v2 .v6) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v2 .v6) (.B .v2 .v3 (.D .v0 .v2 .v6) (.P .v3 .v8 .v9))) (.P .v1 .v7 .v9))) (.P .v7 .v8 .v9))) (.B .v6 .v7 (.B .v1 .v3 (.D .v1 .v2 .v6) (.B .v2 .v3 (.D .v1 .v2 .v6) (.P .v3 .v5 .v9))) (.P .v5 .v7 .v9))))) (.B .v6 .v7 (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v2 .v6) (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v8 .v9 (.D .v0 .v6 .v8) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v8) (.F .v0 .v6)) (.P .v1 .v7 .v9)) (.P .v1 .v3 .v9))) (.P .v4 .v7 .v9))))) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v1 .v2 (.D .v0 .v2 .v6) (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v4 .v5 (.B .v6 .v8 (.D .v2 .v5 .v6) (.B .v7 .v8 (.D .v2 .v4 .v8) (.P .v4 .v7 .v9))) (.P .v4 .v5 .v9)))) (.P .v3 .v4 .v9))) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v1 .v2 (.B .v2 .v3 (.D .v0 .v2 .v6) (.B .v4 .v9 (.D .v1 .v4 .v7) (.P .v3 .v4 .v9))) (.B .v2 .v3 (.B .v6 .v8 (.D .v2 .v5 .v6) (.F .v0 .v6)) (.P .v1 .v2 .v3)))) (.P .v3 .v4 .v5)))) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v4 .v9 (.B .v6 .v8 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v2 .v3 (.D .v3 .v4 .v8) (.B .v0 .v3 (.B .v1 .v2 (.B .v6 .v9 (.D .v1 .v3 .v9) (.F .v0 .v1)) (.P .v1 .v2 .v7)) (.S 887)))) (.B .v6 .v9 (.B .v0 .v3 (.D .v1 .v3 .v9) (.B .v1 .v3 (.D .v0 .v3 .v6) (.F .v0 .v6))) (.P .v6 .v7 .v8))) (.P .v4 .v7 .v9))) (.P .v4 .v5 .v7)))))) (.B .v6 .v7 (.B .v5 .v9 (.D .v0 .v5 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v4 .v6 (.B .v1 .v3 (.D .v1 .v2 .v6) (.B .v2 .v3 (.D .v1 .v2 .v6) (.B .v4 .v5 (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v0 .v3 (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v0 .v4 .v8) (.F .v0 .v6))) (.P .v1 .v2 .v3))) (.P .v3 .v5 .v9)) (.P .v3 .v5 .v9)))) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v6 .v8 (.D .v2 .v5 .v6) (.F .v4 .v8)) (.F .v4 .v8)))) (.B .v6 .v9 (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v3 (.D .v0 .v1 .v6) (.F .v0 .v1))) (.P .v4 .v7 .v9)))) (.P .v4 .v5 .v7))))) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v0 .v3 (.B .v6 .v9 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v6 .v7))))) (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v4 .v9) (.B .v4 .v9 (.D .v1 .v2 .v9) (.P .v4 .v6 .v7))) (.P .v1 .v6 .v7))) (.P .v6 .v7 .v8))) (.B .v4 .v6 (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v1 .v3 (.D .v0 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.F .v0 .v9)))) (.B .v7 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v1 .v3 (.D .v1 .v4 .v9) (.B .v6 .v8 (.B .v2 .v3 (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v0 .v9)) (.F .v0 .v9)) (.P .v1 .v6 .v7)))) (.P .v4 .v7 .v9))) (.P .v5 .v6 .v7)))) (.B .v1 .v2 (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v5 .v9 (.B .v1 .v3 (.B .v6 .v9 (.D .v0 .v3 .v9) (.F .v0 .v1)) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v5 .v8) (.F .v1 .v6)) (.S 887))) (.P .v5 .v7 .v9)))) (.B .v2 .v3 (.B .v4 .v9 (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v5 .v9 (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v6 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v0 .v1 .v9) (.B .v5 .v9 (.D .v0 .v2 .v9) (.F .v0 .v1))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))) (.B .v4 .v9 (.B .v6 .v9 (.B .v5 .v9 (.D .v3 .v8 .v9) (.B .v1 .v3 (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v5 .v6 .v7))) (.P .v3 .v5 .v6))) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6)))) (.B .v1 .v3 (.B .v4 .v6 (.B .v4 .v9 (.D .v0 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v9) (.F .v1 .v2))) (.B .v4 .v9 (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v1 .v2 .v9) (.B .v5 .v9 (.B .v6 .v9 (.D .v0 .v3 .v9) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7)))) (.B .v2 .v3 (.B .v6 .v9 (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.P .v4 .v6 .v7)))) (.P .v4 .v6 .v7)) (.P .v3 .v4 .v6)))) (.B .v2 .v3 (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v0 .v9)) (.P .v5 .v7 .v9)))) (.B .v6 .v9 (.B .v7 .v9 (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v8 .v9 (.D .v2 .v5 .v9) (.F .v0 .v5))) (.P .v1 .v6 .v7)) (.P .v1 .v6 .v7))) (.P .v1 .v2 .v3)))))) (.B .v5 .v9 (.B .v4 .v9 (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v6 .v9 (.D .v3 .v8 .v9) (.B .v7 .v9 (.B .v1 .v3 (.D .v1 .v2 .v9) (.B .v2 .v3 (.D .v1 .v2 .v9) (.P .v3 .v5 .v6))) (.P .v5 .v6 .v7)))) (.B .v7 .v9 (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v6 .v8 (.D .v0 .v8 .v9) (.B .v4 .v6 (.B .v1 .v3 (.D .v1 .v4 .v9) (.B .v2 .v3 (.B .v6 .v9 (.D .v0 .v1 .v9) (.F .v0 .v9)) (.P .v1 .v3 .v6))) (.P .v1 .v4 .v6)))) (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v4 .v9) (.B .v2 .v3 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v6 .v8 (.B .v6 .v9 (.D .v0 .v1 .v9) (.P .v4 .v5 .v6)) (.P .v1 .v4 .v6))) (.P .v3 .v4 .v6))) (.P .v3 .v4 .v5))) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v7 .v9 (.B .v1 .v3 (.D .v1 .v2 .v9) (.B .v0 .v3 (.B .v2 .v3 (.D .v1 .v2 .v9) (.P .v3 .v5 .v6)) (.P .v3 .v4 .v5))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7)))))) (.B .v0 .v3 (.B .v6 .v9 (.B .v4 .v6 (.D .v1 .v3 .v6) (.B .v4 .v9 (.D .v1 .v3 .v9) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v2 .v3 (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v5 .v6 (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v8 (.D .v0 .v6 .v8) (.P .v4 .v7 .v9)))) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v7)) (.P .v2 .v4 .v7)))))) (.B .v5 .v6 (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v8 .v9 (.B .v4 .v5 (.D .v3 .v5 .v9) (.B .v4 .v6 (.D .v3 .v6 .v8) (.B .v4 .v9 (.D .v3 .v5 .v9) (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v1 .v2 (.B .v6 .v7 (.D .v0 .v2 .v6) (.P .v2 .v4 .v7)) (.P .v1 .v2 .v4))) (.P .v4 .v5 .v9))))) (.B .v1 .v2 (.B .v6 .v7 (.D .v0 .v2 .v6) (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v4 .v9 (.B .v4 .v6 (.D .v1 .v3 .v4) (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v6 .v8 (.D .v0 .v8 .v9) (.P .v4 .v6 .v7))) (.P .v4 .v5 .v7))) (.P .v4 .v7 .v9))) (.P .v7 .v8 .v9))) (.B .v1 .v3 (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v5 .v9 (.D .v0 .v5 .v6) (.B .v4 .v5 (.B .v4 .v6 (.B .v2 .v3 (.D .v2 .v6 .v8) (.B .v6 .v8 (.D .v2 .v3 .v6) (.B .v7 .v8 (.G .v7 .v0 .v1 .v9 .v6 .v4 .v5 .v2 .v3 .v8) (.P .v7 .v8 .v9)))) (.P .v4 .v7 .v9)) (.P .v0 .v5 .v9)))) (.B .v7 .v8 (.B .v5 .v9 (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v6 .v8 (.D .v0 .v8 .v9) (.F .v0 .v1))) (.B .v4 .v5 (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v4 .v9 (.B .v6 .v8 (.D .v1 .v8 .v9) (.F .v0 .v1)) (.P .v4 .v7 .v9))) (.P .v5 .v7 .v9))) (.P .v7 .v8 .v9))) (.B .v2 .v3 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v8) (.B .v4 .v6 (.D .v2 .v6 .v8) (.F .v0 .v2))) (.P .v1 .v7 .v9))) (.P .v1 .v2 .v3)))))) (.B .v5 .v9 (.B .v6 .v7 (.D .v0 .v5 .v6) (.B .v6 .v8 (.B .v4 .v5 (.D .v3 .v5 .v6) (.B .v4 .v6 (.D .v3 .v5 .v6) (.B .v4 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v6)))) (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v2 .v9) (.B .v1 .v3 (.B .v4 .v6 (.D .v1 .v4 .v9) (.B .v4 .v5 (.B .v4 .v9 (.B .v2 .v3 (.D .v2 .v8 .v9) (.B .v7 .v8 (.G .v7 .v0 .v1 .v6 .v9 .v4 .v5 .v2 .v3 .v8) (.F .v7 .v8))) (.P .v4 .v6 .v7)) (.P .v0 .v5 .v6))) (.B .v2 .v3 (.B .v4 .v9 (.D .v2 .v8 .v9) (.B .v4 .v6 (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v8) (.F .v0 .v2)) (.P .v1 .v6 .v7)) (.P .v4 .v6 .v7))) (.P .v1 .v2 .v3)))) (.B .v4 .v5 (.B .v4 .v6 (.B .v7 .v8 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v1 .v3 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v0 .v1)) (.P .v1 .v2 .v3)))) (.P .v6 .v7 .v8)) (.P .v4 .v6 .v7)) (.P .v5 .v6 .v7))))) (.B .v4 .v5 (.B .v7 .v8 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v2 .v3 (.D .v2 .v4 .v8) (.B .v1 .v3 (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v4 .v6 (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v8 .v9 (.D .v1 .v6 .v8) (.P .v5 .v7 .v9))) (.F .v0 .v1))) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v4 .v9) (.B .v6 .v8 (.B .v4 .v9 (.D .v1 .v8 .v9) (.F .v0 .v1)) (.P .v5 .v6 .v7))) (.P .v2 .v5 .v7))) (.P .v1 .v2 .v3)))) (.B .v4 .v6 (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v1 .v3 (.B .v6 .v7 (.D .v1 .v4 .v6) (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v7 .v9 (.D .v1 .v4 .v9) (.P .v2 .v5 .v7)))) (.P .v1 .v2 .v3)))) (.B .v7 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v1 .v3 (.D .v1 .v4 .v9) (.B .v2 .v3 (.B .v8 .v9 (.D .v3 .v4 .v8) (.F .v3 .v6)) (.P .v1 .v2 .v3)))) (.P .v5 .v7 .v9))) (.B .v6 .v7 (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v4 .v8) (.F .v3 .v9)) (.P .v1 .v2 .v3)))) (.B .v7 .v9 (.B .v1 .v2 (.D .v0 .v1 .v7) (.F .v0 .v1)) (.P .v4 .v7 .v9))) (.P .v5 .v6 .v7)))) (.B .v4 .v6 (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.P .v0 .v2 .v5))) (.P .v4 .v5 .v9)) (.P .v4 .v5 .v6)))))) (.B .v1 .v3 (.B .v6 .v9 (.B .v5 .v6 (.D .v0 .v3 .v6) (.B .v5 .v9 (.D .v0 .v3 .v9) (.B .v6 .v7 (.D .v0 .v1 .v6) (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v4 .v6 (.B .v7 .v8 (.D .v1 .v6 .v8) (.B .v2 .v3 (.B .v4 .v9 (.D .v0 .v3 .v4) (.P .v5 .v7 .v9)) (.P .v0 .v2 .v7))) (.P .v5 .v6 .v7))) (.P .v4 .v5 .v7)))))) (.B .v1 .v2 (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v7) (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v7) (.B .v2 .v3 (.B .v5 .v6 (.D .v2 .v6 .v8) (.B .v5 .v9 (.B .v6 .v7 (.B .v6 .v8 (.C .c0 .c1 .c1 .c1 .c0 .c2 .c3 .c3 .c3 .c2) (.B .v8 .v9 (.D .v1 .v4 .v8) (.F .v1 .v6))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v9))) (.P .v3 .v4 .v9))) (.B .v8 .v9 (.B .v4 .v5 (.D .v3 .v4 .v9) (.B .v2 .v3 (.B .v5 .v6 (.D .v3 .v6 .v8) (.P .v0 .v5 .v7)) (.P .v3 .v4 .v9))) (.P .v0 .v7 .v9))))) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v2 .v3 (.B .v5 .v6 (.D .v0 .v2 .v6) (.B .v4 .v5 (.B .v6 .v8 (.D .v2 .v4 .v6) (.B .v7 .v8 (.D .v2 .v4 .v7) (.F .v1 .v6))) (.P .v4 .v5 .v6))) (.B .v4 .v5 (.B .v5 .v9 (.B .v7 .v8 (.D .v2 .v4 .v7) (.F .v1 .v6)) (.P .v3 .v4 .v9)) (.P .v3 .v4 .v9))))) (.B .v2 .v3 (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v7 .v9 (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v1 .v9)) (.P .v4 .v7 .v9))) (.P .v4 .v6 .v7))) (.P .v0 .v6 .v7))) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v4 .v9 (.B .v6 .v8 (.D .v3 .v4 .v6) (.F .v1 .v9)) (.P .v4 .v5 .v7))) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v8 (.D .v3 .v8 .v9) (.P .v0 .v5 .v6)) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6)))) (.B .v4 .v5 (.B .v5 .v6 (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v2 .v4 .v7) (.F .v1 .v9))) (.P .v0 .v3 .v6)) (.P .v3 .v4 .v6)) (.P .v3 .v4 .v6))))) (.B .v2 .v3 (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v7 .v8 (.B .v4 .v5 (.D .v2 .v4 .v8) (.B .v5 .v6 (.D .v2 .v6 .v8) (.B .v5 .v9 (.B .v6 .v7 (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v1 .v2)) (.P .v4 .v5 .v7)) (.P .v0 .v2 .v5)))) (.B .v8 .v9 (.B .v4 .v5 (.D .v3 .v4 .v8) (.B .v5 .v6 (.D .v3 .v6 .v8) (.P .v0 .v5 .v7))) (.P .v0 .v7 .v9))))) (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v6) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v7 .v9 (.B .v8 .v9 (.D .v3 .v4 .v8) (.F .v3 .v6)) (.P .v4 .v7 .v9)))) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v7 .v9 (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v8 .v9 (.D .v3 .v5 .v8) (.F .v1 .v4))) (.F .v3 .v9)) (.F .v7 .v9))) (.P .v0 .v6 .v7)))) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v4 .v9 (.B .v6 .v7 (.D .v1 .v4 .v6) (.B .v6 .v8 (.D .v3 .v4 .v6) (.F .v1 .v2))) (.P .v4 .v5 .v9))) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v7 (.D .v1 .v4 .v6) (.B .v6 .v8 (.D .v3 .v8 .v9) (.P .v0 .v5 .v6))) (.P .v0 .v2 .v5)) (.P .v4 .v5 .v6))))) (.P .v0 .v2 .v3)))) (.B .v2 .v3 (.B .v4 .v5 (.B .v7 .v8 (.D .v2 .v4 .v8) (.B .v6 .v8 (.B .v4 .v9 (.D .v3 .v4 .v8) (.B .v5 .v9 (.D .v3 .v5 .v8) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v1 .v2 (.B .v6 .v7 (.D .v2 .v4 .v6) (.B .v7 .v9 (.B .v4 .v6 (.D .v1 .v4 .v7) (.F .v1 .v9)) (.P .v0 .v7 .v9))) (.B .v4 .v6 (.B .v5 .v6 (.B .v6 .v7 (.D .v2 .v6 .v8) (.B .v6 .v9 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v6 .v7 .v8) (.P .v0 .v7 .v9)))) (.F .v0 .v9)) (.F .v1 .v9)))))) (.B .v4 .v6 (.B .v4 .v9 (.D .v1 .v3 .v4) (.B .v8 .v9 (.D .v3 .v4 .v8) (.B .v1 .v2 (.B .v7 .v9 (.D .v1 .v4 .v7) (.F .v1 .v4)) (.F .v1 .v4)))) (.B .v5 .v6 (.B .v5 .v9 (.D .v0 .v3 .v5) (.B .v8 .v9 (.D .v3 .v5 .v8) (.B .v1 .v2 (.B .v6 .v7 (.D .v0 .v2 .v6) (.F .v1 .v4)) (.F .v0 .v5)))) (.B .v4 .v9 (.B .v6 .v7 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v5 .v9 (.D .v7 .v8 .v9) (.F .v0 .v6))) (.B .v6 .v9 (.B .v5 .v9 (.D .v3 .v8 .v9) (.B .v7 .v9 (.B .v1 .v2 (.B .v8 .v9 (.D .v2 .v4 .v9) (.F .v1 .v4)) (.F .v0 .v6)) (.P .v0 .v6 .v7))) (.P .v0 .v6 .v7))) (.F .v5 .v8)))))) (.P .v0 .v3 .v5)) (.P .v0 .v2 .v3))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_3_4 : checkCert10 initPos10_3_4 initMax10_3_4 cert10_3_4 = true := by decide

private def initPos10_7_8 : Graph10 := ⟨Mask10.ofNat 273, Mask10.ofNat 290, Mask10.ofNat 324, Mask10.ofNat 648, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 263, Mask10.ofNat 520⟩
private def initMax10_7_8 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 303, Mask10.ofNat 335, Mask10.ofNat 655, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1015, Mask10.ofNat 1016⟩
private def cert10_7_8 : Cert := (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v4 .v6 (.D .v3 .v4 .v8) (.B .v5 .v6 (.D .v3 .v5 .v8) (.B .v6 .v8 (.D .v3 .v4 .v8) (.B .v6 .v7 (.B .v4 .v9 (.D .v4 .v7 .v8) (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v6 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v5 .v7 (.D .v5 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v0 .v1 (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.F .v0 .v7)) (.F .v1 .v7)) (.F .v0 .v1))))) (.P .v0 .v6 .v9)))))) (.B .v6 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v5 .v7 (.D .v5 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v7 .v9 (.D .v4 .v8 .v9) (.P .v0 .v6 .v7))))) (.B .v2 .v3 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v5 .v9 (.D .v2 .v4 .v5) (.B .v8 .v9 (.D .v2 .v4 .v8) (.P .v0 .v6 .v9)))) (.B .v7 .v8 (.B .v4 .v9 (.D .v2 .v4 .v8) (.B .v5 .v9 (.D .v2 .v5 .v8) (.B .v4 .v8 (.B .v8 .v5 (.M .v8) (.B .v8 .v9 (.M .v8) (.P .v0 .v6 .v9))) (.P .v4 .v6 .v9)))) (.P .v0 .v6 .v7))) (.P .v0 .v3 .v6))))))))))) (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v5 .v8 (.D .v3 .v4 .v8) (.B .v5 .v7 (.B .v4 .v9 (.D .v4 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v4 .v7 .v8) (.B .v8 .v9 (.D .v4 .v7 .v8) (.B .v5 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v0 .v2 (.B .v4 .v8 (.B .v6 .v8 (.D .v1 .v3 .v8) (.F .v0 .v7)) (.F .v1 .v7)) (.F .v0 .v2))))) (.P .v0 .v5 .v9)))))) (.B .v5 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v7 .v9 (.D .v4 .v8 .v9) (.P .v0 .v5 .v7))))) (.B .v1 .v3 (.B .v4 .v7 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v6 .v9 (.D .v1 .v4 .v6) (.B .v8 .v9 (.D .v1 .v4 .v8) (.P .v0 .v5 .v9)))) (.B .v7 .v8 (.B .v4 .v9 (.D .v1 .v4 .v8) (.B .v6 .v9 (.D .v1 .v6 .v8) (.B .v4 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.P .v0 .v5 .v9))) (.P .v4 .v5 .v9)))) (.P .v0 .v5 .v7))) (.P .v0 .v3 .v5)))))))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v8 (.D .v3 .v5 .v8) (.B .v4 .v7 (.B .v5 .v9 (.D .v5 .v7 .v8) (.B .v6 .v9 (.D .v6 .v7 .v8) (.B .v7 .v9 (.D .v5 .v7 .v8) (.B .v8 .v9 (.D .v5 .v7 .v8) (.B .v4 .v9 (.B .v5 .v7 (.D .v5 .v8 .v9) (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v7 .v8 (.D .v5 .v8 .v9) (.B .v1 .v2 (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.F .v0 .v7)) (.F .v0 .v7)) (.F .v1 .v2))))) (.P .v1 .v4 .v9)))))) (.B .v4 .v9 (.B .v5 .v7 (.D .v5 .v8 .v9) (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v7 .v8 (.D .v5 .v8 .v9) (.B .v7 .v9 (.D .v5 .v8 .v9) (.P .v1 .v4 .v7))))) (.B .v0 .v3 (.B .v5 .v7 (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v6 .v9 (.D .v0 .v5 .v6) (.B .v8 .v9 (.D .v0 .v5 .v8) (.P .v1 .v4 .v9)))) (.B .v7 .v8 (.B .v5 .v9 (.D .v0 .v5 .v8) (.B .v6 .v9 (.D .v0 .v6 .v8) (.B .v5 .v8 (.B .v8 .v6 (.M .v8) (.B .v8 .v9 (.M .v8) (.P .v1 .v4 .v9))) (.P .v4 .v5 .v9)))) (.P .v1 .v4 .v7))) (.P .v1 .v3 .v4))))))))) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v6 .v8 (.D .v1 .v3 .v8) (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c3) (.B .v5 .v7 (.B .v6 .v7 (.D .v3 .v7 .v8) (.B .v6 .v9 (.D .v5 .v8 .v9) (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v7 .v8 (.D .v2 .v8 .v9) (.B .v4 .v7 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v0 .v1 (.B .v1 .v2 (.D .v2 .v4 .v9) (.B .v1 .v3 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v8 .v9 (.D .v2 .v7 .v8) (.P .v0 .v6 .v9))) (.P .v0 .v3 .v6))) (.P .v0 .v3 .v6))) (.P .v4 .v6 .v7))))) (.P .v5 .v6 .v9)))) (.B .v5 .v9 (.B .v6 .v7 (.D .v5 .v7 .v8) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v5 .v6 .v7))) (.B .v6 .v7 (.B .v6 .v9 (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v1 .v8 .v9) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v6 .v7) (.B .v0 .v2 (.B .v1 .v2 (.D .v1 .v4 .v9) (.B .v2 .v3 (.B .v4 .v9 (.D .v1 .v2 .v4) (.B .v8 .v9 (.D .v1 .v7 .v8) (.P .v0 .v5 .v9))) (.P .v0 .v3 .v5))) (.P .v0 .v3 .v5))) (.P .v4 .v5 .v7))))) (.P .v5 .v6 .v9)) (.P .v5 .v6 .v7))))))) (.B .v5 .v8 (.B .v6 .v8 (.D .v0 .v3 .v8) (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c3) (.B .v4 .v7 (.B .v6 .v7 (.D .v3 .v7 .v8) (.B .v6 .v9 (.D .v4 .v8 .v9) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v7 .v8 (.D .v2 .v8 .v9) (.B .v5 .v7 (.B .v0 .v2 (.D .v2 .v5 .v9) (.B .v0 .v3 (.B .v1 .v2 (.D .v2 .v3 .v7) (.B .v0 .v1 (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v8 .v9 (.D .v2 .v7 .v8) (.P .v1 .v6 .v9))) (.P .v1 .v3 .v6))) (.P .v0 .v3 .v6))) (.P .v5 .v6 .v7))))) (.P .v4 .v6 .v9)))) (.B .v4 .v9 (.B .v6 .v7 (.D .v4 .v7 .v8) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v4 .v6 .v7))) (.B .v6 .v7 (.B .v6 .v9 (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v7 .v8 (.D .v0 .v8 .v9) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v6 .v7) (.B .v0 .v2 (.D .v0 .v5 .v9) (.B .v1 .v2 (.B .v2 .v3 (.B .v5 .v9 (.D .v0 .v2 .v5) (.B .v8 .v9 (.D .v0 .v7 .v8) (.P .v1 .v4 .v9))) (.P .v1 .v3 .v4)) (.P .v1 .v3 .v4)))) (.P .v4 .v5 .v7))))) (.P .v4 .v6 .v9)) (.P .v4 .v6 .v7)))))) (.B .v6 .v8 (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c2 .c3) (.B .v4 .v7 (.B .v5 .v7 (.D .v3 .v7 .v8) (.B .v5 .v9 (.D .v4 .v8 .v9) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v7 .v8 (.D .v1 .v8 .v9) (.B .v6 .v7 (.B .v0 .v1 (.D .v1 .v6 .v9) (.B .v0 .v3 (.B .v1 .v2 (.D .v1 .v3 .v7) (.B .v0 .v2 (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v8 .v9 (.D .v1 .v7 .v8) (.P .v2 .v5 .v9))) (.P .v2 .v3 .v5))) (.P .v0 .v3 .v5))) (.P .v5 .v6 .v7))))) (.P .v4 .v5 .v9)))) (.B .v4 .v9 (.B .v5 .v7 (.D .v4 .v7 .v8) (.B .v5 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v7))) (.B .v5 .v7 (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v7 .v8 (.D .v0 .v8 .v9) (.B .v6 .v7 (.B .v0 .v1 (.D .v0 .v6 .v9) (.B .v0 .v2 (.D .v0 .v5 .v7) (.B .v1 .v2 (.B .v1 .v3 (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v8 .v9 (.D .v0 .v7 .v8) (.P .v2 .v4 .v9))) (.P .v1 .v3 .v4)) (.P .v2 .v3 .v4)))) (.P .v4 .v6 .v7))))) (.P .v4 .v5 .v9)) (.P .v4 .v5 .v7))))) (.B .v0 .v1 (.B .v7 .v9 (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v4 .v5 .v6))))) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v6 .v9) (.B .v5 .v9 (.D .v0 .v6 .v9) (.B .v4 .v7 (.B .v1 .v2 (.D .v1 .v3 .v7) (.B .v2 .v3 (.D .v1 .v3 .v7) (.B .v5 .v7 (.D .v3 .v7 .v8) (.P .v4 .v5 .v9)))) (.P .v4 .v5 .v9)))) (.B .v4 .v7 (.B .v6 .v9 (.D .v1 .v6 .v7) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v7 (.B .v0 .v2 (.D .v2 .v5 .v9) (.B .v0 .v3 (.B .v1 .v2 (.D .v2 .v3 .v7) (.B .v5 .v9 (.D .v0 .v2 .v5) (.P .v5 .v6 .v9))) (.P .v0 .v3 .v6))) (.P .v5 .v6 .v7)))) (.P .v4 .v6 .v9))) (.B .v4 .v9 (.B .v6 .v9 (.B .v1 .v2 (.D .v1 .v3 .v9) (.B .v2 .v3 (.D .v1 .v3 .v9) (.B .v5 .v7 (.D .v0 .v6 .v7) (.B .v5 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v7))))) (.P .v4 .v6 .v7)) (.P .v4 .v6 .v7))))) (.B .v0 .v2 (.B .v7 .v9 (.B .v4 .v7 (.D .v1 .v2 .v7) (.B .v4 .v9 (.D .v1 .v2 .v9) (.B .v1 .v2 (.B .v5 .v7 (.D .v0 .v2 .v7) (.B .v5 .v9 (.D .v0 .v2 .v9) (.P .v4 .v5 .v6))) (.P .v1 .v4 .v6)))) (.B .v5 .v7 (.B .v4 .v9 (.D .v2 .v5 .v9) (.B .v6 .v9 (.D .v0 .v5 .v9) (.B .v4 .v7 (.B .v1 .v2 (.D .v2 .v3 .v7) (.B .v1 .v3 (.D .v2 .v3 .v7) (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v6 .v7 (.D .v3 .v7 .v8) (.P .v1 .v4 .v6))))) (.P .v4 .v6 .v9)))) (.B .v4 .v7 (.B .v5 .v9 (.D .v2 .v5 .v7) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v0 .v3 (.B .v6 .v7 (.B .v1 .v2 (.D .v1 .v3 .v7) (.B .v6 .v9 (.D .v0 .v1 .v6) (.P .v5 .v6 .v9))) (.P .v5 .v6 .v7)) (.P .v0 .v3 .v5)))) (.P .v4 .v5 .v9))) (.B .v4 .v9 (.B .v5 .v9 (.B .v1 .v2 (.D .v2 .v3 .v9) (.B .v1 .v3 (.D .v2 .v3 .v9) (.B .v6 .v7 (.D .v0 .v5 .v7) (.B .v6 .v9 (.D .v3 .v8 .v9) (.P .v1 .v4 .v6))))) (.P .v4 .v5 .v7)) (.P .v4 .v5 .v7))))) (.B .v5 .v7 (.B .v6 .v7 (.B .v4 .v7 (.D .v3 .v7 .v8) (.B .v4 .v9 (.D .v4 .v7 .v8) (.B .v1 .v2 (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v1 .v3 (.B .v6 .v9 (.D .v0 .v1 .v6) (.P .v4 .v6 .v9)) (.P .v1 .v3 .v4)))) (.P .v4 .v5 .v9))) (.P .v1 .v4 .v6)))) (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v6 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v1 .v2 (.B .v1 .v3 (.B .v7 .v8 (.D .v0 .v8 .v9) (.P .v2 .v4 .v7)) (.P .v1 .v3 .v4)) (.P .v1 .v4 .v6)))) (.P .v0 .v3 .v6)))) (.P .v0 .v5 .v6))) (.B .v5 .v9 (.B .v6 .v9 (.B .v4 .v7 (.D .v4 .v8 .v9) (.B .v4 .v9 (.D .v3 .v8 .v9) (.B .v1 .v2 (.B .v7 .v8 (.D .v0 .v8 .v9) (.B .v1 .v3 (.B .v2 .v3 (.D .v0 .v3 .v9) (.B .v6 .v7 (.D .v0 .v1 .v6) (.P .v2 .v4 .v7))) (.P .v1 .v4 .v7))) (.P .v1 .v4 .v6)))) (.P .v0 .v5 .v6)) (.P .v0 .v5 .v6)))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_7_8 : checkCert10 initPos10_7_8 initMax10_7_8 cert10_7_8 = true := by decide

private def initPos10_3_12 : Graph10 := ⟨Mask10.ofNat 273, Mask10.ofNat 290, Mask10.ofNat 580, Mask10.ofNat 648, Mask10.ofNat 17, Mask10.ofNat 34, Mask10.ofNat 68, Mask10.ofNat 136, Mask10.ofNat 259, Mask10.ofNat 524⟩
private def initMax10_3_12 : Graph10 := ⟨Mask10.ofNat 287, Mask10.ofNat 303, Mask10.ofNat 591, Mask10.ofNat 655, Mask10.ofNat 1009, Mask10.ofNat 1010, Mask10.ofNat 1012, Mask10.ofNat 1016, Mask10.ofNat 1011, Mask10.ofNat 1020⟩
private def cert10_3_12 : Cert := (.B .v4 .v6 (.B .v0 .v1 (.D .v1 .v3 .v6) (.B .v0 .v3 (.D .v1 .v3 .v6) (.B .v1 .v2 (.D .v1 .v3 .v4) (.B .v2 .v3 (.D .v1 .v3 .v4) (.B .v4 .v7 (.D .v1 .v4 .v9) (.B .v5 .v6 (.D .v3 .v6 .v8) (.B .v5 .v8 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v1 .v4 .v9) (.B .v5 .v7 (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v6 .v9 (.D .v0 .v5 .v9) (.B .v8 .v9 (.D .v4 .v5 .v9) (.B .v4 .v9 (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v5 .v8 .v9) (.B .v1 .v3 (.B .v7 .v8 (.B .v4 .v5 (.D .v4 .v8 .v9) (.B .v5 .v9 (.D .v2 .v8 .v9) (.F .v0 .v9))) (.P .v6 .v7 .v8)) (.P .v1 .v3 .v6)))) (.B .v4 .v5 (.B .v6 .v8 (.D .v5 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v6 .v7 (.B .v5 .v9 (.D .v6 .v8 .v9) (.B .v0 .v2 (.B .v1 .v3 (.D .v0 .v3 .v4) (.F .v0 .v5)) (.F .v1 .v4))) (.P .v6 .v7 .v8)))) (.B .v1 .v3 (.B .v5 .v9 (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v7 .v8 (.D .v4 .v8 .v9) (.F .v1 .v9))) (.P .v4 .v5 .v9)) (.P .v1 .v3 .v4))))))) (.B .v4 .v5 (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v1 .v3 (.B .v0 .v2 (.D .v0 .v3 .v4) (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v6) (.B .v5 .v9 (.D .v6 .v8 .v9) (.B .v6 .v8 (.D .v3 .v4 .v6) (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v8 .v9 (.D .v1 .v6 .v8) (.F .v1 .v4)))))) (.P .v0 .v2 .v7)))) (.B .v6 .v7 (.B .v5 .v9 (.D .v6 .v8 .v9) (.B .v0 .v2 (.B .v4 .v8 (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c2) (.F .v6 .v9)) (.F .v4 .v8)) (.F .v0 .v2))) (.P .v1 .v2 .v7)))) (.B .v7 .v8 (.B .v5 .v9 (.D .v4 .v8 .v9) (.B .v0 .v2 (.B .v1 .v3 (.B .v4 .v8 (.D .v1 .v2 .v8) (.B .v6 .v7 (.D .v1 .v2 .v6) (.P .v2 .v5 .v7))) (.P .v0 .v3 .v5)) (.P .v0 .v2 .v5))) (.P .v0 .v5 .v7)))))))))))) (.B .v5 .v7 (.B .v0 .v1 (.D .v0 .v2 .v7) (.B .v0 .v3 (.D .v0 .v2 .v5) (.B .v1 .v2 (.D .v0 .v2 .v7) (.B .v2 .v3 (.D .v0 .v2 .v5) (.B .v4 .v7 (.D .v2 .v7 .v8) (.B .v4 .v8 (.D .v2 .v7 .v8) (.B .v5 .v6 (.D .v0 .v5 .v9) (.B .v6 .v9 (.D .v0 .v5 .v9) (.B .v4 .v5 (.B .v6 .v8 (.D .v5 .v8 .v9) (.B .v0 .v2 (.B .v1 .v3 (.D .v1 .v2 .v5) (.B .v5 .v8 (.D .v2 .v3 .v5) (.B .v6 .v7 (.B .v4 .v9 (.D .v7 .v8 .v9) (.B .v5 .v9 (.D .v0 .v5 .v7) (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v8 .v9 (.D .v0 .v7 .v8) (.F .v0 .v5)))))) (.P .v1 .v3 .v6)))) (.B .v6 .v7 (.B .v4 .v9 (.D .v7 .v8 .v9) (.B .v1 .v3 (.B .v5 .v8 (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c3) (.F .v7 .v9)) (.F .v5 .v8)) (.F .v1 .v3))) (.P .v0 .v3 .v6)))) (.B .v6 .v8 (.B .v4 .v9 (.D .v5 .v8 .v9) (.B .v0 .v2 (.B .v1 .v3 (.B .v5 .v8 (.D .v0 .v3 .v8) (.B .v6 .v7 (.D .v0 .v3 .v7) (.P .v3 .v4 .v6))) (.P .v1 .v3 .v4)) (.P .v1 .v2 .v4))) (.P .v1 .v4 .v6))))))))))) (.B .v4 .v7 (.B .v0 .v1 (.D .v1 .v2 .v7) (.B .v0 .v2 (.D .v1 .v2 .v7) (.B .v1 .v3 (.D .v1 .v2 .v4) (.B .v2 .v3 (.D .v1 .v2 .v4) (.B .v5 .v8 (.D .v2 .v7 .v8) (.B .v6 .v9 (.D .v1 .v4 .v9) (.B .v5 .v6 (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v8 .v9 (.D .v4 .v5 .v9) (.B .v4 .v9 (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v7 .v8 (.D .v5 .v8 .v9) (.B .v1 .v2 (.B .v6 .v8 (.B .v4 .v5 (.D .v4 .v8 .v9) (.B .v5 .v9 (.D .v3 .v8 .v9) (.F .v0 .v9))) (.P .v6 .v7 .v8)) (.P .v1 .v2 .v7)))) (.B .v4 .v5 (.B .v6 .v8 (.D .v4 .v8 .v9) (.B .v7 .v8 (.D .v5 .v8 .v9) (.B .v6 .v7 (.B .v5 .v9 (.D .v7 .v8 .v9) (.B .v0 .v3 (.B .v1 .v2 (.D .v0 .v2 .v4) (.F .v0 .v5)) (.F .v1 .v4))) (.P .v6 .v7 .v8)))) (.B .v1 .v2 (.B .v5 .v9 (.B .v6 .v7 (.D .v7 .v8 .v9) (.B .v6 .v8 (.D .v4 .v8 .v9) (.F .v1 .v9))) (.P .v4 .v5 .v9)) (.P .v1 .v2 .v4))))))) (.B .v4 .v5 (.B .v6 .v8 (.D .v4 .v8 .v9) (.B .v1 .v2 (.B .v0 .v3 (.D .v0 .v2 .v4) (.B .v4 .v8 (.D .v2 .v3 .v4) (.B .v6 .v7 (.B .v4 .v9 (.D .v1 .v4 .v7) (.B .v5 .v9 (.D .v7 .v8 .v9) (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v8 .v9 (.D .v1 .v7 .v8) (.F .v1 .v4)))))) (.P .v0 .v3 .v6)))) (.B .v6 .v7 (.B .v5 .v9 (.D .v7 .v8 .v9) (.B .v0 .v3 (.B .v4 .v8 (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c3) (.F .v7 .v9)) (.F .v4 .v8)) (.F .v0 .v3))) (.P .v1 .v3 .v6)))) (.B .v6 .v8 (.B .v5 .v9 (.D .v4 .v8 .v9) (.B .v0 .v3 (.B .v1 .v2 (.B .v4 .v8 (.D .v1 .v3 .v8) (.B .v6 .v7 (.D .v1 .v3 .v7) (.P .v3 .v5 .v6))) (.P .v0 .v2 .v5)) (.P .v0 .v3 .v5))) (.P .v0 .v5 .v6)))))))))) (.B .v5 .v6 (.B .v0 .v1 (.D .v0 .v3 .v6) (.B .v0 .v2 (.D .v0 .v3 .v5) (.B .v1 .v3 (.D .v0 .v3 .v6) (.B .v2 .v3 (.D .v0 .v3 .v5) (.B .v4 .v8 (.D .v3 .v6 .v8) (.B .v7 .v9 (.D .v0 .v5 .v9) (.B .v4 .v5 (.B .v7 .v8 (.D .v5 .v8 .v9) (.B .v0 .v3 (.B .v1 .v2 (.D .v1 .v3 .v5) (.B .v5 .v8 (.D .v2 .v3 .v5) (.B .v6 .v7 (.B .v4 .v9 (.D .v6 .v8 .v9) (.B .v5 .v9 (.D .v0 .v5 .v6) (.B .v6 .v8 (.D .v3 .v5 .v6) (.B .v6 .v9 (.D .v0 .v1 .v6) (.B .v8 .v9 (.D .v0 .v6 .v8) (.F .v0 .v5)))))) (.P .v1 .v2 .v7)))) (.B .v6 .v7 (.B .v4 .v9 (.D .v6 .v8 .v9) (.B .v1 .v2 (.B .v5 .v8 (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c2) (.F .v6 .v9)) (.F .v5 .v8)) (.F .v1 .v2))) (.P .v0 .v2 .v7)))) (.B .v7 .v8 (.B .v4 .v9 (.D .v5 .v8 .v9) (.B .v0 .v3 (.B .v1 .v2 (.B .v5 .v8 (.D .v0 .v2 .v8) (.B .v6 .v7 (.D .v0 .v2 .v6) (.P .v2 .v4 .v7))) (.P .v1 .v2 .v4)) (.P .v1 .v3 .v4))) (.P .v1 .v4 .v7))))))))) (.B .v4 .v8 (.B .v5 .v8 (.D .v2 .v3 .v8) (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c2) (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c0 .c3) (.B .v6 .v7 (.B .v2 .v3 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c0 .c2) (.B .v5 .v9 (.D .v6 .v8 .v9) (.B .v4 .v5 (.B .v1 .v2 (.D .v2 .v3 .v4) (.B .v1 .v3 (.D .v2 .v3 .v4) (.B .v6 .v8 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v7 .v8 (.D .v1 .v8 .v9) (.B .v0 .v1 (.B .v4 .v9 (.D .v1 .v6 .v9) (.F .v6 .v9)) (.F .v4 .v6)))) (.B .v7 .v8 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v0 .v1 (.B .v4 .v9 (.D .v1 .v6 .v9) (.F .v7 .v9)) (.F .v4 .v7))) (.F .v2 .v3))))) (.B .v6 .v8 (.B .v1 .v2 (.D .v1 .v3 .v8) (.B .v7 .v8 (.D .v1 .v8 .v9) (.P .v4 .v5 .v7))) (.P .v4 .v5 .v6))))) (.B .v6 .v8 (.B .v1 .v2 (.D .v1 .v3 .v8) (.B .v2 .v3 (.D .v1 .v3 .v8) (.B .v5 .v9 (.D .v3 .v8 .v9) (.P .v2 .v5 .v7)))) (.P .v5 .v6 .v7)))))) (.B .v5 .v8 (.B .v6 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c2) (.B .v7 .v9 (.C .c0 .c1 .c2 .c3 .c0 .c1 .c2 .c3 .c1 .c3) (.B .v6 .v7 (.B .v2 .v3 (.C .c0 .c1 .c2 .c2 .c0 .c1 .c3 .c3 .c1 .c2) (.B .v4 .v9 (.D .v6 .v8 .v9) (.B .v4 .v5 (.B .v0 .v2 (.D .v2 .v3 .v5) (.B .v0 .v3 (.D .v2 .v3 .v5) (.B .v6 .v8 (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v7 .v8 (.D .v0 .v8 .v9) (.B .v0 .v1 (.B .v5 .v9 (.D .v0 .v6 .v9) (.F .v6 .v9)) (.F .v5 .v6)))) (.B .v7 .v8 (.B .v1 .v2 (.D .v2 .v4 .v7) (.B .v0 .v1 (.B .v5 .v9 (.D .v0 .v6 .v9) (.F .v7 .v9)) (.F .v5 .v7))) (.F .v2 .v3))))) (.B .v6 .v8 (.B .v0 .v2 (.D .v0 .v3 .v8) (.B .v7 .v8 (.D .v0 .v8 .v9) (.P .v4 .v5 .v7))) (.P .v4 .v5 .v6))))) (.B .v6 .v8 (.B .v0 .v2 (.D .v0 .v3 .v8) (.B .v2 .v3 (.D .v0 .v3 .v8) (.B .v4 .v9 (.D .v3 .v8 .v9) (.P .v2 .v4 .v7)))) (.P .v4 .v6 .v7))))) (.B .v6 .v9 (.B .v7 .v9 (.D .v0 .v1 .v9) (.B .v4 .v5 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c1) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v6 .v7 (.B .v0 .v3 (.D .v0 .v1 .v6) (.B .v1 .v3 (.D .v0 .v1 .v6) (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v5 .v9 (.D .v3 .v8 .v9) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v4 .v8) (.F .v4 .v8)) (.F .v4 .v6)))) (.B .v5 .v9 (.B .v0 .v2 (.D .v0 .v5 .v7) (.B .v2 .v3 (.B .v6 .v8 (.D .v3 .v4 .v8) (.F .v5 .v8)) (.F .v5 .v6))) (.F .v0 .v1))))) (.B .v4 .v9 (.B .v0 .v3 (.D .v1 .v3 .v9) (.B .v5 .v9 (.D .v3 .v8 .v9) (.P .v5 .v6 .v7))) (.P .v4 .v6 .v7))))) (.B .v4 .v9 (.B .v0 .v1 (.D .v1 .v3 .v9) (.B .v0 .v3 (.D .v1 .v3 .v9) (.B .v5 .v9 (.D .v3 .v8 .v9) (.P .v4 .v5 .v7)))) (.P .v4 .v5 .v7)))) (.B .v4 .v5 (.B .v6 .v8 (.B .v0 .v3 (.D .v3 .v5 .v6) (.B .v1 .v3 (.D .v3 .v4 .v6) (.B .v2 .v3 (.D .v3 .v4 .v8) (.B .v7 .v8 (.D .v4 .v8 .v9) (.B .v7 .v9 (.D .v4 .v8 .v9) (.B .v6 .v7 (.B .v0 .v1 (.B .v4 .v9 (.D .v1 .v6 .v9) (.B .v5 .v9 (.D .v0 .v6 .v9) (.F .v6 .v9))) (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v5 .v9 (.D .v3 .v8 .v9) (.F .v4 .v6))) (.F .v6 .v9))) (.P .v4 .v6 .v7))))))) (.B .v6 .v7 (.B .v0 .v1 (.B .v2 .v3 (.C .c0 .c0 .c1 .c1 .c2 .c2 .c3 .c3 .c0 .c1) (.B .v4 .v9 (.D .v1 .v6 .v9) (.B .v5 .v9 (.D .v0 .v6 .v9) (.B .v7 .v9 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c2) (.B .v0 .v3 (.B .v1 .v3 (.B .v8 .v9 (.B .v7 .v8 (.B .v0 .v2 (.D .v2 .v5 .v7) (.B .v1 .v2 (.D .v2 .v4 .v7) (.F .v7 .v9))) (.F .v2 .v3)) (.F .v8 .v9)) (.F .v1 .v3)) (.F .v0 .v3)))))) (.B .v0 .v2 (.B .v5 .v9 (.D .v0 .v5 .v7) (.B .v7 .v8 (.D .v2 .v5 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v0 .v3 (.B .v2 .v3 (.B .v8 .v9 (.B .v4 .v9 (.B .v1 .v2 (.D .v1 .v4 .v7) (.B .v1 .v3 (.D .v1 .v4 .v6) (.F .v4 .v8))) (.F .v0 .v1)) (.F .v8 .v9)) (.F .v2 .v3)) (.F .v0 .v3))))) (.B .v1 .v2 (.B .v4 .v9 (.D .v1 .v4 .v7) (.B .v7 .v8 (.D .v2 .v4 .v7) (.B .v7 .v9 (.D .v0 .v1 .v7) (.B .v1 .v3 (.B .v2 .v3 (.B .v8 .v9 (.B .v0 .v3 (.B .v5 .v9 (.D .v0 .v5 .v6) (.F .v0 .v1)) (.F .v5 .v8)) (.F .v8 .v9)) (.F .v2 .v3)) (.F .v1 .v3))))) (.B .v4 .v9 (.B .v1 .v3 (.D .v1 .v4 .v6) (.B .v5 .v9 (.D .v6 .v8 .v9) (.B .v2 .v3 (.B .v7 .v8 (.D .v2 .v4 .v8) (.F .v4 .v8)) (.F .v4 .v7)))) (.B .v5 .v9 (.B .v0 .v3 (.D .v0 .v5 .v6) (.B .v2 .v3 (.B .v7 .v8 (.D .v2 .v4 .v8) (.F .v5 .v8)) (.F .v5 .v7))) (.F .v0 .v1)))))) (.B .v4 .v9 (.B .v5 .v9 (.B .v0 .v1 (.C .c0 .c0 .c1 .c2 .c3 .c3 .c1 .c2 .c0 .c3) (.B .v7 .v8 (.D .v2 .v8 .v9) (.B .v7 .v9 (.D .v2 .v8 .v9) (.P .v4 .v6 .v7)))) (.P .v5 .v6 .v7)) (.P .v4 .v6 .v7)))) (.B .v4 .v9 (.B .v5 .v9 (.B .v6 .v7 (.D .v6 .v8 .v9) (.B .v6 .v8 (.D .v3 .v8 .v9) (.B .v7 .v8 (.D .v2 .v8 .v9) (.B .v7 .v9 (.D .v2 .v8 .v9) (.P .v4 .v6 .v7))))) (.P .v4 .v5 .v6)) (.P .v4 .v5 .v6))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 4000000 in
private theorem ok10_3_12 : checkCert10 initPos10_3_12 initMax10_3_12 cert10_3_12 = true := by decide



/-! ### Part 8: Orbit Symmetry Reduction and Final Induction for n ≤ 10 -/

def bit4 (m : Nat) (i : Fin 4) : Bool := (m / (2 ^ i.1)) % 2 == 1
def pop4 (m : Nat) : Nat := b2n (bit4 m 0) + b2n (bit4 m 1) + b2n (bit4 m 2) + b2n (bit4 m 3)

def uVert : Fin 4 → V10 | ⟨0, _⟩ => .v0 | ⟨1, _⟩ => .v1 | ⟨2, _⟩ => .v2 | ⟨3, _⟩ => .v3
def pVert : Fin 4 → V10 | ⟨0, _⟩ => .v4 | ⟨1, _⟩ => .v5 | ⟨2, _⟩ => .v6 | ⟨3, _⟩ => .v7

def uVert9 (i : Fin 4) : V9 := ⟨uVert i, by fin_cases i <;> decide⟩
def pVert9 (i : Fin 4) : V9 := ⟨pVert i, by fin_cases i <;> decide⟩
def v8_9 : V9 := ⟨.v8, by decide⟩

def permOf (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2

def allP4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

def permsFix0 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]

def permsFix01 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2)]

def mask4Of (f : Fin 4 → Bool) : Fin 16 :=
  ⟨b2n (f 0) + 2 * b2n (f 1) + 4 * b2n (f 2) + 8 * b2n (f 3), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide⟩

lemma bit4_of_bits : ∀ b0 b1 b2 b3 : Bool, ∀ j : Fin 4,
    bit4 (b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3) j =
    match j with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 := by
  decide

lemma bit4_mask4Of (f : Fin 4 → Bool) (i : Fin 4) :
    bit4 (mask4Of f).1 i = f i := by
  have h := bit4_of_bits (f 0) (f 1) (f 2) (f 3) i
  fin_cases i <;> exact h

lemma mask4Of_pos_of_exists (f : Fin 4 → Bool) (h : ∃ i, f i = true) :
    0 < (mask4Of f).1 := by
  obtain ⟨i, hi⟩ := h
  have hpos : ∀ b0 b1 b2 b3 : Bool, (b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true) →
      0 < b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 := by decide
  refine hpos (f 0) (f 1) (f 2) (f 3) ?_
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

def pullMask4 (σ : Fin 4 → Fin 4) (m : Nat) : Nat :=
  b2n (bit4 m (σ 0)) + 2 * b2n (bit4 m (σ 1)) + 4 * b2n (bit4 m (σ 2)) + 8 * b2n (bit4 m (σ 3))

lemma pullMask4_lt_16 (σ : Fin 4 → Fin 4) (m : Nat) : pullMask4 σ m < 16 := by
  dsimp only [pullMask4]
  cases bit4 m (σ 0) <;> cases bit4 m (σ 1) <;> cases bit4 m (σ 2) <;> cases bit4 m (σ 3) <;> decide

lemma bit4_pullMask4 (σ : Fin 4 → Fin 4) (m : Nat) (i : Fin 4) :
    bit4 (pullMask4 σ m) i = bit4 m (σ i) := by
  have h := bit4_of_bits (bit4 m (σ 0)) (bit4 m (σ 1)) (bit4 m (σ 2)) (bit4 m (σ 3)) i
  fin_cases i <;> exact h

def isPerm4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  (List.finRange 4).all (fun i =>
    (List.finRange 4).all (fun j => !(permOf t i == permOf t j) || (i == j)))

lemma isPerm4_inj (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (h : isPerm4 t = true) :
    Function.Injective (permOf t) := by
  intro i j hij
  simp only [isPerm4, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  rcases h i j with hne | heq
  · exact absurd hij hne
  · exact heq

lemma allP4_isPerm4 : allP4.all isPerm4 = true := by decide
lemma permsFix0_isPerm4 : permsFix0.all isPerm4 = true := by decide
lemma permsFix01_isPerm4 : permsFix01.all isPerm4 = true := by decide

lemma allP4_inj (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (ht : t ∈ allP4) :
    Function.Injective (permOf t) :=
  isPerm4_inj t (List.all_eq_true.1 allP4_isPerm4 t ht)

lemma permsFix0_inj (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (ht : t ∈ permsFix0) :
    Function.Injective (permOf t) :=
  isPerm4_inj t (List.all_eq_true.1 permsFix0_isPerm4 t ht)

lemma permsFix01_inj (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (ht : t ∈ permsFix01) :
    Function.Injective (permOf t) :=
  isPerm4_inj t (List.all_eq_true.1 permsFix01_isPerm4 t ht)

def canon17 : List (Nat × Nat) :=
  [(1,1), (1,2), (3,3), (7,7), (15,15), (3,1), (7,1), (15,1), (7,3), (15,3), (15,7),
   (3,5), (7,9), (7,11), (3,4), (7,8), (3,12)]

lemma orbit9_exists :
    ∀ mA : Fin 16, mA.1 > 0 → ∃ t ∈ allP4, pullMask4 (permOf t) mA.1 ∈ ([1, 3, 7, 15] : List Nat) := by
  decide

lemma orbit17_exists :
    ∀ mA mB : Fin 16, mA.1 > 0 → mB.1 > 0 → pop4 mB.1 ≤ pop4 mA.1 →
      ∃ t ∈ allP4, (pullMask4 (permOf t) mA.1, pullMask4 (permOf t) mB.1) ∈ canon17 := by
  decide

lemma suborbit_1_1_exists :
    ∀ mP : Fin 16, ∃ t ∈ permsFix0,
      pullMask4 (permOf t) 1 = 1 ∧
      (pullMask4 (permOf t) mP.1 / 2) ∈ ([0, 1, 3, 7] : List Nat) := by
  decide

lemma suborbit_1_2_exists :
    ∀ mP : Fin 16, ∃ t ∈ permsFix01,
      pullMask4 (permOf t) 1 = 1 ∧ pullMask4 (permOf t) 2 = 2 ∧
      (pullMask4 (permOf t) mP.1 / 4) ∈ ([0, 1, 3] : List Nat) := by
  decide

lemma sub11_bits : ∀ q : Fin 16,
    (q.1 / 2 = 0 → (∀ i : Fin 4, bit4 0 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 14 i = true → bit4 q.1 i = false)) ∧
    (q.1 / 2 = 1 → (∀ i : Fin 4, bit4 2 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 12 i = true → bit4 q.1 i = false)) ∧
    (q.1 / 2 = 3 → (∀ i : Fin 4, bit4 6 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 8 i = true → bit4 q.1 i = false)) ∧
    (q.1 / 2 = 7 → (∀ i : Fin 4, bit4 14 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 0 i = true → bit4 q.1 i = false)) := by
  decide

lemma sub12_bits : ∀ q : Fin 16,
    (q.1 / 4 = 0 → (∀ i : Fin 4, bit4 0 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 12 i = true → bit4 q.1 i = false)) ∧
    (q.1 / 4 = 1 → (∀ i : Fin 4, bit4 4 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 8 i = true → bit4 q.1 i = false)) ∧
    (q.1 / 4 = 3 → (∀ i : Fin 4, bit4 12 i = true → bit4 q.1 i = true) ∧ (∀ i : Fin 4, bit4 0 i = true → bit4 q.1 i = false)) := by
  decide

def initPos9Spec (mA : Nat) (u v : V10) : Bool :=
  (u == v) || (v == .v9) ||
  (List.finRange 4).any (fun i =>
    (u == uVert i && v == pVert i) || (u == pVert i && v == uVert i) ||
    (bit4 mA i && ((u == .v8 && v == uVert i) || (u == uVert i && v == .v8))))

def initMax9Spec (mA : Nat) (u v : V10) : Bool :=
  !(u == .v9) && !(v == .v9) &&
  (List.finRange 4).all (fun i =>
    (List.finRange 4).all (fun j =>
      (i == j) || !((u == uVert i && v == pVert j) || (u == pVert j && v == uVert i))) &&
    (bit4 mA i || !((u == .v8 && v == uVert i) || (u == uVert i && v == .v8))))

def initPos10Spec (mA mB p8 : Nat) (u v : V10) : Bool :=
  (u == v) ||
  (List.finRange 4).any (fun i =>
    (u == uVert i && v == pVert i) || (u == pVert i && v == uVert i) ||
    (bit4 mA i && ((u == .v8 && v == uVert i) || (u == uVert i && v == .v8))) ||
    (bit4 mB i && ((u == .v9 && v == uVert i) || (u == uVert i && v == .v9))) ||
    (bit4 p8 i && ((u == .v8 && v == pVert i) || (u == pVert i && v == .v8))))

def initMax10Spec (mA mB f8 : Nat) (u v : V10) : Bool :=
  (List.finRange 4).all (fun i =>
    (List.finRange 4).all (fun j =>
      (i == j) || !((u == uVert i && v == pVert j) || (u == pVert j && v == uVert i))) &&
    (bit4 mA i || !((u == .v8 && v == uVert i) || (u == uVert i && v == .v8))) &&
    (bit4 mB i || !((u == .v9 && v == uVert i) || (u == uVert i && v == .v9))) &&
    (!bit4 f8 i || !((u == .v8 && v == pVert i) || (u == pVert i && v == .v8))))

lemma inv9_of_spec (G : SimpleGraph V9) (mA : Nat) (pos maxe : Graph10)
    (hpos_eq : ∀ u v : V10, u ≠ .v9 → (pos.row u).get v = initPos9Spec mA u v)
    (hmax_eq : ∀ u v : V10, u ≠ .v9 → (maxe.row u).get v = initMax9Spec mA u v)
    (hmatch : ∀ i : Fin 4, G.Adj (uVert9 i) (pVert9 i))
    (hpriv : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj (uVert9 i) (pVert9 j))
    (h8 : ∀ i : Fin 4, G.Adj v8_9 (uVert9 i) ↔ bit4 mA i = true) :
    Inv9 G pos maxe := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; rw [hpos_eq u.1 .v9 u.2]; simp [initPos9Spec]
  · intro u v hget
    rw [hpos_eq u.1 v.1 u.2] at hget
    simp only [initPos9Spec, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      List.mem_finRange, true_and] at hget
    rcases hget with (huv | hv9) | ⟨i, hcase⟩
    · exact Or.inl (Subtype.ext huv)
    · exact absurd hv9 v.2
    · rcases hcase with (⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hb, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · right
        have hu' : u = uVert9 i := Subtype.ext hu
        have hv' : v = pVert9 i := Subtype.ext hv
        rw [hu', hv']; exact hmatch i
      · right
        have hu' : u = pVert9 i := Subtype.ext hu
        have hv' : v = uVert9 i := Subtype.ext hv
        rw [hu', hv']; exact (hmatch i).symm
      · right
        have hu' : u = v8_9 := Subtype.ext hu
        have hv' : v = uVert9 i := Subtype.ext hv
        rw [hu', hv']; exact (h8 i).2 hb
      · right
        have hu' : u = uVert9 i := Subtype.ext hu
        have hv' : v = v8_9 := Subtype.ext hv
        rw [hu', hv']; exact ((h8 i).2 hb).symm
  · intro u; rw [hmax_eq u.1 .v9 u.2]; simp [initMax9Spec]
  · intro u v huv
    rw [hmax_eq u.1 v.1 u.2]
    simp only [initMax9Spec, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨u.2, v.2⟩, fun i => ⟨fun j => ?_, ?_⟩⟩
    · by_cases hij : i = j
      · exact Or.inl hij
      · right
        constructor
        · by_cases hu : u.1 = uVert i
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> fin_cases j <;> simp [uVert, pVert] at hu hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · have hu' : u = uVert9 i := Subtype.ext hu
              have hv' : v = pVert9 j := Subtype.ext hv
              exact hpriv i j hij (hu' ▸ hv' ▸ had)
          · exact Or.inl hu
        · by_cases hu : u.1 = pVert j
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> fin_cases j <;> simp [uVert, pVert] at hu hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · have hu' : u = pVert9 j := Subtype.ext hu
              have hv' : v = uVert9 i := Subtype.ext hv
              exact hpriv i j hij (hu' ▸ hv' ▸ had.symm)
          · exact Or.inl hu
    · by_cases hb : bit4 mA i = true
      · exact Or.inl hb
      · right
        constructor
        · by_cases hu : u.1 = .v8
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [uVert] at hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · have hu' : u = v8_9 := Subtype.ext hu
              have hv' : v = uVert9 i := Subtype.ext hv
              exact hb ((h8 i).1 (hu' ▸ hv' ▸ had))
          · exact Or.inl hu
        · by_cases hu : u.1 = uVert i
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [uVert] at hu <;> exact absurd (hu.symm.trans hv) (by decide)
            · have hu' : u = uVert9 i := Subtype.ext hu
              have hv' : v = v8_9 := Subtype.ext hv
              exact hb ((h8 i).1 (hu' ▸ hv' ▸ had.symm))
          · exact Or.inl hu

lemma inv10_of_spec (G : SimpleGraph V10) (mA mB p8 f8 : Nat) (pos maxe : Graph10)
    (hpos_eq : ∀ u v : V10, (pos.row u).get v = initPos10Spec mA mB p8 u v)
    (hmax_eq : ∀ u v : V10, (maxe.row u).get v = initMax10Spec mA mB f8 u v)
    (hmatch : ∀ i : Fin 4, G.Adj (uVert i) (pVert i))
    (hpriv : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj (uVert i) (pVert j))
    (h8 : ∀ i : Fin 4, G.Adj .v8 (uVert i) ↔ bit4 mA i = true)
    (h9 : ∀ i : Fin 4, G.Adj .v9 (uVert i) ↔ bit4 mB i = true)
    (hp8 : ∀ i : Fin 4, bit4 p8 i = true → G.Adj .v8 (pVert i))
    (hf8 : ∀ i : Fin 4, bit4 f8 i = true → ¬ G.Adj .v8 (pVert i)) :
    Inv10 G pos maxe := by
  refine ⟨?_, ?_⟩
  · intro u v hget
    rw [hpos_eq u v] at hget
    simp only [initPos10Spec, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      List.mem_finRange, true_and] at hget
    rcases hget with rfl | ⟨i, hcase⟩
    · exact Or.inl rfl
    · right
      rcases hcase with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
          ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hmatch i
      · exact (hmatch i).symm
      · exact (h8 i).2 hb
      · exact ((h8 i).2 hb).symm
      · exact (h9 i).2 hb
      · exact ((h9 i).2 hb).symm
      · exact hp8 i hb
      · exact (hp8 i hb).symm
  · intro u v huv
    rw [hmax_eq u v]
    simp only [initMax10Spec, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff]
    intro i
    refine ⟨⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases hij : i = j
      · exact Or.inl hij
      · right
        constructor
        · by_cases hu : u = uVert i
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> fin_cases j <;> simp [uVert, pVert] at hu hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hpriv i j hij (hu ▸ hv ▸ had)
          · exact Or.inl hu
        · by_cases hu : u = pVert j
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> fin_cases j <;> simp [uVert, pVert] at hu hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hpriv i j hij (hu ▸ hv ▸ had.symm)
          · exact Or.inl hu
    · by_cases hb : bit4 mA i = true
      · exact Or.inl hb
      · right
        constructor
        · by_cases hu : u = .v8
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [uVert] at hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hb ((h8 i).1 (hu ▸ hv ▸ had))
          · exact Or.inl hu
        · by_cases hu : u = uVert i
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [uVert] at hu <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hb ((h8 i).1 (hu ▸ hv ▸ had.symm))
          · exact Or.inl hu
    · by_cases hb : bit4 mB i = true
      · exact Or.inl hb
      · right
        constructor
        · by_cases hu : u = .v9
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [uVert] at hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hb ((h9 i).1 (hu ▸ hv ▸ had))
          · exact Or.inl hu
        · by_cases hu : u = uVert i
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [uVert] at hu <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hb ((h9 i).1 (hu ▸ hv ▸ had.symm))
          · exact Or.inl hu
    · by_cases hb : bit4 f8 i = true
      · right
        constructor
        · by_cases hu : u = .v8
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [pVert] at hv <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hf8 i hb (hu ▸ hv ▸ had)
          · exact Or.inl hu
        · by_cases hu : u = pVert i
          · right; intro hv
            rcases huv with rfl | had
            · fin_cases i <;> simp [pVert] at hu <;> exact absurd (hu.symm.trans hv) (by decide)
            · exact hf8 i hb (hu ▸ hv ▸ had.symm)
          · exact Or.inl hu
      · exact Or.inl (Bool.eq_false_iff.2 hb)

lemma isConn_of_iso {V U : Type} [Fintype V] [Fintype U] {G : SimpleGraph V} {K : SimpleGraph U}
    (e : G ≃g K) (hconn : IsConn K) : IsConn G := by
  classical
  intro S hSne hSnu
  let T : Finset U := S.image e
  have hTne : T.Nonempty := hSne.image e
  have hTnu : T ≠ Finset.univ := by
    intro h
    apply hSnu
    ext v
    simp only [mem_univ, iff_true]
    have hmem : e v ∈ T := h ▸ mem_univ (e v)
    obtain ⟨w, hw, hwv⟩ := mem_image.1 hmem
    exact e.injective hwv ▸ hw
  obtain ⟨u', hu', v', hv', hadj⟩ := hconn T hTne hTnu
  obtain ⟨u, huS, rfl⟩ := mem_image.1 hu'
  refine ⟨u, huS, e.symm v', ?_, ?_⟩
  · intro hmem
    exact hv' (mem_image.2 ⟨e.symm v', hmem, e.apply_symm_apply v'⟩)
  · rw [← e.map_rel_iff, e.apply_symm_apply]
    exact hadj

lemma isFourCrit_of_iso {V U : Type} [Fintype V] [Fintype U] {G : SimpleGraph V} {K : SimpleGraph U}
    (e : G ≃g K) (hcrit : IsFourCrit K) : IsFourCrit G := by
  classical
  intro u v huv hnadj
  have hne : e u ≠ e v := fun h => huv (e.injective h)
  have hna : ¬ K.Adj (e u) (e v) := fun h => hnadj (e.map_rel_iff.1 h)
  obtain ⟨D, hDc, hcases⟩ := hcrit (e u) (e v) hne hna
  refine ⟨D.image e.symm, ?_, ?_⟩
  · rw [card_image_of_injective _ e.symm.injective, hDc]
  · rcases hcases with ⟨hvD, hcov⟩ | ⟨huD, hcov⟩
    · left
      refine ⟨mem_image.2 ⟨e v, hvD, e.symm_apply_apply v⟩, fun x hxu => ?_⟩
      rcases hcov (e x) (fun h => hxu (e.injective h)) with hxD | ⟨d, hdD, hxd⟩
      · exact Or.inl (mem_image.2 ⟨e x, hxD, e.symm_apply_apply x⟩)
      · exact Or.inr ⟨e.symm d, mem_image.2 ⟨d, hdD, rfl⟩,
          e.map_rel_iff.1 (by rwa [e.apply_symm_apply])⟩
    · right
      refine ⟨mem_image.2 ⟨e u, huD, e.symm_apply_apply u⟩, fun x hxv => ?_⟩
      rcases hcov (e x) (fun h => hxv (e.injective h)) with hxD | ⟨d, hdD, hxd⟩
      · exact Or.inl (mem_image.2 ⟨e x, hxD, e.symm_apply_apply x⟩)
      · exact Or.inr ⟨e.symm d, mem_image.2 ⟨d, hdD, rfl⟩,
          e.map_rel_iff.1 (by rwa [e.apply_symm_apply])⟩

lemma closed_nbhd_card_of_iso {V U : Type} [Fintype V] [Fintype U]
    {G : SimpleGraph V} {K : SimpleGraph U} [DecidableRel G.Adj] [DecidableRel K.Adj]
    [DecidableEq V] [DecidableEq U] (e : G ≃g K) (u : V) :
    (univ.filter (fun x => x = u ∨ G.Adj u x)).card =
    (univ.filter (fun y => y = e u ∨ K.Adj (e u) y)).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with rfl | had
    · exact Or.inl rfl
    · exact Or.inr (e.map_rel_iff.2 had)
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨e.symm y, mem_filter.2 ⟨mem_univ _, ?_⟩, e.apply_symm_apply y⟩
    rcases hy with rfl | had
    · exact Or.inl (e.symm_apply_apply u)
    · exact Or.inr (e.map_rel_iff.1 (by rwa [e.apply_symm_apply]))

lemma vizing_of_goal9 {W : Type} [Fintype W] (G : SimpleGraph V9) (H : SimpleGraph W)
    (hG4 : dominationNumber G = 4) (hg : Goal9 G) :
    4 * dominationNumber H ≤ dominationNumber (G □ H) := by
  rcases hg with ⟨a, hinj, hpack⟩ | ⟨c, hc⟩
  · exact vizing_of_packing_pred G H 3 hG4 a hinj hpack
  · rw [← hG4]
    refine bg_left G H (fun v => ⟨(c v).1, by rw [hG4]; exact (c v).2⟩) fun u v huv heq => ?_
    have hval : (c u).1 = (c v).1 := Fin.mk.inj heq
    exact hc u v huv (Fin.ext hval)

lemma vizing_of_goal10 {W : Type} [Fintype W] (G : SimpleGraph V10) (H : SimpleGraph W)
    (hG4 : dominationNumber G = 4) (hg : Goal10 G) :
    4 * dominationNumber H ≤ dominationNumber (G □ H) := by
  rcases hg with ⟨a, hinj, hpack⟩ | ⟨c, hc⟩ | hne
  · exact vizing_of_packing_pred G H 3 hG4 a hinj hpack
  · rw [← hG4]
    refine bg_left G H (fun v => ⟨(c v).1, by rw [hG4]; exact (c v).2⟩) fun u v huv heq => ?_
    have hval : (c u).1 = (c v).1 := Fin.mk.inj heq
    exact hc u v huv (Fin.ext hval)
  · rcases hne with ⟨e⟩
    rw [← boxProd_congr_left e H]
    exact vizing_g1 H

def mapV9 {V : Type} (u p : Fin 4 → V) (x : V) : V9 → V
  | ⟨.v0, _⟩ => u 0 | ⟨.v1, _⟩ => u 1 | ⟨.v2, _⟩ => u 2 | ⟨.v3, _⟩ => u 3
  | ⟨.v4, _⟩ => p 0 | ⟨.v5, _⟩ => p 1 | ⟨.v6, _⟩ => p 2 | ⟨.v7, _⟩ => p 3
  | ⟨.v8, _⟩ => x
  | ⟨.v9, h⟩ => absurd rfl h

def mapV10 {V : Type} (u p : Fin 4 → V) (x y : V) : V10 → V
  | .v0 => u 0 | .v1 => u 1 | .v2 => u 2 | .v3 => u 3
  | .v4 => p 0 | .v5 => p 1 | .v6 => p 2 | .v7 => p 3
  | .v8 => x | .v9 => y

lemma mapV9_u {V : Type} (u p : Fin 4 → V) (x : V) (i : Fin 4) :
    mapV9 u p x (uVert9 i) = u i := by fin_cases i <;> rfl

lemma mapV9_p {V : Type} (u p : Fin 4 → V) (x : V) (i : Fin 4) :
    mapV9 u p x (pVert9 i) = p i := by fin_cases i <;> rfl

lemma mapV10_u {V : Type} (u p : Fin 4 → V) (x y : V) (i : Fin 4) :
    mapV10 u p x y (uVert i) = u i := by fin_cases i <;> rfl

lemma mapV10_p {V : Type} (u p : Fin 4 → V) (x y : V) (i : Fin 4) :
    mapV10 u p x y (pVert i) = p i := by fin_cases i <;> rfl


lemma mapV9_inj {V : Type} (u p : Fin 4 → V) (x : V)
    (hu : Function.Injective u) (hp : Function.Injective p)
    (hup : ∀ i j, u i ≠ p j) (hxu : ∀ i, x ≠ u i) (hxp : ∀ i, x ≠ p i) :
    Function.Injective (mapV9 u p x) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  cases a <;> cases b <;>
    first
    | rfl
    | exact absurd rfl ha
    | exact absurd rfl hb
    | exact absurd (hu h) (by decide)
    | exact absurd (hp h) (by decide)
    | exact absurd h (hup _ _)
    | exact absurd h.symm (hup _ _)
    | exact absurd h (hxu _)
    | exact absurd h.symm (hxu _)
    | exact absurd h (hxp _)
    | exact absurd h.symm (hxp _)

lemma mapV10_inj {V : Type} (u p : Fin 4 → V) (x y : V)
    (hu : Function.Injective u) (hp : Function.Injective p)
    (hup : ∀ i j, u i ≠ p j) (hxu : ∀ i, x ≠ u i) (hxp : ∀ i, x ≠ p i)
    (hyu : ∀ i, y ≠ u i) (hyp : ∀ i, y ≠ p i) (hxy : x ≠ y) :
    Function.Injective (mapV10 u p x y) := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | exact absurd (hu h) (by decide)
    | exact absurd (hp h) (by decide)
    | exact absurd h (hup _ _)
    | exact absurd h.symm (hup _ _)
    | exact absurd h (hxu _)
    | exact absurd h.symm (hxu _)
    | exact absurd h (hxp _)
    | exact absurd h.symm (hxp _)
    | exact absurd h (hyu _)
    | exact absurd h.symm (hyu _)
    | exact absurd h (hyp _)
    | exact absurd h.symm (hyp _)
    | exact absurd h hxy
    | exact absurd h.symm hxy

lemma vizing9_from_cert {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (hcard : Fintype.card V = 9) (hG4 : dominationNumber G = 4)
    (hconn : IsConn G) (hcrit : IsFourCrit G)
    (hdeg : ∀ v : V, (univ.filter (fun z => z = v ∨ G.Adj v z)).card ≤ 5)
    (u p : Fin 4 → V) (x : V)
    (hu_inj : Function.Injective u) (hp_inj : Function.Injective p)
    (hup : ∀ i j, u i ≠ p j) (hxu : ∀ i, x ≠ u i) (hxp : ∀ i, x ≠ p i)
    (hmatch : ∀ i, G.Adj (u i) (p i)) (hpriv : ∀ i j, i ≠ j → ¬ G.Adj (u i) (p j))
    (mA : Nat) (pos maxe : Graph10) (cert : Cert)
    (hpos_eq : ∀ a b : V10, a ≠ .v9 → (pos.row a).get b = initPos9Spec mA a b)
    (hmax_eq : ∀ a b : V10, a ≠ .v9 → (maxe.row a).get b = initMax9Spec mA a b)
    (hchk : checkCert9 pos maxe cert = true)
    (hx : ∀ i : Fin 4, G.Adj x (u i) ↔ bit4 mA i = true) :
    4 * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  have hinj := mapV9_inj u p x hu_inj hp_inj hup hxu hxp
  have hbij : Function.Bijective (mapV9 u p x) :=
    (Fintype.bijective_iff_injective_and_card (mapV9 u p x)).2 ⟨hinj, by rw [card_V9, hcard]⟩
  let eqv : V9 ≃ V := Equiv.ofBijective (mapV9 u p x) hbij
  let G' : SimpleGraph V9 := G.comap eqv
  let e : G' ≃g G := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
  have hG'4 : dominationNumber G' = 4 := (dominationNumber_congr e).trans hG4
  have hG'conn : IsConn G' := isConn_of_iso e hconn
  have hG'crit : IsFourCrit G' := isFourCrit_of_iso e hcrit
  have hG'deg : ∀ v : V9, (univ.filter (fun z => z = v ∨ G'.Adj v z)).card ≤ 5 := by
    intro v
    rw [closed_nbhd_card_of_iso e v]
    exact hdeg (e v)
  have hinv : Inv9 G' pos maxe := inv9_of_spec G' mA pos maxe hpos_eq hmax_eq
    (fun i => by change G.Adj (mapV9 u p x (uVert9 i)) (mapV9 u p x (pVert9 i)); rw [mapV9_u, mapV9_p]; exact hmatch i)
    (fun i j hij => by change ¬ G.Adj (mapV9 u p x (uVert9 i)) (mapV9 u p x (pVert9 j)); rw [mapV9_u, mapV9_p]; exact hpriv i j hij)
    (fun i => by change G.Adj (mapV9 u p x v8_9) (mapV9 u p x (uVert9 i)) ↔ _; rw [mapV9_u]; exact hx i)
  have hgoal := sound9 G' hG'4 hG'conn hG'crit hG'deg cert pos maxe hinv hchk
  rw [← boxProd_congr_left e H]
  exact vizing_of_goal9 G' H hG'4 hgoal

lemma vizing10_from_cert {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (hcard : Fintype.card V = 10) (hG4 : dominationNumber G = 4)
    (hconn : IsConn G) (hcrit : IsFourCrit G)
    (hdeg : ∀ v : V, (univ.filter (fun z => z = v ∨ G.Adj v z)).card ≤ 6)
    (u p : Fin 4 → V) (x y : V)
    (hu_inj : Function.Injective u) (hp_inj : Function.Injective p)
    (hup : ∀ i j, u i ≠ p j) (hxu : ∀ i, x ≠ u i) (hxp : ∀ i, x ≠ p i)
    (hyu : ∀ i, y ≠ u i) (hyp : ∀ i, y ≠ p i) (hxy : x ≠ y)
    (hmatch : ∀ i, G.Adj (u i) (p i)) (hpriv : ∀ i j, i ≠ j → ¬ G.Adj (u i) (p j))
    (mA mB p8 f8 : Nat) (pos maxe : Graph10) (cert : Cert)
    (hpos_eq : ∀ a b : V10, (pos.row a).get b = initPos10Spec mA mB p8 a b)
    (hmax_eq : ∀ a b : V10, (maxe.row a).get b = initMax10Spec mA mB f8 a b)
    (hchk : checkCert10 pos maxe cert = true)
    (hx : ∀ i : Fin 4, G.Adj x (u i) ↔ bit4 mA i = true)
    (hy : ∀ i : Fin 4, G.Adj y (u i) ↔ bit4 mB i = true)
    (hp8 : ∀ i : Fin 4, bit4 p8 i = true → G.Adj x (p i))
    (hf8 : ∀ i : Fin 4, bit4 f8 i = true → ¬ G.Adj x (p i)) :
    4 * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  have hinj := mapV10_inj u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy
  have hbij : Function.Bijective (mapV10 u p x y) :=
    (Fintype.bijective_iff_injective_and_card (mapV10 u p x y)).2 ⟨hinj, by rw [card_V10, hcard]⟩
  let eqv : V10 ≃ V := Equiv.ofBijective (mapV10 u p x y) hbij
  let G' : SimpleGraph V10 := G.comap eqv
  let e : G' ≃g G := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
  have hG'4 : dominationNumber G' = 4 := (dominationNumber_congr e).trans hG4
  have hG'conn : IsConn G' := isConn_of_iso e hconn
  have hG'crit : IsFourCrit G' := isFourCrit_of_iso e hcrit
  have hG'deg : ∀ v : V10, (univ.filter (fun z => z = v ∨ G'.Adj v z)).card ≤ 6 := by
    intro v
    rw [closed_nbhd_card_of_iso e v]
    exact hdeg (e v)
  have hinv : Inv10 G' pos maxe := inv10_of_spec G' mA mB p8 f8 pos maxe hpos_eq hmax_eq
    (fun i => by change G.Adj (mapV10 u p x y (uVert i)) (mapV10 u p x y (pVert i)); rw [mapV10_u, mapV10_p]; exact hmatch i)
    (fun i j hij => by change ¬ G.Adj (mapV10 u p x y (uVert i)) (mapV10 u p x y (pVert j)); rw [mapV10_u, mapV10_p]; exact hpriv i j hij)
    (fun i => by change G.Adj (mapV10 u p x y .v8) (mapV10 u p x y (uVert i)) ↔ _; rw [mapV10_u]; exact hx i)
    (fun i => by change G.Adj (mapV10 u p x y .v9) (mapV10 u p x y (uVert i)) ↔ _; rw [mapV10_u]; exact hy i)
    (fun i hb => by change G.Adj (mapV10 u p x y .v8) (mapV10 u p x y (pVert i)); rw [mapV10_p]; exact hp8 i hb)
    (fun i hb => by change ¬ G.Adj (mapV10 u p x y .v8) (mapV10 u p x y (pVert i)); rw [mapV10_p]; exact hf8 i hb)
  have hgoal := sound10 G' hG'4 hG'conn hG'crit hG'deg cert pos maxe hinv hchk
  rw [← boxProd_congr_left e H]
  exact vizing_of_goal10 G' H hG'4 hgoal



/-! ### Part 9: Dispatching n = 9 and n = 10 to Certificates and Final Strong Induction -/

lemma bc_frame {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG4 : dominationNumber G = 4) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ u p : Fin 4 → V,
      Function.Injective u ∧ Function.Injective p ∧ (∀ i j, u i ≠ p j) ∧
      (∀ i, G.Adj (u i) (p i)) ∧ (∀ i j, i ≠ j → ¬ G.Adj (u i) (p j)) ∧
      (∀ x : V, (∃ i, x = u i) ∨ ∃ i, G.Adj x (u i)) := by
  classical
  obtain ⟨D, hDc, hDdom, pf, hpf⟩ := bollobas_cockayne G hnoiso
  have hD4 : Fintype.card D = 4 := by rw [Fintype.card_coe, hDc, hG4]
  let eD : Fin 4 ≃ D := (Fintype.equivFinOfCardEq hD4).symm
  let u : Fin 4 → V := fun i => (eD i).1
  let p : Fin 4 → V := fun i => pf (u i)
  have hu_mem : ∀ i, u i ∈ D := fun i => (eD i).2
  have hu_inj : Function.Injective u := fun i j h => eD.injective (Subtype.ext h)
  have hmatch : ∀ i, G.Adj (u i) (p i) := fun i => (hpf (u i) (hu_mem i)).2.1
  have hpriv : ∀ i j, i ≠ j → ¬ G.Adj (u i) (p j) := fun i j hij =>
    (hpf (u j) (hu_mem j)).2.2 (u i) (hu_mem i) (fun h => hij (hu_inj h))
  have hp_inj : Function.Injective p := by
    intro i j h
    by_contra hij
    exact hpriv j i (Ne.symm hij) (h ▸ hmatch j)
  have hup : ∀ i j, u i ≠ p j := fun i j h => (hpf (u j) (hu_mem j)).1 (by dsimp only [p] at h; rw [← h]; exact hu_mem i)
  have hdom : ∀ x : V, (∃ i, x = u i) ∨ ∃ i, G.Adj x (u i) := by
    intro x
    rcases hDdom x with hxD | ⟨d, hdD, hxd⟩
    · exact Or.inl ⟨eD.symm ⟨x, hxD⟩, by simp [u]⟩
    · exact Or.inr ⟨eD.symm ⟨d, hdD⟩, by simpa [u] using hxd⟩
  exact ⟨u, p, hu_inj, hp_inj, hup, hmatch, hpriv, hdom⟩

lemma noiso_of_conn_card_gt_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : IsConn G) (hgt : 1 < Fintype.card V) : ∀ v : V, ∃ w : V, G.Adj v w := by
  classical
  intro v
  have hne : ({v} : Finset V) ≠ Finset.univ := by
    intro h
    have hc : Fintype.card V = 1 := by
      rw [← Finset.card_univ, ← h, Finset.card_singleton]
    omega
  obtain ⟨u, hu, w, _, hadj⟩ := hconn {v} (singleton_nonempty v) hne
  rw [mem_singleton] at hu
  exact ⟨w, hu ▸ hadj⟩

lemma vizing_n9_crit {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (hcard : Fintype.card V = 9) (hG4 : dominationNumber G = 4)
    (hconn : IsConn G) (hcrit : IsFourCrit G)
    (hdeg : ∀ v : V, (univ.filter (fun z => z = v ∨ G.Adj v z)).card ≤ 5) :
    4 * dominationNumber H ≤ dominationNumber (G □ H) := by
  have hnoiso := noiso_of_conn_card_gt_one G hconn (by omega)
  obtain ⟨u0, p0, hu0_inj, hp0_inj, hup0, hmatch0, hpriv0, hdom0⟩ := bc_frame G hG4 hnoiso
  let DP : Finset V := univ.image u0 ∪ univ.image p0
  have hdisj : Disjoint (univ.image u0) (univ.image p0) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := mem_image.1 hv1
    obtain ⟨j, _, hj⟩ := mem_image.1 hv2
    exact hup0 i j hj.symm
  have hDP : DP.card = 8 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hu0_inj,
      card_image_of_injective _ hp0_inj, card_univ, Fintype.card_fin]
  let R : Finset V := univ \ DP
  have hR1 : R.card = 1 := by
    have hs : R.card + DP.card = Fintype.card V := by
      rw [← card_univ]; exact card_sdiff_add_card_eq_card (subset_univ DP)
    omega
  obtain ⟨x, hxR⟩ := Finset.card_eq_one.1 hR1
  have hx_notDP : x ∉ DP := by
    have : x ∈ R := hxR ▸ mem_singleton_self x
    exact (mem_sdiff.1 this).2
  have hxu0 : ∀ i, x ≠ u0 i := fun i h => hx_notDP (mem_union_left _ (mem_image.2 ⟨i, mem_univ i, h.symm⟩))
  have hxp0 : ∀ i, x ≠ p0 i := fun i h => hx_notDP (mem_union_right _ (mem_image.2 ⟨i, mem_univ i, h.symm⟩))
  have hx_adj_ex : ∃ i : Fin 4, G.Adj x (u0 i) := by
    rcases hdom0 x with ⟨i, hi⟩ | h
    · exact absurd hi (hxu0 i)
    · exact h
  let mA : Fin 16 := mask4Of (fun i => decide (G.Adj x (u0 i)))
  have hmA_pos : 0 < mA.1 := mask4Of_pos_of_exists _ (let ⟨i, hi⟩ := hx_adj_ex; ⟨i, decide_eq_true hi⟩)
  obtain ⟨t, ht, horb⟩ := orbit9_exists mA hmA_pos
  let σ : Fin 4 → Fin 4 := permOf t
  have hσ_inj : Function.Injective σ := allP4_inj t ht
  let u : Fin 4 → V := fun i => u0 (σ i)
  let p : Fin 4 → V := fun i => p0 (σ i)
  have hu_inj : Function.Injective u := hu0_inj.comp hσ_inj
  have hp_inj : Function.Injective p := hp0_inj.comp hσ_inj
  have hup : ∀ i j, u i ≠ p j := fun i j => hup0 (σ i) (σ j)
  have hxu : ∀ i, x ≠ u i := fun i => hxu0 (σ i)
  have hxp : ∀ i, x ≠ p i := fun i => hxp0 (σ i)
  have hmatch : ∀ i, G.Adj (u i) (p i) := fun i => hmatch0 (σ i)
  have hpriv : ∀ i j, i ≠ j → ¬ G.Adj (u i) (p j) := fun i j hij =>
    hpriv0 (σ i) (σ j) (fun h => hij (hσ_inj h))
  have hx_bit : ∀ i : Fin 4, G.Adj x (u i) ↔ bit4 (pullMask4 σ mA.1) i = true := by
    intro i
    rw [bit4_pullMask4, bit4_mask4Of]
    exact (decide_eq_true_iff).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with h1 | h3 | h7 | h15
  · exact vizing9_from_cert G H hcard hG4 hconn hcrit hdeg u p x hu_inj hp_inj hup hxu hxp hmatch hpriv
      1 initPos9_1 initMax9_1 cert9_1 (by decide) (by decide) ok9_1 (by simpa [σ, h1] using hx_bit)
  · exact vizing9_from_cert G H hcard hG4 hconn hcrit hdeg u p x hu_inj hp_inj hup hxu hxp hmatch hpriv
      3 initPos9_2 initMax9_2 cert9_2 (by decide) (by decide) ok9_2 (by simpa [σ, h3] using hx_bit)
  · exact vizing9_from_cert G H hcard hG4 hconn hcrit hdeg u p x hu_inj hp_inj hup hxu hxp hmatch hpriv
      7 initPos9_3 initMax9_3 cert9_3 (by decide) (by decide) ok9_3 (by simpa [σ, h7] using hx_bit)
  · exact vizing9_from_cert G H hcard hG4 hconn hcrit hdeg u p x hu_inj hp_inj hup hxu hxp hmatch hpriv
      15 initPos9_4 initMax9_4 cert9_4 (by decide) (by decide) ok9_4 (by simpa [σ, h15] using hx_bit)

lemma vizing_n10_crit {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (hcard : Fintype.card V = 10) (hG4 : dominationNumber G = 4)
    (hconn : IsConn G) (hcrit : IsFourCrit G)
    (hdeg : ∀ v : V, (univ.filter (fun z => z = v ∨ G.Adj v z)).card ≤ 6) :
    4 * dominationNumber H ≤ dominationNumber (G □ H) := by
  have hnoiso := noiso_of_conn_card_gt_one G hconn (by omega)
  obtain ⟨u0, p0, hu0_inj, hp0_inj, hup0, hmatch0, hpriv0, hdom0⟩ := bc_frame G hG4 hnoiso
  let DP : Finset V := univ.image u0 ∪ univ.image p0
  have hdisj : Disjoint (univ.image u0) (univ.image p0) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := mem_image.1 hv1
    obtain ⟨j, _, hj⟩ := mem_image.1 hv2
    exact hup0 i j hj.symm
  have hDP : DP.card = 8 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hu0_inj,
      card_image_of_injective _ hp0_inj, card_univ, Fintype.card_fin]
  let R : Finset V := univ \ DP
  have hR2 : R.card = 2 := by
    have hs : R.card + DP.card = Fintype.card V := by
      rw [← card_univ]; exact card_sdiff_add_card_eq_card (subset_univ DP)
    omega
  obtain ⟨x0, y0, hxy0, hR2eq⟩ := Finset.card_eq_two.1 hR2
  have hx0_notDP : x0 ∉ DP := (mem_sdiff.1 (hR2eq ▸ mem_insert_self x0 {y0})).2
  have hy0_notDP : y0 ∉ DP := (mem_sdiff.1 (hR2eq ▸ mem_insert_of_mem (mem_singleton_self y0))).2
  let mX0 : Fin 16 := mask4Of (fun i => decide (G.Adj x0 (u0 i)))
  let mY0 : Fin 16 := mask4Of (fun i => decide (G.Adj y0 (u0 i)))
  have hpair : ∃ x y : V, x ≠ y ∧ x ∉ DP ∧ y ∉ DP ∧
      pop4 (mask4Of (fun i => decide (G.Adj y (u0 i)))).1 ≤
      pop4 (mask4Of (fun i => decide (G.Adj x (u0 i)))).1 := by
    by_cases hle : pop4 mY0.1 ≤ pop4 mX0.1
    · exact ⟨x0, y0, hxy0, hx0_notDP, hy0_notDP, hle⟩
    · exact ⟨y0, x0, hxy0.symm, hy0_notDP, hx0_notDP, Nat.le_of_not_le hle⟩
  obtain ⟨x, y, hxy, hx_notDP, hy_notDP, hpop⟩ := hpair
  have hxu0 : ∀ i, x ≠ u0 i := fun i h => hx_notDP (mem_union_left _ (mem_image.2 ⟨i, mem_univ i, h.symm⟩))
  have hxp0 : ∀ i, x ≠ p0 i := fun i h => hx_notDP (mem_union_right _ (mem_image.2 ⟨i, mem_univ i, h.symm⟩))
  have hyu0 : ∀ i, y ≠ u0 i := fun i h => hy_notDP (mem_union_left _ (mem_image.2 ⟨i, mem_univ i, h.symm⟩))
  have hyp0 : ∀ i, y ≠ p0 i := fun i h => hy_notDP (mem_union_right _ (mem_image.2 ⟨i, mem_univ i, h.symm⟩))
  let mA : Fin 16 := mask4Of (fun i => decide (G.Adj x (u0 i)))
  let mB : Fin 16 := mask4Of (fun i => decide (G.Adj y (u0 i)))
  have hmA_pos : 0 < mA.1 := by
    rcases hdom0 x with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd hi (hxu0 i)
    · exact mask4Of_pos_of_exists _ ⟨i, decide_eq_true hi⟩
  have hmB_pos : 0 < mB.1 := by
    rcases hdom0 y with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd hi (hyu0 i)
    · exact mask4Of_pos_of_exists _ ⟨i, decide_eq_true hi⟩
  obtain ⟨t, ht, horb⟩ := orbit17_exists mA mB hmA_pos hmB_pos hpop
  let σ : Fin 4 → Fin 4 := permOf t
  have hσ_inj : Function.Injective σ := allP4_inj t ht
  let u : Fin 4 → V := fun i => u0 (σ i)
  let p : Fin 4 → V := fun i => p0 (σ i)
  have hu_inj : Function.Injective u := hu0_inj.comp hσ_inj
  have hp_inj : Function.Injective p := hp0_inj.comp hσ_inj
  have hup : ∀ i j, u i ≠ p j := fun i j => hup0 (σ i) (σ j)
  have hxu : ∀ i, x ≠ u i := fun i => hxu0 (σ i)
  have hxp : ∀ i, x ≠ p i := fun i => hxp0 (σ i)
  have hyu : ∀ i, y ≠ u i := fun i => hyu0 (σ i)
  have hyp : ∀ i, y ≠ p i := fun i => hyp0 (σ i)
  have hmatch : ∀ i, G.Adj (u i) (p i) := fun i => hmatch0 (σ i)
  have hpriv : ∀ i j, i ≠ j → ¬ G.Adj (u i) (p j) := fun i j hij =>
    hpriv0 (σ i) (σ j) (fun h => hij (hσ_inj h))
  have hx_bit : ∀ i : Fin 4, G.Adj x (u i) ↔ bit4 (pullMask4 σ mA.1) i = true := by
    intro i; rw [bit4_pullMask4, bit4_mask4Of]; exact (decide_eq_true_iff).symm
  have hy_bit : ∀ i : Fin 4, G.Adj y (u i) ↔ bit4 (pullMask4 σ mB.1) i = true := by
    intro i; rw [bit4_pullMask4, bit4_mask4Of]; exact (decide_eq_true_iff).symm
  have hzero : ∀ i : Fin 4, bit4 0 i = true → False := by
    intro i h; fin_cases i <;> simp [bit4] at h
  simp only [canon17, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at horb
  rcases horb with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- (1, 1) split into 4 sub-orbits
    let mP : Fin 16 := mask4Of (fun i => decide (G.Adj x (p i)))
    obtain ⟨t2, ht2, hfix1, hsub⟩ := suborbit_1_1_exists mP
    let τ : Fin 4 → Fin 4 := permOf t2
    have hτ_inj : Function.Injective τ := permsFix0_inj t2 ht2
    let u2 : Fin 4 → V := fun i => u (τ i)
    let p2 : Fin 4 → V := fun i => p (τ i)
    have hx2 : ∀ i : Fin 4, G.Adj x (u2 i) ↔ bit4 1 i = true := by
      intro i; rw [← hfix1, bit4_pullMask4, ← hA]; exact hx_bit (τ i)
    have hy2 : ∀ i : Fin 4, G.Adj y (u2 i) ↔ bit4 1 i = true := by
      intro i; rw [← hfix1, bit4_pullMask4, ← hB]; exact hy_bit (τ i)
    let q : Fin 16 := ⟨pullMask4 τ mP.1, pullMask4_lt_16 τ mP.1⟩
    have hxp2 : ∀ i : Fin 4, G.Adj x (p2 i) ↔ bit4 q.1 i = true := by
      intro i; dsimp only [q, p2]; rw [bit4_pullMask4, bit4_mask4Of]; exact (decide_eq_true_iff).symm
    have hbits := sub11_bits q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with hq0 | hq1 | hq3 | hq7
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 1 0 14 initPos10_1_1_k0 initMax10_1_1_k0 cert10_1_1_k0 (by decide) (by decide) ok10_1_1_k0
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.1 hq0).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.1 hq0).2 i hb] at this; cases this)
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 1 2 12 initPos10_1_1_k1 initMax10_1_1_k1 cert10_1_1_k1 (by decide) (by decide) ok10_1_1_k1
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.2.1 hq1).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.2.1 hq1).2 i hb] at this; cases this)
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 1 6 8 initPos10_1_1_k2 initMax10_1_1_k2 cert10_1_1_k2 (by decide) (by decide) ok10_1_1_k2
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.2.2.1 hq3).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.2.2.1 hq3).2 i hb] at this; cases this)
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 1 14 0 initPos10_1_1_k3 initMax10_1_1_k3 cert10_1_1_k3 (by decide) (by decide) ok10_1_1_k3
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.2.2.2 hq7).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.2.2.2 hq7).2 i hb] at this; cases this)
  · -- (1, 2) split into 3 sub-orbits
    let mP : Fin 16 := mask4Of (fun i => decide (G.Adj x (p i)))
    obtain ⟨t2, ht2, hfix1, hfix2, hsub⟩ := suborbit_1_2_exists mP
    let τ : Fin 4 → Fin 4 := permOf t2
    have hτ_inj : Function.Injective τ := permsFix01_inj t2 ht2
    let u2 : Fin 4 → V := fun i => u (τ i)
    let p2 : Fin 4 → V := fun i => p (τ i)
    have hx2 : ∀ i : Fin 4, G.Adj x (u2 i) ↔ bit4 1 i = true := by
      intro i; rw [← hfix1, bit4_pullMask4, ← hA]; exact hx_bit (τ i)
    have hy2 : ∀ i : Fin 4, G.Adj y (u2 i) ↔ bit4 2 i = true := by
      intro i; rw [← hfix2, bit4_pullMask4, ← hB]; exact hy_bit (τ i)
    let q : Fin 16 := ⟨pullMask4 τ mP.1, pullMask4_lt_16 τ mP.1⟩
    have hxp2 : ∀ i : Fin 4, G.Adj x (p2 i) ↔ bit4 q.1 i = true := by
      intro i; dsimp only [q, p2]; rw [bit4_pullMask4, bit4_mask4Of]; exact (decide_eq_true_iff).symm
    have hbits := sub12_bits q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with hq0 | hq1 | hq3
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 2 0 12 initPos10_1_2_k0 initMax10_1_2_k0 cert10_1_2_k0 (by decide) (by decide) ok10_1_2_k0
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.1 hq0).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.1 hq0).2 i hb] at this; cases this)
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 2 4 8 initPos10_1_2_k1 initMax10_1_2_k1 cert10_1_2_k1 (by decide) (by decide) ok10_1_2_k1
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.2.1 hq1).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.2.1 hq1).2 i hb] at this; cases this)
    · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u2 p2 x y
        (hu_inj.comp hτ_inj) (hp_inj.comp hτ_inj) (fun i j => hup (τ i) (τ j))
        (fun i => hxu (τ i)) (fun i => hxp (τ i)) (fun i => hyu (τ i)) (fun i => hyp (τ i)) hxy
        (fun i => hmatch (τ i)) (fun i j hij => hpriv (τ i) (τ j) (fun h => hij (hτ_inj h)))
        1 2 12 0 initPos10_1_2_k2 initMax10_1_2_k2 cert10_1_2_k2 (by decide) (by decide) ok10_1_2_k2
        hx2 hy2 (fun i hb => (hxp2 i).2 ((hbits.2.2 hq3).1 i hb))
        (fun i hb had => by have := (hxp2 i).1 had; rw [(hbits.2.2 hq3).2 i hb] at this; cases this)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      3 3 0 0 initPos10_3_3 initMax10_3_3 cert10_3_3 (by decide) (by decide) ok10_3_3
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      7 7 0 0 initPos10_7_7 initMax10_7_7 cert10_7_7 (by decide) (by decide) ok10_7_7
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      15 15 0 0 initPos10_15_15 initMax10_15_15 cert10_15_15 (by decide) (by decide) ok10_15_15
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      3 1 0 0 initPos10_3_1 initMax10_3_1 cert10_3_1 (by decide) (by decide) ok10_3_1
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      7 1 0 0 initPos10_7_1 initMax10_7_1 cert10_7_1 (by decide) (by decide) ok10_7_1
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      15 1 0 0 initPos10_15_1 initMax10_15_1 cert10_15_1 (by decide) (by decide) ok10_15_1
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      7 3 0 0 initPos10_7_3 initMax10_7_3 cert10_7_3 (by decide) (by decide) ok10_7_3
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      15 3 0 0 initPos10_15_3 initMax10_15_3 cert10_15_3 (by decide) (by decide) ok10_15_3
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      15 7 0 0 initPos10_15_7 initMax10_15_7 cert10_15_7 (by decide) (by decide) ok10_15_7
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      3 5 0 0 initPos10_3_5 initMax10_3_5 cert10_3_5 (by decide) (by decide) ok10_3_5
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      7 9 0 0 initPos10_7_9 initMax10_7_9 cert10_7_9 (by decide) (by decide) ok10_7_9
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      7 11 0 0 initPos10_7_11 initMax10_7_11 cert10_7_11 (by decide) (by decide) ok10_7_11
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      3 4 0 0 initPos10_3_4 initMax10_3_4 cert10_3_4 (by decide) (by decide) ok10_3_4
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      7 8 0 0 initPos10_7_8 initMax10_7_8 cert10_7_8 (by decide) (by decide) ok10_7_8
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)
  · exact vizing10_from_cert G H hcard hG4 hconn hcrit hdeg u p x y hu_inj hp_inj hup hxu hxp hyu hyp hxy hmatch hpriv
      3 12 0 0 initPos10_3_12 initMax10_3_12 cert10_3_12 (by decide) (by decide) ok10_3_12
      (by simpa [σ, hA] using hx_bit) (by simpa [σ, hB] using hy_bit) (fun i h => (hzero i h).elim) (fun i h => (hzero i h).elim)

lemma vizing_card_le_ten : ∀ n : ℕ, n ≤ 10 →
    ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      Fintype.card V = n →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn10 V W _ _ G H hcard
    classical
    by_cases hle1 : dominationNumber G ≤ 1
    · exact vizing_gamma_le_one G H hle1
    by_cases h2 : dominationNumber G = 2
    · exact vizing_gamma_two G H h2
    by_cases h3 : dominationNumber G = 3
    · exact VizingThreeExtension.lift_three G H h3
    have hge4 : 4 ≤ dominationNumber G := by omega
    by_cases hconn : IsConn G
    · have hcard_ge4 : 4 ≤ Fintype.card V := by
        have hle : dominationNumber G ≤ (Finset.univ : Finset V).card :=
          le_card G _ (fun x => Or.inl (mem_coe.2 (mem_univ x)))
        rw [card_univ] at hle
        omega
      have hnoiso := noiso_of_conn_card_gt_one G hconn (by omega)
      have h2le : 2 * dominationNumber G ≤ Fintype.card V := two_mul_gamma_le_card G hnoiso
      by_cases h2eq : 2 * dominationNumber G = Fintype.card V
      · exact vizing_of_two_mul_gamma_eq_card G H hnoiso h2eq
      have hG4 : dominationNumber G = 4 := by omega
      have hn910 : Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
      obtain ⟨K, hGK, hKe, hKmax⟩ := VizingThreeExtension.extension G
      have hK4 : dominationNumber K = 4 := hKe.trans hG4
      have hKconn : IsConn K := by
        intro S hSne hSnu
        obtain ⟨u, hu, v, hv, hadj⟩ := hconn S hSne hSnu
        exact ⟨u, hu, v, hv, hGK hadj⟩
      have hKcrit : IsFourCrit K := by
        intro u v huv hnadj
        obtain ⟨D, hDc, hcases⟩ := VizingThreeExtension.nonedge_certificate K hKmax u v huv hnadj
        exact ⟨D, by omega, hcases⟩
      suffices hKviz : 4 * dominationNumber H ≤ dominationNumber (K □ H) by
        rw [hG4]
        exact hKviz.trans (gamma_anti (prod_mono hGK le_rfl))
      by_cases hhigh : ∃ v : V, Fintype.card V ≤ (univ.filter (fun x => x = v ∨ K.Adj v x)).card + 3
      · obtain ⟨v, hv⟩ := hhigh
        obtain ⟨a, hinj, hpack⟩ := exists_pack3_of_high_deg K hK4 v hv
        exact vizing_of_packing_pred K H 3 hK4 a hinj hpack
      · push Not at hhigh
        rcases hn910 with hn9 | hn10'
        · exact vizing_n9_crit K H hn9 hK4 hKconn hKcrit (fun v => by have := hhigh v; omega)
        · exact vizing_n10_crit K H hn10' hK4 hKconn hKcrit (fun v => by have := hhigh v; omega)
    · unfold IsConn at hconn
      push Not at hconn
      obtain ⟨S, hSne, hSnu, hcut⟩ := hconn
      exact vizing_of_disconnected G H S hSne hSnu hcut
        (fun G' hlt => ih _ (by omega) (by omega) G' H rfl)

end VizingSmall

theorem OMA.solution :
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3_H2_R1.H1 := by
  intro V W _ _ G H hle _ _
  exact VizingSmall.vizing_card_le_ten (Fintype.card V) hle G H rfl
