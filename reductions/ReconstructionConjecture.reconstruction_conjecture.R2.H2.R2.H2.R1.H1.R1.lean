import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the one-sided anchor alignment residual case:
1. H1 (proved in this run across all orders): Kelly counting on anchor embeddings of order
   n - 2 transfers anchor uniqueness from G to J and normalizes any hypomorphism between
   G and J to a core-fixing permutation fixing both u and v.
2. H2 (proved in this run across all orders): From a core-fixing hypomorphism on a
   one-sided changed set disjoint from N(v), proves exact neighbor-degree profile
   preservation at every vertex, global edge degree-product invariance, non-invariance of
   N(v) under t, and complete algebraic elimination of small orders n <= 5 (forcing 6 <= n).
3. H3 (single open step, strictly easier than the parent target):
   - Eliminates the side = True branch across all orders via exact complement duality
     G -> G^c (where J(G^c) = J(G)^c and L, R swap), fixing Q = False on L union R.
   - Eliminates all orders n <= 5, restricting to 6 <= Fintype.card V.
   - Converts the target conclusion from constructing an isomorphism into False under
     ¬ Nonempty (G ≃g J), eliminating all endpoint-swap isomorphic families.
   - Supplies anchor uniqueness on J, a core-fixing hypomorphism σ (σ u = u, σ v = v),
     exact vertex degrees and neighbor-degree profiles B(G, w, k) = B(J, σ w, k),
     non-invariance of Q under t, and global edge degree-product equality.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    3 ≤ Fintype.card V → u ≠ v →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj u (t y)))
    Hypomorphic G J →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (J.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) ∧
    ∃ σ : Equiv.Perm V, σ u = u ∧ σ v = v ∧
      ∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    3 ≤ Fintype.card V → u ≠ v →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∃ x, L x) →
    (∀ x, L x ∨ R x → ¬ Q x) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    ∀ σ : Equiv.Perm V, σ u = u → σ v = v →
      (∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ)) →
    6 ≤ Fintype.card V ∧
    (∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (Q (t z) ↔ Q z)) ∧
    (∀ w : V, J.degree (σ w) = G.degree w) ∧
    (∀ w : V, ∀ k : ℕ,
      (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
      (univ.filter (fun z => J.Adj (σ w) z ∧ J.degree z = k)).card) ∧
    (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0) =
      (∑ x : V, ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0)

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    6 ≤ Fintype.card V → u ≠ v → G.Connected → Gᶜ.Connected →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∃ x, L x) → (∀ x, L x ∨ R x → ¬ Q x) →
    (∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (Q (t z) ↔ Q z)) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    ¬ Nonempty (G ≃g J) →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (J.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0) =
      (∑ x : V, ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0) →
    ∀ σ : Equiv.Perm V, σ u = u → σ v = v →
      (∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ)) →
      (∀ w : V, J.degree (σ w) = G.degree w) →
      (∀ w : V, ∀ k : ℕ,
        (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
        (univ.filter (fun z => J.Adj (σ w) z ∧ J.degree z = k)).card) →
      False

section Helpers
variable {V : Type} [Fintype V]

private def mkJ (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj u (t y)))

omit [Fintype V] in
private lemma mkJ_adj_off (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {x y : V} (hx : x ≠ u) (hy : y ≠ u) :
    (mkJ G u t).Adj x y ↔ G.Adj x y := by
  simp only [mkJ, fromRel_adj, hx, hy]
  have sy := G.adj_comm x y
  have hne := fun h : G.Adj x y => h.ne
  tauto

omit [Fintype V] in
private lemma mkJ_adj_u (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {y : V} (hy : y ≠ u) :
    (mkJ G u t).Adj u y ↔ G.Adj u (t y) := by
  simp [mkJ, fromRel_adj, hy, hy.symm]

omit [Fintype V] in
private lemma mkJ_compl (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) (tu : t u = u) :
    mkJ Gᶜ u t = (mkJ G u t)ᶜ := by
  ext x y
  change (mkJ Gᶜ u t).Adj x y ↔ (x ≠ y ∧ ¬ (mkJ G u t).Adj x y)
  by_cases hxy : x = y
  · rw [hxy]; simp
  by_cases hxu : x = u
  · rw [hxu]
    have hyu : y ≠ u := fun e => hxy (hxu.trans e.symm)
    have hty : t y ≠ u := fun h => hyu (t.injective (h.trans tu.symm))
    rw [mkJ_adj_u Gᶜ u t hyu, mkJ_adj_u G u t hyu, compl_adj]
    simp [hyu.symm, hty.symm]
  by_cases hyu : y = u
  · rw [hyu]
    have htx : t x ≠ u := fun h => hxu (t.injective (h.trans tu.symm))
    rw [(mkJ Gᶜ u t).adj_comm, mkJ_adj_u Gᶜ u t hxu,
        (mkJ G u t).adj_comm, mkJ_adj_u G u t hxu, compl_adj]
    simp [hxu, htx.symm]
  · rw [mkJ_adj_off Gᶜ u t hxu hyu, mkJ_adj_off G u t hxu hyu, compl_adj]

omit [Fintype V] in
private lemma compl_iso_nonempty {W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    (f : A ≃g B) : Nonempty (Aᶜ ≃g Bᶜ) := by
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro a b
  change (f a ≠ f b ∧ ¬ B.Adj (f a) (f b)) ↔ (a ≠ b ∧ ¬ A.Adj a b)
  exact and_congr (not_congr f.injective.eq_iff) (not_congr f.map_rel_iff)

omit [Fintype V] in
private lemma induce_compl_eq (A : SimpleGraph V) (S : Set V) :
    (Aᶜ).induce S = (A.induce S)ᶜ := by
  ext a b
  change ((a : V) ≠ (b : V) ∧ ¬ A.Adj a b) ↔ (a ≠ b ∧ ¬ A.Adj a b)
  exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl

omit [Fintype V] in
private lemma compl_hypomorphic {A B : SimpleGraph V} (h : Hypomorphic A B) :
    Hypomorphic Aᶜ Bᶜ := by
  obtain ⟨σ, hc⟩ := h
  refine ⟨σ, fun w => ?_⟩
  obtain ⟨f⟩ := hc w
  rw [induce_compl_eq, induce_compl_eq]
  exact compl_iso_nonempty f

private lemma false_side_case (h1 : H1) (h2 : H2) (h3 : H3)
    (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (hn : 3 ≤ Fintype.card V) (ne : u ≠ v) (con : G.Connected) (ccon : Gᶜ.Connected)
    (unique : ∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u))
    (varied : ¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r))
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (best : ∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card)
    (nonempty : ∃ x, G.Adj u x ∧ ¬ G.Adj u (t x))
    (hside : ∀ x, (G.Adj u x ∧ ¬ G.Adj u (t x)) ∨ (¬ G.Adj u x ∧ G.Adj u (t x)) → ¬ G.Adj v x)
    (hyp : Hypomorphic G (mkJ G u t)) :
    Nonempty (G ≃g mkJ G u t) := by
  by_contra no
  obtain ⟨j_unique, σ, σu, σv, hσ⟩ := h1 G u v t hn ne unique tu tv ht hyp
  obtain ⟨hn6, hq_move, hdeg, hprof, hprod⟩ :=
    h2 G u v t hn ne varied tu tv ht best nonempty hside σ σu σv hσ
  exact h3 G u v t hn6 ne con ccon unique varied tu tv ht best nonempty hside
    hq_move no j_unique hprod σ σu σv hσ hdeg hprof

private lemma compl_loss_card_eq (G : SimpleGraph V) (u : V) (π : Equiv.Perm V) (hπ : π u = u) :
    (univ.filter (fun x => Gᶜ.Adj u x ∧ ¬ Gᶜ.Adj u (π x))).card =
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (π x))).card := by
  let P' := Gᶜ.Adj u
  have hcard : (univ.filter (fun x => P' (π x))).card = (univ.filter P').card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv π (fun _ => Iff.rfl))
  have h1 := card_filter_add_card_filter_not (s := univ.filter P') (fun x => P' (π x))
  have h2 := card_filter_add_card_filter_not (s := univ.filter (fun x => P' (π x))) P'
  simp only [filter_filter] at h1 h2
  have hcomm : (univ.filter (fun x => P' x ∧ P' (π x))) =
      (univ.filter (fun x => P' (π x) ∧ P' x)) := by
    ext x; simp [and_comm]
  have hlr : (univ.filter (fun x => P' x ∧ ¬ P' (π x))).card =
      (univ.filter (fun x => P' (π x) ∧ ¬ P' x)).card := by
    rw [hcomm] at h1; omega
  rw [hlr]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, P', compl_adj]
  by_cases hxu : x = u
  · rw [hxu, hπ]; simp
  · have hπx : π x ≠ u := fun e => hxu (π.injective (e.trans hπ.symm))
    simp [Ne.symm hxu, Ne.symm hπx, and_comm]

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 V _ G u v t hn ne con ccon unique varied tu tv ht
    _P _Q _d _L _R _joint best pairs nonempty ⟨side, hside⟩ _J hyp
  by_cases hs : side
  · have hside_true : ∀ x, (G.Adj u x ∧ ¬ G.Adj u (t x)) ∨ (¬ G.Adj u x ∧ G.Adj u (t x)) →
        G.Adj v x := fun x hx => (hside x hx).mpr hs
    have unique_c : ∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
        (Gᶜ.Adj (e i) (e j) ↔ Gᶜ.Adj i j)) →
        (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u) := by
      intro e he
      apply unique e
      intro i j hiu hiv hju hjv
      by_cases hij : i = j
      · rw [hij]; exact iff_of_false G.irrefl G.irrefl
      · have h := he i j hiu hiv hju hjv
        have hei : e i ≠ e j := e.injective.ne hij
        simp only [compl_adj] at h
        tauto
    have varied_c : ¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j →
        (Gᶜ.Adj i j ↔ r) := by
      rintro ⟨r, hr⟩
      refine varied ⟨¬ r, fun i j hiu hiv hju hjv hij => ?_⟩
      have h := hr i j hiu hiv hju hjv hij
      simp only [compl_adj] at h
      tauto
    have ht_c : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
        (Gᶜ.Adj (t i) (t j) ↔ Gᶜ.Adj i j) := by
      intro i j hiu hiv hju hjv
      by_cases hij : i = j
      · rw [hij]; exact iff_of_false Gᶜ.irrefl Gᶜ.irrefl
      · have hti : t i ≠ t j := t.injective.ne hij
        have h := ht i j hiu hiv hju hjv
        simp only [compl_adj]
        tauto
    have hside_c : ∀ x, (Gᶜ.Adj u x ∧ ¬ Gᶜ.Adj u (t x)) ∨ (¬ Gᶜ.Adj u x ∧ Gᶜ.Adj u (t x)) →
        ¬ Gᶜ.Adj v x := by
      intro x hx hvx
      have hxu : u ≠ x := by
        rintro rfl
        simp [tu] at hx
      have htxu : u ≠ t x := fun e => hxu (t.injective (tu.trans e))
      simp only [compl_adj] at hx
      have hgx : (G.Adj u x ∧ ¬ G.Adj u (t x)) ∨ (¬ G.Adj u x ∧ G.Adj u (t x)) := by tauto
      exact hvx.2 (hside_true x hgx)
    have best_c : ∀ e : Equiv.Perm V, e u = u →
        (∀ i j, i ≠ u → j ≠ u → (Gᶜ.Adj (e i) (e j) ↔ Gᶜ.Adj i j)) →
        (univ.filter (fun x => Gᶜ.Adj u x ∧ ¬ Gᶜ.Adj u (t x))).card ≤
        (univ.filter (fun x => Gᶜ.Adj u x ∧ ¬ Gᶜ.Adj u (t (e x)))).card := by
      intro e eu he
      have he_g : ∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j) := by
        intro i j hiu hju
        by_cases hij : i = j
        · rw [hij]; exact iff_of_false G.irrefl G.irrefl
        · have h := he i j hiu hju
          have hei : e i ≠ e j := e.injective.ne hij
          simp only [compl_adj] at h
          tauto
      have htu_e : (e.trans t) u = u := by simp [eu, tu]
      rw [compl_loss_card_eq G u t tu]
      change _ ≤ (univ.filter (fun x => Gᶜ.Adj u x ∧ ¬ Gᶜ.Adj u ((e.trans t) x))).card
      rw [compl_loss_card_eq G u (e.trans t) htu_e]
      exact best e eu he_g
    have nonempty_c : ∃ x, Gᶜ.Adj u x ∧ ¬ Gᶜ.Adj u (t x) := by
      obtain ⟨x₀, hx₀⟩ := nonempty
      obtain ⟨y₀, hy₀, _, _, _⟩ := pairs x₀ hx₀
      have hyu : y₀ ≠ u := fun e => hy₀.2.ne (tu.symm.trans (congrArg t e.symm))
      exact ⟨y₀, ⟨hyu.symm, hy₀.1⟩, fun h => h.2 hy₀.2⟩
    have hyp_c : Hypomorphic Gᶜ (mkJ Gᶜ u t) := by
      rw [mkJ_compl G u t tu]
      exact compl_hypomorphic hyp
    have hres_c : Nonempty (Gᶜ ≃g mkJ Gᶜ u t) := by
      apply false_side_case h1 h2 h3 Gᶜ u v t hn ne ccon (by simpa using con)
        unique_c varied_c tu tv ht_c _ nonempty_c hside_c hyp_c
      convert best_c
    obtain ⟨f_c⟩ := hres_c
    rw [mkJ_compl G u t tu] at f_c
    obtain ⟨f⟩ := compl_iso_nonempty f_c
    have hf : Nonempty (G ≃g mkJ G u t) := by
      simpa only [compl_compl] using (⟨f⟩ : Nonempty (Gᶜᶜ ≃g (mkJ G u t)ᶜᶜ))
    exact hf
  · have hside_false : ∀ x, (G.Adj u x ∧ ¬ G.Adj u (t x)) ∨ (¬ G.Adj u x ∧ G.Adj u (t x)) →
        ¬ G.Adj v x := fun x hx hq => hs ((hside x hx).mp hq)
    have hf : Nonempty (G ≃g mkJ G u t) := by
      apply false_side_case h1 h2 h3 G u v t hn ne con ccon unique varied tu tv ht _
        nonempty hside_false hyp
      convert best
    exact hf

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1
