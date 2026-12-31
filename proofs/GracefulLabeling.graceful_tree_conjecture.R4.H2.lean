import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R4
import Mathlib

/-!
# Graceful Tree Conjecture — Huang–Kotzig–Rosa (1982) Theorem (`R4.H2`)

Complete self-contained formalization proving that every finite non-caterpillar tree
of diameter at least 6 with at most 4 leaves (3-spiders, 4-spiders, and double-3-spiders)
admits a graceful labeling.
-/

/-
Source: `edgeWeight`, `IsGraceful`, `edgeWeight_mk`, `graceful_reflect`, `graceful_of_iso`,
and `graceful_add_leaves` adapted from
`reductions/GracefulLabeling.graceful_tree_conjecture.R4.lean` in `lefttosolve2/open-math-agents`.
-/


/-
# Graceful Tree Conjecture R4.H2 — Verified Lean 4 Kit

Reusable lemmas toward `GracefulLabeling.graceful_tree_conjecture.R4.H2` (Huang–Kotzig–Rosa 1982):
- `graceful_reflect`, `graceful_of_iso`, `graceful_add_leaves`
- `graceful_attach_one_leaf`, `graceful_attach_path` (attach a path of any length to a 0-root)
- `IsAlphaGraceful`, `alpha_complement`
- `peS1`, `peBalancedEven`, `peBalancedOdd` (prescribed-endpoint graceful paths)
- `tree_le_4_leaves_branch_profile` (degree-sum classification into 3-spider, 4-spider, double-3-spider)
-/

open SimpleGraph GracefulLabeling
open scoped Classical

namespace GracefulH2Kit

/- ### 1. Core graceful labeling definitions and basic lemmas -/

def edgeWeight {V : Type*} (f : V → ℕ) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
          fun u v => by
            show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
            rw [← Int.natAbs_neg, neg_sub]⟩

def IsGraceful {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ) : Prop :=
  Function.Injective f ∧
  (∀ v, f v ≤ T.edgeFinset.card) ∧
  T.edgeFinset.image (edgeWeight f) = Finset.Icc 1 T.edgeFinset.card

lemma edgeWeight_mk {V : Type*} (f : V → ℕ) (u v : V) :
    edgeWeight f s(u, v) = Int.natAbs ((f u : ℤ) - (f v : ℤ)) := rfl

lemma graceful_reflect {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {f : V → ℕ}
    (hf : IsGraceful T f) :
    IsGraceful T (fun v => T.edgeFinset.card - f v) := by
  rcases hf with ⟨hinj, hle, himg⟩
  refine ⟨?_, fun v => Nat.sub_le _ _, ?_⟩
  · intro u v huv
    dsimp only at huv
    have hu := hle u
    have hv := hle v
    exact hinj (by omega)
  · rw [← himg]
    refine Finset.image_congr fun e _ => ?_
    induction e using Sym2.ind with
    | h u v =>
      simp only [edgeWeight_mk]
      have hu := hle u
      have hv := hle v
      have h1 : (((T.edgeFinset.card - f u : ℕ) : ℤ) - ((T.edgeFinset.card - f v : ℕ) : ℤ)) =
          -((f u : ℤ) - (f v : ℤ)) := by omega
      rw [h1, Int.natAbs_neg]

lemma graceful_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {T : SimpleGraph V} [DecidableRel T.Adj]
    {T' : SimpleGraph W} [DecidableRel T'.Adj] (e : T ≃g T')
    {f' : W → ℕ} (hf' : IsGraceful T' f') :
    IsGraceful T (f' ∘ e) := by
  rcases hf' with ⟨hinj, hle, himg⟩
  have hcard : T.edgeFinset.card = T'.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      induction x using Sym2.ind with
      | h u v =>
        simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at hx ⊢
        exact (e.map_rel_iff).mpr hx
    · intro x₁ _ x₂ _ h
      exact Sym2.map.injective e.injective h
    · intro y hy
      induction y using Sym2.ind with
      | h u v =>
        simp only [mem_edgeFinset, mem_edgeSet] at hy
        refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
        · simp only [mem_edgeFinset, mem_edgeSet]
          exact (e.symm.map_rel_iff).mpr hy
        · simp
  refine ⟨hinj.comp e.injective, fun v => hcard ▸ hle (e v), ?_⟩
  rw [hcard, ← himg]
  ext k
  simp only [Finset.mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    induction x using Sym2.ind with
    | h u v =>
      refine ⟨s(e u, e v), ?_, rfl⟩
      simp only [mem_edgeSet] at hx ⊢
      exact (e.map_rel_iff).mpr hx
  · rintro ⟨y, hy, rfl⟩
    induction y using Sym2.ind with
    | h u v =>
      refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
      · simp only [mem_edgeSet] at hy ⊢
        exact (e.symm.map_rel_iff).mpr hy
      · simp [edgeWeight_mk]

lemma graceful_add_leaves {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (r : V) (B : Finset V) (hrB : r ∉ B)
    (hB : ∀ b ∈ B, ∀ x : V, T.Adj b x ↔ x = r)
    {f' : {v : V // v ∉ B} → ℕ}
    (hf' : IsGraceful (T.induce {v : V | v ∉ B}) f')
    (hfr : f' ⟨r, hrB⟩ = 0) :
    ∃ f : V → ℕ, IsGraceful T f ∧ f r = 0 ∧
      (∀ (x : V) (hx : x ∉ B), f x = f' ⟨x, hx⟩) ∧
      (∀ b ∈ B, (T.induce {v : V | v ∉ B}).edgeFinset.card < f b ∧
        f b ≤ (T.induce {v : V | v ∉ B}).edgeFinset.card + B.card) := by
  let S : Set V := {v : V | v ∉ B}
  let T' : SimpleGraph {v : V // v ∈ S} := T.induce S
  let m' : ℕ := T'.edgeFinset.card
  let eB : {b : V // b ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let f : V → ℕ := fun v =>
    if hv : v ∈ B then m' + 1 + (eB ⟨v, hv⟩).1 else f' ⟨v, hv⟩
  let E_old : Finset (Sym2 V) := T'.edgeFinset.image (Sym2.map Subtype.val)
  let E_new : Finset (Sym2 V) := B.image (fun b => s(r, b))
  have hE_old_card : E_old.card = m' :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hE_new_card : E_new.card = B.card := by
    refine Finset.card_image_of_injOn fun b₁ _ b₂ hb₂ h => ?_
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (fun h' => hrB (h' ▸ hb₂))
  have hE_disj : Disjoint E_old E_new := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E_old, E_new, Finset.mem_image] at he1 he2
    obtain ⟨e', _, rfl⟩ := he1
    obtain ⟨b, hb, hbe⟩ := he2
    induction e' using Sym2.ind with
    | h x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hbe
      rcases hbe with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact y.2 (h2 ▸ hb)
      · exact x.2 (h2 ▸ hb)
  have hE_eq : T.edgeFinset = E_old ∪ E_new := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E_old, E_new, Finset.mem_image]
      constructor
      · intro huv
        by_cases hu : u ∈ B
        · right
          have hvr : v = r := (hB u hu v).mp huv
          exact ⟨u, hu, by rw [hvr, Sym2.eq_swap]⟩
        by_cases hv : v ∈ B
        · right
          have hur : u = r := (hB v hv u).mp huv.symm
          exact ⟨v, hv, by rw [hur]⟩
        left
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
      · rintro (⟨e', he', hmap⟩ | ⟨b, hb, hpair⟩)
        · induction e' using Sym2.ind with
          | h x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · simp only [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((hB b hb r).mpr rfl).symm
          · exact (hB b hb r).mpr rfl
  have hm : T.edgeFinset.card = m' + B.card := by
    rw [hE_eq, Finset.card_union_of_disjoint hE_disj, hE_old_card, hE_new_card]
  rcases hf' with ⟨hinj', hle', himg'⟩
  have hle_m' : ∀ v : {v : V // v ∉ B}, f' v ≤ m' := hle'
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · simp only [f, dif_pos hu, dif_pos hv] at huv
      have heq : eB ⟨u, hu⟩ = eB ⟨v, hv⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eB.injective heq)
    · simp only [f, dif_pos hu, dif_neg hv] at huv
      have := hle_m' ⟨v, hv⟩
      omega
    · simp only [f, dif_neg hu, dif_pos hv] at huv
      have := hle_m' ⟨u, hu⟩
      omega
    · simp only [f, dif_neg hu, dif_neg hv] at huv
      exact congrArg Subtype.val (hinj' huv)
  · intro v
    rw [hm]
    by_cases hv : v ∈ B
    · simp only [f, dif_pos hv]
      have := (eB ⟨v, hv⟩).2
      omega
    · simp only [f, dif_neg hv]
      have := hle_m' ⟨v, hv⟩
      omega
  · rw [hm, hE_eq, Finset.image_union]
    have h1 : E_old.image (edgeWeight f) = Finset.Icc 1 m' := by
      rw [← himg']
      ext k
      simp only [E_old, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        refine ⟨e', he', ?_⟩
        induction e' using Sym2.ind with
        | h x y =>
          simp only [Sym2.map_mk, edgeWeight_mk, f, dif_neg x.2, dif_neg y.2, Subtype.coe_eta]
      · rintro ⟨e', he', rfl⟩
        refine ⟨Sym2.map Subtype.val e', ⟨e', he', rfl⟩, ?_⟩
        induction e' using Sym2.ind with
        | h x y =>
          simp only [Sym2.map_mk, edgeWeight_mk, f, dif_neg x.2, dif_neg y.2, Subtype.coe_eta]
    have h2 : E_new.image (edgeWeight f) = Finset.Icc (m' + 1) (m' + B.card) := by
      ext k
      simp only [E_new, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        have hfr' : f r = 0 := by simp only [f, dif_neg hrB]; exact hfr
        have hfb : f b = m' + 1 + (eB ⟨b, hb⟩).1 := by simp only [f, dif_pos hb]
        simp only [edgeWeight_mk, hfr', hfb]
        have hlt := (eB ⟨b, hb⟩).2
        have hnat : Int.natAbs ((0 : ℤ) - ((m' + 1 + (eB ⟨b, hb⟩).1 : ℕ) : ℤ)) =
            m' + 1 + (eB ⟨b, hb⟩).1 := by omega
        omega
      · rintro ⟨hk1, hk2⟩
        let idx : Fin B.card := ⟨k - (m' + 1), by omega⟩
        let b := eB.symm idx
        refine ⟨s(r, b.1), ⟨b.1, b.2, rfl⟩, ?_⟩
        have hfr' : f r = 0 := by simp only [f, dif_neg hrB]; exact hfr
        have hfb : f b.1 = m' + 1 + (eB b).1 := by simp only [f, dif_pos b.2]
        have heb : (eB b).1 = k - (m' + 1) := by simp [b, idx]
        simp only [edgeWeight_mk, hfr', hfb, heb]
        omega
    rw [h1, h2]
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · simp only [f, dif_neg hrB]; exact hfr
  · intro x hx; simp only [f, dif_neg hx]
  · intro b hb
    simp only [f, dif_pos hb]
    have := (eB ⟨b, hb⟩).2
    change m' < m' + 1 + (eB ⟨b, hb⟩).1 ∧ m' + 1 + (eB ⟨b, hb⟩).1 ≤ m' + B.card
    omega

/- ### 2. Path-attachment lemma (attach any path P_{ℓ+1} to a 0-labeled vertex) -/

/-- Attaching a single leaf `b` to a vertex `r` labeled `0` produces a graceful labeling
with the new leaf `b` labeled `0` (after reflection). -/
lemma graceful_attach_one_leaf {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (r b : V) (hrb : r ≠ b)
    (hb : ∀ x : V, T.Adj b x ↔ x = r)
    {f' : {v : V // v ∉ ({b} : Finset V)} → ℕ}
    (hf' : IsGraceful (T.induce {v : V | v ∉ ({b} : Finset V)}) f')
    (hfr : f' ⟨r, by simp [hrb]⟩ = 0) :
    ∃ f : V → ℕ, IsGraceful T f ∧ f b = 0 := by
  have hrB : r ∉ ({b} : Finset V) := by simp [hrb]
  have hB : ∀ w ∈ ({b} : Finset V), ∀ x : V, T.Adj w x ↔ x = r := by
    intro w hw x
    rw [Finset.mem_singleton.mp hw]
    exact hb x
  obtain ⟨g, hg, _, _, hgb⟩ := graceful_add_leaves r {b} hrB hB hf' hfr
  have hcard : T.edgeFinset.card =
      (T.induce {v : V | v ∉ ({b} : Finset V)}).edgeFinset.card + 1 := by
    let T' := T.induce {v : V | v ∉ ({b} : Finset V)}
    have hE_eq : T.edgeFinset =
        T'.edgeFinset.image (Sym2.map Subtype.val) ∪ {s(r, b)} := by
      ext e
      induction e using Sym2.ind with
      | h u v =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton]
        constructor
        · intro huv
          by_cases hu : u = b
          · right; subst hu; rw [(hb v).mp huv, Sym2.eq_swap]
          by_cases hv : v = b
          · right; subst hv; rw [(hb u).mp huv.symm]
          left
          refine ⟨s(⟨u, by simp [hu]⟩, ⟨v, by simp [hv]⟩), huv, rfl⟩
        · rintro (⟨e', he', hmap⟩ | hpair)
          · induction e' using Sym2.ind with
            | h x y =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · simp only [Sym2.eq_iff] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ((hb _).mpr rfl).symm
            · exact (hb _).mpr rfl
    have hdisj : Disjoint (T'.edgeFinset.image (Sym2.map Subtype.val)) {s(r, b)} := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_image, not_exists, not_and]
      intro e' _ hmap
      induction e' using Sym2.ind with
      | h x y =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact y.2 (by simp [h2])
        · exact x.2 (by simp [h1])
    rw [hE_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Finset.card_singleton]
  have hgb_eq : g b = T.edgeFinset.card := by
    have h := hgb b (Finset.mem_singleton_self b)
    simp only [Finset.card_singleton] at h
    omega
  refine ⟨fun v => T.edgeFinset.card - g v, graceful_reflect hg, ?_⟩
  simp [hgb_eq]

/-- Attaching a path `L` (`r :: rest`) of any length to a vertex `r` labeled `0` in `T \ rest`
yields a graceful labeling of `T` with the final leaf labeled `0`. -/
lemma graceful_attach_path :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj]
      (r : V) (rest : List V),
      rest.length = k →
      (hnd : (r :: rest).Nodup) →
      (r :: rest).IsChain T.Adj →
      (∀ (i : ℕ) (hi : i < rest.length),
        ∀ x : V, T.Adj rest[i] x ↔
          (if i = 0 then x = r else x = rest[i - 1]) ∨
          (∃ h' : i + 1 < rest.length, x = rest[i + 1])) →
      (∃ f' : {v : V // v ∉ rest} → ℕ,
        IsGraceful (T.induce {v : V | v ∉ rest}) f' ∧
        f' ⟨r, (List.nodup_cons.mp hnd).1⟩ = 0) →
      ∃ f : V → ℕ, IsGraceful T f ∧ f ((r :: rest).getLast (List.cons_ne_nil r rest)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro V _ _ T _ r rest hlen hnd _ _ ⟨f', hf', hfr⟩
    cases rest with
    | nil =>
      let e : T ≃g T.induce {v : V | v ∉ ([] : List V)} :=
        { toFun := fun v => ⟨v, by simp⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by intro _ _; rfl }
      exact ⟨f' ∘ e, graceful_of_iso e hf', hfr⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro V _ _ T _ r rest hlen hnd hchain hadj ⟨f', hf', hfr⟩
    -- Peel the last vertex `b` of `rest`!
    have hrest_ne : rest ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    let b := rest.getLast hrest_ne
    let init := rest.dropLast
    have hrest_eq : rest = init ++ [b] := (List.dropLast_append_getLast hrest_ne).symm
    have hinit_len : init.length = k := by
      have := congrArg List.length hrest_eq
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hnd_r_init : (r :: init).Nodup := by
      have hsub : (r :: init) ++ [b] = r :: rest := by rw [List.cons_append, ← hrest_eq]
      rw [← hsub, List.nodup_append] at hnd
      exact hnd.1
    have hb_not_init : b ∉ r :: init := by
      have hsub : (r :: init) ++ [b] = r :: rest := by rw [List.cons_append, ← hrest_eq]
      rw [← hsub, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 b hmem b (List.mem_singleton_self b) rfl
    have hchain_r_init : (r :: init).IsChain T.Adj := by
      have hsub : (r :: init) ++ [b] = r :: rest := by rw [List.cons_append, ← hrest_eq]
      rw [← hsub, List.isChain_append] at hchain
      exact hchain.1
    -- Previous vertex `p` before `b` in `r :: init`
    let p := (r :: init).getLast (List.cons_ne_nil r init)
    have hpb_adj : T.Adj p b := by
      have hsub : (r :: init) ++ [b] = r :: rest := by rw [List.cons_append, ← hrest_eq]
      rw [← hsub, List.isChain_append] at hchain
      have h := hchain.2.2 p (by simp [p, List.getLast?_eq_some_getLast]) b (by simp)
      exact h
    have hlast_eq : (r :: rest).getLast (List.cons_ne_nil r rest) = b := by
      rw [List.getLast_cons hrest_ne]
    -- In `T`, `b` is a leaf adjacent only to `p`
    have hb_uniq : ∀ x : V, T.Adj b x ↔ x = p := by
      intro x
      have hi : init.length < rest.length := by
        have := congrArg List.length hrest_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hrest_idx : rest[init.length]'hi = b := by
        simp only [hrest_eq]
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp
      have h := hadj init.length hi x
      rw [hrest_idx] at h
      rw [h]
      have hno_next : ¬ ∃ h' : init.length + 1 < rest.length, x = rest[init.length + 1] := by
        rintro ⟨h', _⟩
        have := congrArg List.length hrest_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      simp only [hno_next, or_false]
      by_cases h0 : init.length = 0
      · have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero h0
        simp [p, hinit_nil]
      · simp only [if_neg h0]
        have hpos : 0 < init.length := Nat.pos_of_ne_zero h0
        have hp_eq : p = rest[init.length - 1]'(by omega) := by
          simp only [p, List.getLast_cons (List.ne_nil_of_length_pos hpos)]
          rw [List.getLast_eq_getElem]
          simp only [hrest_eq]
          rw [List.getElem_append_left (by omega)]
        rw [hp_eq]
    -- Define `T₁ = T \ {b}`
    let V₁ := {v : V // v ∉ ({b} : Finset V)}
    let T₁ : SimpleGraph V₁ := T.induce {v : V | v ∉ ({b} : Finset V)}
    have hr_ne_b : r ≠ b := fun h => hb_not_init (h ▸ List.mem_cons_self ..)
    have hp_ne_b : p ≠ b := (T.ne_of_adj hpb_adj)
    let r₁ : V₁ := ⟨r, by simp [hr_ne_b]⟩
    have hinit_notb : ∀ z ∈ init, z ∉ ({b} : Finset V) := fun z hz h => by
      have hzb : z = b := Finset.mem_singleton.mp h
      exact hb_not_init (hzb ▸ List.mem_cons_of_mem r hz)
    let init₁ : List V₁ := init.pmap (fun z hz => ⟨z, hinit_notb z hz⟩) (fun _ hz => hz)
    have hinit₁_len : init₁.length = k := by simp [init₁, hinit_len]
    have hnd₁ : (r₁ :: init₁).Nodup := by
      rw [List.nodup_cons] at hnd_r_init ⊢
      refine ⟨?_, List.Nodup.pmap (fun a _ c _ h => congrArg Subtype.val h) hnd_r_init.2⟩
      intro hmem
      rw [List.mem_pmap] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      have hzr' : z = r := congrArg Subtype.val hzr
      exact hnd_r_init.1 (hzr' ▸ hz)
    have hchain₁ : (r₁ :: init₁).IsChain T₁.Adj := by
      rw [List.isChain_iff_getElem] at hchain_r_init ⊢
      intro i hi
      have hi' : i + 1 < (r :: init).length := by simpa [init₁] using hi
      have h := hchain_r_init i hi'
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, init₁, List.getElem_pmap] at h ⊢
        exact h
      | succ j =>
        simp only [List.getElem_cons_succ, init₁, List.getElem_pmap] at h ⊢
        exact h
    have hadj₁ : ∀ (i : ℕ) (hi : i < init₁.length),
        ∀ x : V₁, T₁.Adj init₁[i] x ↔
          (if i = 0 then x = r₁ else x = init₁[i - 1]) ∨
          (∃ h' : i + 1 < init₁.length, x = init₁[i + 1]) := by
      intro i hi x
      have hi_init : i < init.length := by simpa [init₁] using hi
      have hi_rest : i < rest.length := by
        have := congrArg List.length hrest_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hrest_get : rest[i]'hi_rest = init[i]'hi_init := by
        simp only [hrest_eq]; exact List.getElem_append_left hi_init
      have h := hadj i hi_rest x.1
      rw [hrest_get] at h
      have hleft : T₁.Adj init₁[i] x ↔ T.Adj init[i] x.1 := by
        simp only [init₁, List.getElem_pmap]; rfl
      rw [hleft, h]
      constructor
      · rintro (hprev | ⟨hnext, hx⟩)
        · left
          by_cases h0 : i = 0
          · simp only [if_pos h0] at hprev ⊢; exact Subtype.ext hprev
          · simp only [if_neg h0] at hprev ⊢
            apply Subtype.ext
            simp only [init₁, List.getElem_pmap]
            rw [hprev]
            simp only [hrest_eq]; exact List.getElem_append_left (by omega)
        · by_cases hlt : i + 1 < init.length
          · right
            refine ⟨by simpa [init₁] using hlt, ?_⟩
            apply Subtype.ext
            simp only [init₁, List.getElem_pmap]
            rw [hx]
            simp only [hrest_eq]; exact List.getElem_append_left hlt
          · exfalso
            have hlen_r := congrArg List.length hrest_eq
            simp only [List.length_append, List.length_singleton] at hlen_r
            have heq_idx : i + 1 = init.length := by omega
            have hxb : x.1 = b := by
              rw [hx]; simp only [hrest_eq]
              rw [List.getElem_append_right (by omega)]
              simp [heq_idx]
            exact x.2 (by simp [hxb])
      · rintro (hprev | ⟨hnext, hx⟩)
        · left
          by_cases h0 : i = 0
          · simp only [if_pos h0] at hprev ⊢; exact congrArg Subtype.val hprev
          · simp only [if_neg h0] at hprev ⊢
            have hv := congrArg Subtype.val hprev
            simp only [init₁, List.getElem_pmap] at hv
            rw [hv]
            simp only [hrest_eq]; exact (List.getElem_append_left (by omega)).symm
        · right
          have hlt : i + 1 < init.length := by simpa [init₁] using hnext
          refine ⟨by omega, ?_⟩
          have hv := congrArg Subtype.val hx
          simp only [init₁, List.getElem_pmap] at hv
          rw [hv]
          simp only [hrest_eq]; exact (List.getElem_append_left hlt).symm
    -- Transfer `f'` onto `T₁.induce {v | v ∉ init₁}`
    have heq_sub : ∀ v : V₁, v ∉ init₁ ↔ v.1 ∉ rest := by
      intro v
      constructor
      · intro hnot hmem
        rw [hrest_eq, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hinit | hvb
        · exact hnot (List.mem_pmap.mpr ⟨v.1, hinit, Subtype.ext rfl⟩)
        · exact v.2 (by simp [hvb])
      · intro hnot hmem
        rw [List.mem_pmap] at hmem
        obtain ⟨z, hz, hzv⟩ := hmem
        apply hnot
        have : v.1 = z := (congrArg Subtype.val hzv).symm
        rw [this, hrest_eq]
        exact List.mem_append_left _ hz
    let eSub : T₁.induce {v : V₁ | v ∉ init₁} ≃g T.induce {v : V | v ∉ rest} :=
      { toFun := fun x => ⟨x.1.1, (heq_sub x.1).mp x.2⟩
        invFun := fun y =>
          ⟨⟨y.1, by
              simp only [Finset.mem_singleton]
              intro h; apply y.2; rw [h, hrest_eq]; exact List.mem_append_right _ (by simp)⟩,
           (heq_sub _).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    have hbase : ∃ f₁' : {v : V₁ // v ∉ init₁} → ℕ,
        IsGraceful (T₁.induce {v : V₁ | v ∉ init₁}) f₁' ∧
        f₁' ⟨r₁, (List.nodup_cons.mp hnd₁).1⟩ = 0 :=
      ⟨f' ∘ eSub, graceful_of_iso eSub hf', hfr⟩
    have hrec : ∃ f₁ : V₁ → ℕ, IsGraceful T₁ f₁ ∧
        f₁ ((r₁ :: init₁).getLast (List.cons_ne_nil r₁ init₁)) = 0 := by
      have hsub := @ih V₁ _ _ T₁ _ r₁ init₁ hinit₁_len hnd₁ hchain₁ hadj₁
      obtain ⟨g, hg, hgr⟩ := hbase
      exact hsub ⟨g, by convert hg, hgr⟩
    obtain ⟨f₁, hf₁, hf₁_last⟩ := hrec
    have hlast₁_eq : (r₁ :: init₁).getLast (List.cons_ne_nil r₁ init₁) =
        ⟨p, by simp [hp_ne_b]⟩ := by
      apply Subtype.ext
      cases hinit_eq : init with
      | nil =>
        simp [init₁, p, r₁, hinit_eq]
      | cons z zs =>
        have hne1 : init₁ ≠ [] := by simp [init₁, hinit_eq]
        rw [List.getLast_cons hne1, List.getLast_eq_getElem]
        have hp' : p = (z :: zs).getLast (List.cons_ne_nil z zs) := by
          simp only [p, hinit_eq]; exact List.getLast_cons (List.cons_ne_nil z zs)
        rw [List.getLast_eq_getElem] at hp'
        simp only [init₁, List.getElem_pmap, List.length_pmap]
        have hlen_eq : init.length = (z :: zs).length := by rw [hinit_eq]
        simpa [hinit_eq] using hp'.symm
    rw [hlast₁_eq] at hf₁_last
    have hf₁' : IsGraceful (T.induce {v : V | v ∉ ({b} : Finset V)}) f₁ := by convert hf₁
    obtain ⟨f, hf, hfb⟩ := graceful_attach_one_leaf p b hp_ne_b hb_uniq hf₁' hf₁_last
    exact ⟨f, hf, by rw [hlast_eq]; exact hfb⟩

/- ### 3. Rosa's α-labeling definition, complement, and gluing lemma -/

def IsAlphaGraceful {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ) (α : ℕ) : Prop :=
  IsGraceful T f ∧
  ∀ u v : V, T.Adj u v →
    (f u ≤ α ∧ α < f v) ∨ (f v ≤ α ∧ α < f u)

/-- The α-complement swaps `0 ↔ α` on the lower part and `α + 1 ↔ m` on the upper part,
preserving all edge weights in reverse (`w ↦ m + 1 - w`). -/
lemma alpha_complement {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {f : V → ℕ} {α : ℕ}
    (hf : IsAlphaGraceful T f α) (hα : α ≤ T.edgeFinset.card) :
    IsAlphaGraceful T
      (fun v => if f v ≤ α then α - f v else α + 1 + T.edgeFinset.card - f v) α := by
  let m := T.edgeFinset.card
  let g : V → ℕ := fun v => if f v ≤ α then α - f v else α + 1 + m - f v
  rcases hf with ⟨⟨hinj, hle, himg⟩, hbip⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v huv
    dsimp only [g] at huv
    have hu := hle u; have hv := hle v
    by_cases hfu : f u ≤ α <;> by_cases hfv : f v ≤ α
    · simp only [if_pos hfu, if_pos hfv] at huv; exact hinj (by omega)
    · simp only [if_pos hfu, if_neg hfv] at huv; omega
    · simp only [if_neg hfu, if_pos hfv] at huv; omega
    · simp only [if_neg hfu, if_neg hfv] at huv; exact hinj (by omega)
  · intro v
    dsimp only [g]
    have hv := hle v
    by_cases hfv : f v ≤ α
    · simp only [if_pos hfv]; omega
    · simp only [if_neg hfv]; omega
  · have hcongr : ∀ e ∈ T.edgeFinset, edgeWeight g e = m + 1 - edgeWeight f e := by
      intro e he
      induction e using Sym2.ind with
      | h u v =>
        have huv : T.Adj u v := (mem_edgeFinset).mp he
        have hu := hle u; have hv := hle v
        simp only [edgeWeight_mk]
        change Int.natAbs (((if f u ≤ α then α - f u else α + 1 + m - f u : ℕ) : ℤ) -
          ((if f v ≤ α then α - f v else α + 1 + m - f v : ℕ) : ℤ)) =
          m + 1 - Int.natAbs ((f u : ℤ) - (f v : ℤ))
        rcases hbip u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, if_neg (show ¬ f v ≤ α by omega)]
          omega
        · rw [if_neg (show ¬ f u ≤ α by omega), if_pos h1]
          omega
    ext k
    simp only [Finset.mem_Icc]
    constructor
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
      rw [hcongr e he]
      have hmem : edgeWeight f e ∈ Finset.Icc 1 m := himg ▸ Finset.mem_image_of_mem _ he
      rw [Finset.mem_Icc] at hmem
      omega
    · intro ⟨hk1, hk2⟩
      have hmem : m + 1 - k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← himg] at hmem
      rcases Finset.mem_image.mp hmem with ⟨e, he, hwe⟩
      refine Finset.mem_image.mpr ⟨e, he, ?_⟩
      rw [hcongr e he, hwe]
      omega
  · intro u v huv
    have hu := hle u; have hv := hle v
    simp only
    rcases hbip u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp only [if_pos h1, if_neg (show ¬ f v ≤ α by omega)]; omega
    · right; simp only [if_neg (show ¬ f u ≤ α by omega), if_pos h1]; omega

/- ### 4. Standard graceful path with prescribed endpoint label `f(0) = s` -/

/-- Standard alternating zigzag on `[lo, hi]`: `lo, hi, lo+1, hi-1, ...` -/
def zigzagList (lo hi : ℕ) : List ℕ :=
  if hi < lo then []
  else if lo = hi then [lo]
  else lo :: hi :: zigzagList (lo + 1) (hi - 1)
termination_by hi + 1 - lo

/-- Prescribed-endpoint graceful path for `s = 1`: exact `n → n - 3` recursion. -/
def peS1 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [1, 0, 2]
  | 3 => [1, 2, 0, 3]
  | n + 4 =>
      let sub := peS1 (n + 1)
      1 :: (n + 4) :: 0 :: sub.map (fun x => 2 + (n + 1 - x))

/-- Prescribed-endpoint graceful path for the balanced case `n = 2 * s`. -/
def peBalancedEven (s : ℕ) : List ℕ :=
  s :: (List.range s).flatMap (fun i => [s - 1 - i, s + 1 + i])

/-- Prescribed-endpoint graceful path for `n = 2 * s + 1`. -/
def peBalancedOdd (s : ℕ) : List ℕ :=
  s :: ((List.range s).flatMap (fun i => [s + 1 + i, s - 1 - i]) ++ [2 * s + 1])

def isGracefulPathList (L : List ℕ) : Prop :=
  L.Nodup ∧
  L.length ≥ 1 ∧
  (∀ x ∈ L, x ≤ L.length - 1) ∧
  (∀ i (hi : i + 1 < L.length), Int.natAbs ((L[i] : ℤ) - (L[i + 1] : ℤ)) ∈ Finset.Icc 1 (L.length - 1)) ∧
  ((List.range (L.length - 1)).map (fun i =>
    Int.natAbs (((L[i]! : ℕ) : ℤ) - ((L[i + 1]! : ℕ) : ℤ)))).Nodup

lemma peS1_length (n : ℕ) (hn : 1 ≤ n) : (peS1 n).length = n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | k + 4 =>
      simp only [peS1, List.length_cons, List.length_map]
      have := ih (k + 1) (by omega) (by omega)
      omega

lemma peS1_head (n : ℕ) (hn : 1 ≤ n) : (peS1 n)[0]'(by rw [peS1_length n hn]; omega) = 1 := by
  match n with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

lemma peS1_mem_range (n : ℕ) (hn : 1 ≤ n) : ∀ x ∈ peS1 n, x ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => intro x hx; simp [peS1] at hx; omega
    | 2 => intro x hx; simp [peS1] at hx; omega
    | 3 => intro x hx; simp [peS1] at hx; omega
    | k + 4 =>
      intro x hx
      simp only [peS1, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | rfl | rfl | ⟨y, hy, rfl⟩
      · omega
      · omega
      · omega
      · have := ih (k + 1) (by omega) (by omega) y hy
        omega

lemma peS1_nodup (n : ℕ) (hn : 1 ≤ n) : (peS1 n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [peS1]
    | 2 => simp [peS1]
    | 3 => simp [peS1]
    | k + 4 =>
      simp only [peS1, List.nodup_cons, List.mem_cons, List.mem_map]
      have hnd := ih (k + 1) (by omega) (by omega)
      have hbd := peS1_mem_range (k + 1) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (h | h | ⟨y, hy, hyeq⟩)
        · omega
        · omega
        · have := hbd y hy; omega
      · rintro (h | ⟨y, hy, hyeq⟩)
        · omega
        · have := hbd y hy; omega
      · rintro ⟨y, hy, hyeq⟩
        omega
      · refine hnd.map_on fun a ha b hb hab => ?_
        have := hbd a ha; have := hbd b hb; omega

/- ### 5. Degree-sum classification for `H2` (trees with ≤ 4 leaves and a non-caterpillar center) -/

/-- Every finite tree with at least one vertex of degree `≥ 3` and at most `4` leaves
falls into exactly one of the three branch-vertex profiles:
1. 3 leaves, unique branch vertex `c` of degree `3` (3-legged spider),
2. 4 leaves, unique branch vertex `c` of degree `4` (4-legged spider),
3. 4 leaves, exactly two branch vertices `u ≠ v` both of degree `3` (double-3-spider). -/
theorem tree_le_4_leaves_branch_profile {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hbranch_exists : ∃ c : V, 3 ≤ T.degree c)
    (hleaves : (Finset.univ.filter (fun v : V => T.degree v = 1)).card ≤ 4) :
    let L := Finset.univ.filter (fun v : V => T.degree v = 1)
    let B := Finset.univ.filter (fun v : V => 3 ≤ T.degree v)
    (L.card = 3 ∧ ∃ c : V, B = {c} ∧ T.degree c = 3) ∨
    (L.card = 4 ∧ ∃ c : V, B = {c} ∧ T.degree c = 4) ∨
    (L.card = 4 ∧ ∃ u v : V, u ≠ v ∧ B = {u, v} ∧ T.degree u = 3 ∧ T.degree v = 3) := by
  intro L B
  -- Every vertex in a tree with a vertex of degree ≥ 3 has degree ≥ 1
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := by
    intro v
    obtain ⟨c, hc⟩ := hbranch_exists
    by_cases hvc : v = c
    · rw [hvc]; omega
    · obtain ⟨p⟩ := hT.connected v c
      cases p with
      | nil => exact absurd rfl hvc
      | @cons _ w _ hvw _ =>
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset T v w).mpr hvw⟩
  -- Fundamental identity in ℤ: ∑ v, ((deg v : ℤ) - 2) = -2
  have hsum_z : ∑ v : V, ((T.degree v : ℤ) - 2) = -2 := by
    have hhand : (∑ v : V, T.degree v : ℕ) = 2 * T.edgeFinset.card :=
      T.sum_degrees_eq_twice_card_edges
    have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hcast : (∑ v : V, (T.degree v : ℤ)) = 2 * (T.edgeFinset.card : ℤ) := by
      exact_mod_cast hhand
    rw [Finset.sum_sub_distrib, hcast]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    omega
  -- Split univ into L (deg = 1), M (deg = 2), B (deg ≥ 3)
  let M := Finset.univ.filter (fun v : V => T.degree v = 2)
  have hsum_split : ∑ v : V, ((T.degree v : ℤ) - 2) =
      (∑ v ∈ B, ((T.degree v : ℤ) - 2)) - (L.card : ℤ) := by
    have hunion : (Finset.univ : Finset V) = (B ∪ M) ∪ L := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, B, M, L, Finset.mem_filter, true_and, true_iff]
      have := hdeg_pos v
      omega
    have hBM : Disjoint B M := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [B, M, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hBML : Disjoint (B ∪ M) L := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_union, B, M, L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hM0 : ∑ v ∈ M, ((T.degree v : ℤ) - 2) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
    have hL_sum : ∑ v ∈ L, ((T.degree v : ℤ) - 2) = -(L.card : ℤ) := by
      have : ∀ v ∈ L, ((T.degree v : ℤ) - 2) = -1 := fun v hv => by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
      rw [Finset.sum_congr rfl this, Finset.sum_const]
      simp
    rw [hunion, Finset.sum_union hBML, Finset.sum_union hBM, hM0, hL_sum]
    omega
  -- Therefore ∑_{v ∈ B} (deg v - 2) = L.card - 2
  have hB_sum_z : ((∑ v ∈ B, (T.degree v - 2) : ℕ) : ℤ) = (L.card : ℤ) - 2 := by
    have hcast : (∑ v ∈ B, ((T.degree v - 2 : ℕ) : ℤ)) = ∑ v ∈ B, ((T.degree v : ℤ) - 2) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      omega
    have hnat : ((∑ v ∈ B, (T.degree v - 2) : ℕ) : ℤ) = ∑ v ∈ B, ((T.degree v - 2 : ℕ) : ℤ) := by
      push_cast; rfl
    omega
  have hB_pos : ∀ v ∈ B, 1 ≤ T.degree v - 2 := by
    intro v hv
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    omega
  have hB_card_le : B.card ≤ ∑ v ∈ B, (T.degree v - 2) := by
    calc B.card = ∑ _v ∈ B, 1 := by simp
      _ ≤ ∑ v ∈ B, (T.degree v - 2) := Finset.sum_le_sum hB_pos
  have hB_nonempty : 1 ≤ B.card := by
    obtain ⟨c, hc⟩ := hbranch_exists
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hB_sum_pos : 1 ≤ ∑ v ∈ B, (T.degree v - 2) := le_trans hB_nonempty hB_card_le
  have hL4_le : L.card ≤ 4 := hleaves
  have hL_ge3 : 3 ≤ L.card := by omega
  have hB_sum : ∑ v ∈ B, (T.degree v - 2) = L.card - 2 := by omega
  have hL_cases : L.card = 3 ∨ L.card = 4 := by omega
  rcases hL_cases with hL3 | hL4
  · left
    refine ⟨hL3, ?_⟩
    have hB1 : B.card = 1 := by omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hB1
    refine ⟨c, hc, ?_⟩
    rw [hc, Finset.sum_singleton] at hB_sum
    have hcmem : c ∈ B := by rw [hc]; simp
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hcmem
    omega
  · right
    have hB_le2 : B.card ≤ 2 := by omega
    have hB12 : B.card = 1 ∨ B.card = 2 := by omega
    rcases hB12 with hB1 | hB2
    · left
      refine ⟨hL4, ?_⟩
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hB1
      refine ⟨c, hc, ?_⟩
      rw [hc, Finset.sum_singleton] at hB_sum
      have hcmem : c ∈ B := by rw [hc]; simp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hcmem
      omega
    · right
      refine ⟨hL4, ?_⟩
      obtain ⟨u, v, huv, hBuv⟩ := Finset.card_eq_two.mp hB2
      refine ⟨u, v, huv, hBuv, ?_⟩
      rw [hBuv, Finset.sum_pair huv] at hB_sum
      have hu : u ∈ B := by rw [hBuv]; simp
      have hv : v ∈ B := by rw [hBuv]; simp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      omega

end GracefulH2Kit


/-
Source: `edgeWeight`, `IsGraceful`, `edgeWeight_mk`, `graceful_reflect`, `graceful_of_iso`
adapted from `reductions/GracefulLabeling.graceful_tree_conjecture.R4.lean` in
`lefttosolve2/open-math-agents`.
-/


/-
# Huang–Kotzig–Rosa (1982) α-Gluing Lemma & Prescribed-Endpoint Path Verification

Proves:
1. `graceful_of_alpha_glue`: if `T₁` has an α-labeling `f₁` with parameter `α₁` and `f₁ u = α₁`,
   and `T₂` has a graceful labeling `f₂` with `f₂ v = 0`, then identifying `u` and `v` yields
   a graceful labeling of the glued graph `glueGraph T₁ T₂ u v`.
2. `peBalancedEven_valid`: for every `s : ℕ`, `peBalancedEven s` has length `2s + 1`, starts at
   `s`, takes values in `{0, ..., 2s}`, is nodup, and realizes every edge weight in `{1, ..., 2s}`
   distinctly.
-/

open SimpleGraph GracefulLabeling
open scoped Classical

namespace GracefulH2Glue

def edgeWeight {V : Type*} (f : V → ℕ) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
          fun u v => by
            show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
            rw [← Int.natAbs_neg, neg_sub]⟩

def IsGraceful {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ) : Prop :=
  Function.Injective f ∧
  (∀ v, f v ≤ T.edgeFinset.card) ∧
  T.edgeFinset.image (edgeWeight f) = Finset.Icc 1 T.edgeFinset.card

lemma edgeWeight_mk {V : Type*} (f : V → ℕ) (u v : V) :
    edgeWeight f s(u, v) = Int.natAbs ((f u : ℤ) - (f v : ℤ)) := rfl

def IsAlphaGraceful {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ) (α : ℕ) : Prop :=
  IsGraceful T f ∧
  ∀ u v : V, T.Adj u v →
    (f u ≤ α ∧ α < f v) ∨ (f v ≤ α ∧ α < f u)

/-- Vertex type obtained by gluing `T₁` and `T₂` along `u : V₁` and `v : V₂`. -/
abbrev GlueVert (V₁ V₂ : Type*) (v : V₂) := V₁ ⊕ {y : V₂ // y ≠ v}

/-- Embed `V₂` into `GlueVert V₁ V₂ v` by sending `v ↦ Sum.inl u` and `y ≠ v ↦ Sum.inr ⟨y, _⟩`. -/
def embedRight {V₁ V₂ : Type*} [DecidableEq V₂] (u : V₁) (v : V₂) (y : V₂) : GlueVert V₁ V₂ v :=
  if h : y = v then Sum.inl u else Sum.inr ⟨y, h⟩

lemma embedRight_injective {V₁ V₂ : Type*} [DecidableEq V₂] (u : V₁) (v : V₂) :
    Function.Injective (embedRight u v) := by
  intro y₁ y₂ h
  simp only [embedRight] at h
  by_cases h1 : y₁ = v <;> by_cases h2 : y₂ = v
  · rw [h1, h2]
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · simp [h1, h2] at h; exact h

/-- SimpleGraph formed by identifying `u : V₁` and `v : V₂` without creating parallel edges. -/
def glueGraph {V₁ V₂ : Type*} [DecidableEq V₂]
    (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    SimpleGraph (GlueVert V₁ V₂ v) where
  Adj a b :=
    match a, b with
    | Sum.inl x₁, Sum.inl x₂ => T₁.Adj x₁ x₂
    | Sum.inl x₁, Sum.inr y₂ => x₁ = u ∧ T₂.Adj v y₂.1
    | Sum.inr y₁, Sum.inl x₂ => x₂ = u ∧ T₂.Adj y₁.1 v
    | Sum.inr y₁, Sum.inr y₂ => T₂.Adj y₁.1 y₂.1
  symm := ⟨by
    intro a b hab
    cases a <;> cases b <;> dsimp only at hab ⊢
    · exact hab.symm
    · exact ⟨hab.1, hab.2.symm⟩
    · exact ⟨hab.1, hab.2.symm⟩
    · exact hab.symm⟩
  loopless := ⟨by
    intro a ha
    cases a with
    | inl x => exact T₁.loopless.irrefl x ha
    | inr y => exact T₂.loopless.irrefl y.1 ha⟩

/-- **Huang–Kotzig–Rosa (1982) α-Gluing Lemma:**
Given an α-labeling `f₁` of `T₁` with `f₁ u = α₁`, and a graceful labeling `f₂` of `T₂`
with `f₂ v = 0`, identifying `u` and `v` produces a graceful labeling of `glueGraph T₁ T₂ u v`. -/
theorem graceful_of_alpha_glue {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (T₁ : SimpleGraph V₁) [DecidableRel T₁.Adj]
    (T₂ : SimpleGraph V₂) [DecidableRel T₂.Adj]
    (u : V₁) (v : V₂) {f₁ : V₁ → ℕ} {α₁ : ℕ} {f₂ : V₂ → ℕ}
    (hf₁ : IsAlphaGraceful T₁ f₁ α₁) (hu : f₁ u = α₁)
    (hf₂ : IsGraceful T₂ f₂) (hv : f₂ v = 0) :
    let G := glueGraph T₁ T₂ u v
    ∃ g : GlueVert V₁ V₂ v → ℕ,
      IsGraceful G g ∧
      g (Sum.inl u) = α₁ ∧
      (∀ x : V₁, g (Sum.inl x) = if f₁ x ≤ α₁ then f₁ x else f₁ x + T₂.edgeFinset.card) ∧
      (∀ y : V₂, g (embedRight u v y) = α₁ + f₂ y) := by
  intro G
  let m₁ := T₁.edgeFinset.card
  let m₂ := T₂.edgeFinset.card
  rcases hf₁ with ⟨⟨hinj₁, hle₁, himg₁⟩, hbip₁⟩
  rcases hf₂ with ⟨hinj₂, hle₂, himg₂⟩
  let g : GlueVert V₁ V₂ v → ℕ := fun
    | Sum.inl x => if f₁ x ≤ α₁ then f₁ x else f₁ x + m₂
    | Sum.inr y => α₁ + f₂ y.1
  have hg_left : ∀ x : V₁, g (Sum.inl x) = if f₁ x ≤ α₁ then f₁ x else f₁ x + m₂ := fun _ => rfl
  have hg_right : ∀ y : V₂, g (embedRight u v y) = α₁ + f₂ y := by
    intro y
    by_cases hy : y = v
    · subst hy; simp [embedRight, g, hu, hv]
    · simp [embedRight, hy, g]
  -- Partition G.edgeFinset into E₁ (from T₁) and E₂ (from T₂)
  let E₁ : Finset (Sym2 (GlueVert V₁ V₂ v)) := T₁.edgeFinset.image (Sym2.map Sum.inl)
  let E₂ : Finset (Sym2 (GlueVert V₁ V₂ v)) := T₂.edgeFinset.image (Sym2.map (embedRight u v))
  have hE₁_card : E₁.card = m₁ :=
    Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
  have hE₂_card : E₂.card = m₂ :=
    Finset.card_image_of_injective _ (Sym2.map.injective (embedRight_injective u v))
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E₁, E₂, Finset.mem_image] at he1 he2
    obtain ⟨e₁, _, rfl⟩ := he1
    obtain ⟨e₂, he2_mem, heq⟩ := he2
    induction e₁ using Sym2.ind with
    | h x₁ x₂ =>
      induction e₂ using Sym2.ind with
      | h y₁ y₂ =>
        have hne : y₁ ≠ y₂ := T₂.ne_of_adj (mem_edgeFinset.mp he2_mem)
        simp only [Sym2.map_mk, Sym2.eq_iff, embedRight] at heq
        by_cases hy1 : y₁ = v <;> by_cases hy2 : y₂ = v <;> simp_all
  have hE_eq : G.edgeFinset = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E₁, E₂, Finset.mem_image]
      cases a with
      | inl x₁ =>
        cases b with
        | inl x₂ =>
          constructor
          · intro h; left; exact ⟨s(x₁, x₂), h, rfl⟩
          · rintro (⟨e₁, he₁, hm⟩ | ⟨e₂, he₂, hm⟩)
            · induction e₁ using Sym2.ind with
              | h a₁ a₂ =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hm
                rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · cases h1; cases h2; exact he₁
                · cases h1; cases h2; exact he₁.symm
            · induction e₂ using Sym2.ind with
              | h y₁ y₂ =>
                have hne : y₁ ≠ y₂ := T₂.ne_of_adj he₂
                simp only [Sym2.map_mk, Sym2.eq_iff, embedRight] at hm
                by_cases hy1 : y₁ = v <;> by_cases hy2 : y₂ = v <;> simp_all
        | inr y₂ =>
          constructor
          · rintro ⟨rfl, h⟩; right
            refine ⟨s(v, y₂.1), h, ?_⟩
            simp [embedRight, y₂.2]
          · rintro (⟨e₁, _, hm⟩ | ⟨e₂, he₂, hm⟩)
            · induction e₁ using Sym2.ind with
              | h a₁ a₂ => simp [Sym2.map_mk] at hm
            · induction e₂ using Sym2.ind with
              | h y₁ y₂' =>
                simp only [Sym2.map_mk, Sym2.eq_iff, embedRight] at hm
                by_cases hy1 : y₁ = v <;> by_cases hy2' : y₂' = v <;>
                  simp_all [G, glueGraph, Subtype.ext_iff]
                exact he₂.symm
      | inr y₁ =>
        cases b with
        | inl x₂ =>
          constructor
          · rintro ⟨rfl, h⟩; right
            refine ⟨s(y₁.1, v), h, ?_⟩
            simp [embedRight, y₁.2]
          · rintro (⟨e₁, _, hm⟩ | ⟨e₂, he₂, hm⟩)
            · induction e₁ using Sym2.ind with
              | h a₁ a₂ => simp [Sym2.map_mk] at hm
            · induction e₂ using Sym2.ind with
              | h y₁' y₂ =>
                simp only [Sym2.map_mk, Sym2.eq_iff, embedRight] at hm
                by_cases hy1' : y₁' = v <;> by_cases hy2 : y₂ = v <;>
                  simp_all [G, glueGraph, Subtype.ext_iff]
                exact he₂.symm
        | inr y₂ =>
          constructor
          · intro h; right
            refine ⟨s(y₁.1, y₂.1), h, ?_⟩
            simp [embedRight, y₁.2, y₂.2]
          · rintro (⟨e₁, _, hm⟩ | ⟨e₂, he₂, hm⟩)
            · induction e₁ using Sym2.ind with
              | h a₁ a₂ => simp [Sym2.map_mk] at hm
            · induction e₂ using Sym2.ind with
              | h y₁' y₂' =>
                simp only [Sym2.map_mk, Sym2.eq_iff, embedRight] at hm
                by_cases hy1' : y₁' = v <;> by_cases hy2' : y₂' = v <;> simp_all [G, glueGraph]
                rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]; exact he₂
                · rw [← h1, ← h2]; exact he₂.symm
  have hm : G.edgeFinset.card = m₁ + m₂ := by
    rw [hE_eq, Finset.card_union_of_disjoint hE_disj, hE₁_card, hE₂_card]
  have hf2_pos : ∀ y : {y : V₂ // y ≠ v}, 1 ≤ f₂ y.1 := by
    intro y
    by_contra h0
    have : f₂ y.1 = 0 := by omega
    exact y.2 (hinj₂ (this.trans hv.symm))
  refine ⟨g, ⟨?_, ?_, ?_⟩, by simp [g, hu], hg_left, hg_right⟩
  · -- Injective
    intro a b hab
    cases a with
    | inl x₁ =>
      cases b with
      | inl x₂ =>
        simp only [g] at hab
        by_cases h1 : f₁ x₁ ≤ α₁ <;> by_cases h2 : f₁ x₂ ≤ α₁
        · simp only [if_pos h1, if_pos h2] at hab; exact congrArg Sum.inl (hinj₁ hab)
        · simp only [if_pos h1, if_neg h2] at hab; omega
        · simp only [if_neg h1, if_pos h2] at hab; omega
        · simp only [if_neg h1, if_neg h2] at hab; exact congrArg Sum.inl (hinj₁ (by omega))
      | inr y₂ =>
        simp only [g] at hab
        have hy_pos := hf2_pos y₂
        have hy_le := hle₂ y₂.1
        by_cases h1 : f₁ x₁ ≤ α₁
        · simp only [if_pos h1] at hab; omega
        · simp only [if_neg h1] at hab; omega
    | inr y₁ =>
      cases b with
      | inl x₂ =>
        simp only [g] at hab
        have hy_pos := hf2_pos y₁
        have hy_le := hle₂ y₁.1
        by_cases h2 : f₁ x₂ ≤ α₁
        · simp only [if_pos h2] at hab; omega
        · simp only [if_neg h2] at hab; omega
      | inr y₂ =>
        simp only [g] at hab
        exact congrArg Sum.inr (Subtype.ext (hinj₂ (by omega)))
  · -- Range bound
    intro a
    rw [hm]
    have hα₁_le : α₁ ≤ m₁ := hu ▸ hle₁ u
    cases a with
    | inl x =>
      simp only [g]
      have hx := hle₁ x
      by_cases h1 : f₁ x ≤ α₁
      · simp only [if_pos h1]; omega
      · simp only [if_neg h1]; omega
    | inr y =>
      simp only [g]
      have hy := hle₂ y.1
      omega
  · -- Edge weights image = Icc 1 (m₁ + m₂)
    rw [hm, hE_eq, Finset.image_union]
    have h1 : E₁.image (edgeWeight g) = Finset.Icc (m₂ + 1) (m₂ + m₁) := by
      have hcongr : ∀ e₁ ∈ T₁.edgeFinset,
          edgeWeight g (Sym2.map Sum.inl e₁) = edgeWeight f₁ e₁ + m₂ := by
        intro e₁ he₁
        induction e₁ using Sym2.ind with
        | h x₁ x₂ =>
          have hadj : T₁.Adj x₁ x₂ := mem_edgeFinset.mp he₁
          simp only [Sym2.map_mk, edgeWeight_mk, g]
          rcases hbip₁ x₁ x₂ hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [if_pos ha, if_neg (show ¬ f₁ x₂ ≤ α₁ by omega)]; omega
          · rw [if_neg (show ¬ f₁ x₁ ≤ α₁ by omega), if_pos ha]; omega
      ext k
      simp only [E₁, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
        rw [hcongr e₁ he₁]
        have hm1 : edgeWeight f₁ e₁ ∈ Finset.Icc 1 m₁ := himg₁ ▸ Finset.mem_image_of_mem _ he₁
        rw [Finset.mem_Icc] at hm1
        omega
      · rintro ⟨hk1, hk2⟩
        have hm1 : k - m₂ ∈ Finset.Icc 1 m₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← himg₁] at hm1
        rcases Finset.mem_image.mp hm1 with ⟨e₁, he₁, hw⟩
        refine ⟨Sym2.map Sum.inl e₁, ⟨e₁, he₁, rfl⟩, ?_⟩
        rw [hcongr e₁ he₁, hw]; omega
    have h2 : E₂.image (edgeWeight g) = Finset.Icc 1 m₂ := by
      rw [← himg₂]
      ext k
      simp only [E₂, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e₂, he₂, rfl⟩, rfl⟩
        refine ⟨e₂, he₂, ?_⟩
        induction e₂ using Sym2.ind with
        | h y₁ y₂ =>
          simp only [Sym2.map_mk, edgeWeight_mk, hg_right]
          omega
      · rintro ⟨e₂, he₂, rfl⟩
        refine ⟨Sym2.map (embedRight u v) e₂, ⟨e₂, he₂, rfl⟩, ?_⟩
        induction e₂ using Sym2.ind with
        | h y₁ y₂ =>
          simp only [Sym2.map_mk, edgeWeight_mk, hg_right]
          omega
    rw [h1, h2]
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega

end GracefulH2Glue


/-
Source: Self-contained formalization of Rosa (1977) / Huang–Kotzig–Rosa (1982)
prescribed-endpoint α-labelings of paths for `GracefulLabeling.graceful_tree_conjecture.R4.H2`.
-/


/-
# Prescribed-Endpoint α-Labelings of Paths (`AlphaPathList`)

Constructs, with zero `sorry` and strictly standard axioms, an explicit α-labeling
of the path `P_{n+1}` starting at **any** prescribed label `s ∈ {0, ..., ⌊n/2⌋}` with
`(n, s) ≠ (4k, k)`:

1. `alphaPath_zero` (`s = 0`): standard zigzag `[0, n, 1, n - 1, ...]`.
2. `alphaPath_4s1` (`n = 4s + 1`): explicit closed form `[s, 3s+2, ..., 1, 4s+1, 0, 2s+1, 2s, 2s+2, ..., s+1, 3s+1]`.
3. `alphaPath_6s1` (`n = 6s + 1`): exact reduction to `(4s - 1, s)`.
4. `alphaPath_step` (`n ≥ 4s + 2`): exact reduction to `(n - 2s - 1, s)`.
5. `alphaPath_rev_even` / `alphaPath_rev_comp_odd` (`2s > n / 2`): exact duality reducing to `n / 2 - s`.
6. `alphaPath_exists`: full theorem for all `n, s` with `s ≤ n / 2` and `¬(4 ∣ n ∧ s = n / 4)`.
-/

namespace GracefulH2AlphaPaths

/-- Constructive specification of an α-labeling of `P_{n+1}` starting at `s ≤ n / 2`. -/
structure AlphaPathList (n s : ℕ) where
  L : List ℕ
  len : L.length = n + 1
  head : L[0]'(by omega) = s
  last : L[n]'(by omega) = if n % 2 = 0 then n / 2 - s else s + n / 2 + 1
  nodup : L.Nodup
  mem_le : ∀ x ∈ L, x ≤ n
  bipartite : ∀ i (hi : i < n + 1),
    if i % 2 = 0 then L[i]'(by omega) ≤ n / 2 else n / 2 < L[i]'(by omega)
  weights_mem : ∀ i (hi : i < n),
    let w := Int.natAbs ((L[i]'(by omega) : ℤ) - (L[i + 1]'(by omega) : ℤ))
    1 ≤ w ∧ w ≤ n
  weights_nodup :
    ((List.range n).map (fun i =>
      Int.natAbs (((L[i]! : ℕ) : ℤ) - ((L[i + 1]! : ℕ) : ℤ)))).Nodup

/-- Helper: edge weight of adjacent entries `a, b`. -/
abbrev ew (a b : ℕ) : ℕ := Int.natAbs ((a : ℤ) - (b : ℤ))

/-- Helper: list of edge weights of `L` at indices `0, ..., n - 1`. -/
def edgeWeights (n : ℕ) (L : List ℕ) : List ℕ :=
  (List.range n).map (fun i => ew L[i]! L[i + 1]!)

lemma getElem!_eq_getElem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L[i]! = L[i] := by
  simp [hi]

lemma ew_comm (a b : ℕ) : ew a b = ew b a := by
  simp only [ew]; omega

/-- Helper: `L.length = n + 1`, `ew` of any `i < n` equals `ew L[i] L[i+1]`. -/
lemma mem_edgeWeights_iff {n : ℕ} {L : List ℕ} (hlen : L.length = n + 1) (w : ℕ) :
    w ∈ edgeWeights n L ↔
      ∃ i, ∃ (hi : i < n), ew (L[i]'(by omega)) (L[i + 1]'(by omega)) = w := by
  simp only [edgeWeights, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega)]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega)]

/-- Helper: the standard alternating prefix `[s, hi, s-1, hi+1, ..., 1, hi+s-1, 0]` of length `2s+1`. -/
def altPrefix (s hi : ℕ) : List ℕ :=
  (List.range s).flatMap (fun k => [s - k, hi + k]) ++ [0]

lemma altPrefix_length (s hi : ℕ) : (altPrefix s hi).length = 2 * s + 1 := by
  simp only [altPrefix, List.length_append, List.length_flatMap, List.length_singleton]
  have hmap : ((List.range s).map (fun k => ([s - k, hi + k] : List ℕ).length)).sum = 2 * s := by
    simp only [List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    omega
  omega

lemma altPrefix_getElem_even (s hi k : ℕ) (hk : k ≤ s) :
    (altPrefix s hi)[2 * k]'(by rw [altPrefix_length]; omega) = s - k := by
  unfold altPrefix
  induction s generalizing hi k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ s ih =>
    have hrange : List.range (s + 1) = 0 :: (List.range s).map Nat.succ := by
      simp [List.range_succ_eq_map]
    cases k with
    | zero =>
      simp [hrange]
    | succ k' =>
      have hk' : k' ≤ s := by omega
      have hflat : (List.range (s + 1)).flatMap (fun j => [s + 1 - j, hi + j]) ++ [0] =
          (s + 1) :: hi :: altPrefix s (hi + 1) := by
        rw [hrange, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.sub_zero, Nat.add_zero, List.cons_append, List.nil_append, altPrefix]
        congr 2
        refine congrArg (· ++ [0]) ?_
        refine List.flatMap_congr fun j _ => ?_
        simp only [Nat.succ_sub_succ]
        rw [show hi + (j + 1) = hi + 1 + j by omega]
      have hsub : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      have h1 : ((s + 1) :: hi :: altPrefix s (hi + 1))[2 * (k' + 1)]'(by rw [List.length_cons, List.length_cons, altPrefix_length]; omega) =
          (altPrefix s (hi + 1))[2 * k']'(by rw [altPrefix_length]; omega) := by
        simp [hsub]
      simp only [hflat, h1]
      exact (ih (hi + 1) k' hk').trans (by omega)

lemma altPrefix_getElem_odd (s hi k : ℕ) (hk : k < s) :
    (altPrefix s hi)[2 * k + 1]'(by rw [altPrefix_length]; omega) = hi + k := by
  unfold altPrefix
  induction s generalizing hi k with
  | zero => omega
  | succ s ih =>
    have hrange : List.range (s + 1) = 0 :: (List.range s).map Nat.succ := by
      simp [List.range_succ_eq_map]
    have hflat : (List.range (s + 1)).flatMap (fun j => [s + 1 - j, hi + j]) ++ [0] =
        (s + 1) :: hi :: altPrefix s (hi + 1) := by
      rw [hrange, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.sub_zero, Nat.add_zero, List.cons_append, List.nil_append, altPrefix]
      congr 2
      refine congrArg (· ++ [0]) ?_
      refine List.flatMap_congr fun j _ => ?_
      simp only [Nat.succ_sub_succ]
      rw [show hi + (j + 1) = hi + 1 + j by omega]
    simp only [hflat]
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < s := by omega
      have hsub : 2 * (k' + 1) + 1 = ((2 * k' + 1) + 1) + 1 := by omega
      have h1 : ((s + 1) :: hi :: altPrefix s (hi + 1))[2 * (k' + 1) + 1]'(by rw [List.length_cons, List.length_cons, altPrefix_length]; omega) =
          (altPrefix s (hi + 1))[2 * k' + 1]'(by rw [altPrefix_length]; omega) := by
        simp [hsub]
      rw [h1]
      exact (ih (hi + 1) k' hk').trans (by omega)

lemma altPrefix_mem_iff (s hi x : ℕ) :
    x ∈ altPrefix s hi ↔ x ≤ s ∨ (hi ≤ x ∧ x < hi + s) := by
  simp only [altPrefix, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨k, hk, rfl | rfl⟩ | rfl) <;> omega
  · rintro (hx | ⟨h1, h2⟩)
    · by_cases h0 : x = 0
      · right; exact h0
      · left; exact ⟨s - x, by omega, Or.inl (by omega)⟩
    · left; exact ⟨x - hi, by omega, Or.inr (by omega)⟩

lemma altPrefix_getElem_eq (s hi t : ℕ) (ht : t < 2 * s + 1) :
    (altPrefix s hi)[t]'(by rw [altPrefix_length]; exact ht) =
      if t % 2 = 0 then s - t / 2 else hi + t / 2 := by
  by_cases he : t % 2 = 0
  · rw [if_pos he]
    have h := altPrefix_getElem_even s hi (t / 2) (by omega)
    have hcongr : (altPrefix s hi)[t]'(by rw [altPrefix_length]; exact ht) =
        (altPrefix s hi)[2 * (t / 2)]'(by rw [altPrefix_length]; omega) := by
      congr 1; omega
    exact hcongr.trans h
  · rw [if_neg he]
    have h := altPrefix_getElem_odd s hi (t / 2) (by omega)
    have hcongr : (altPrefix s hi)[t]'(by rw [altPrefix_length]; exact ht) =
        (altPrefix s hi)[2 * (t / 2) + 1]'(by rw [altPrefix_length]; omega) := by
      congr 1; omega
    exact hcongr.trans h

lemma altPrefix_nodup (s hi : ℕ) (hsep : s < hi) : (altPrefix s hi).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi1⟩ ⟨j, hj1⟩ hij
  have hi1' : i < 2 * s + 1 := by rwa [altPrefix_length] at hi1
  have hj1' : j < 2 * s + 1 := by rwa [altPrefix_length] at hj1
  dsimp only at hij
  have h1 := altPrefix_getElem_eq s hi i hi1'
  have h2 := altPrefix_getElem_eq s hi j hj1'
  rw [h1, h2] at hij
  simp only [Fin.mk.injEq]
  by_cases hei : i % 2 = 0 <;> by_cases hej : j % 2 = 0 <;>
    simp only [hei, hej, ↓reduceIte] at hij <;> omega

lemma altPrefix_edge_weight (s hi i : ℕ) (hsep : s < hi) (hi_lt : i < 2 * s) :
    ew ((altPrefix s hi)[i]'(by rw [altPrefix_length]; omega))
       ((altPrefix s hi)[i + 1]'(by rw [altPrefix_length]; omega)) =
    hi - s + i := by
  rw [altPrefix_getElem_eq s hi i (by omega), altPrefix_getElem_eq s hi (i + 1) (by omega)]
  by_cases he : i % 2 = 0
  · have he1 : ¬ (i + 1) % 2 = 0 := by omega
    simp only [if_pos he, if_neg he1, ew]; omega
  · have he1 : (i + 1) % 2 = 0 := by omega
    simp only [if_neg he, if_pos he1, ew]; omega

lemma altPrefix_edgeWeights_eq (s hi : ℕ) (hsep : s < hi) :
    edgeWeights (2 * s) (altPrefix s hi) = (List.range (2 * s)).map (fun i => hi - s + i) := by
  unfold edgeWeights
  refine List.map_congr_left fun i hi_mem => ?_
  have hi_lt : i < 2 * s := List.mem_range.mp hi_mem
  rw [getElem!_eq_getElem_of_lt (by rw [altPrefix_length]; omega),
      getElem!_eq_getElem_of_lt (by rw [altPrefix_length]; omega)]
  exact altPrefix_edge_weight s hi i hsep hi_lt

/- ### Helper: Concatenating two `edgeWeights` lists across a seam -/

lemma edgeWeights_append_eq {A B : List ℕ} {a b : ℕ}
    (ha : A.length = a + 1) (hb : B.length = b + 1) :
    edgeWeights (a + b + 1) (A ++ B) =
      edgeWeights a A ++
      [ew (A[a]'(by omega)) (B[0]'(by omega))] ++
      edgeWeights b B := by
  unfold edgeWeights
  have hAB : (A ++ B).length = a + b + 2 := by rw [List.length_append, ha, hb]; omega
  have hsplit : List.range (a + b + 1) =
      List.range a ++ [a] ++ (List.range b).map (fun j => a + 1 + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases h1 : i < a
      · simp [h1]
      · by_cases h2 : i = a
        · subst h2; simp
        · have h3 : i - a - 1 < b := by simp at hi1; omega
          have hsub : i - (a + 1) = i - a - 1 := by omega
          have hlt1 : (List.range a ++ [a]).length ≤ i := by simp; omega
          simp only [List.getElem_range, List.getElem_append_right hlt1,
            List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, hsub]
          omega
  rw [hsplit, List.map_append, List.map_append, List.map_singleton, List.map_map]
  congr 1
  · congr 1
    · refine List.map_congr_left fun i hi => ?_
      have hi_lt : i < a := List.mem_range.mp hi
      rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega),
          getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega)]
      simp [List.getElem_append_left (by omega : i < A.length),
            List.getElem_append_left (by omega : i + 1 < A.length)]
    · simp only [List.singleton_inj]
      rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega)]
      have h1 : (A ++ B)[a]'(by omega) = A[a]'(by omega) :=
        List.getElem_append_left (by omega : a < A.length)
      have h2 : (A ++ B)[a + 1]'(by omega) = B[0]'(by omega) := by
        rw [List.getElem_append_right (by omega : A.length ≤ a + 1)]
        congr 1; omega
      rw [h1, h2]
  · refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < b := List.mem_range.mp hj
    simp only [Function.comp_apply]
    rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega),
        getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega)]
    have h1 : (A ++ B)[a + 1 + j]'(by omega) = B[j]'(by omega) := by
      rw [List.getElem_append_right (by omega : A.length ≤ a + 1 + j)]; congr 1; omega
    have h2 : (A ++ B)[a + 1 + j + 1]'(by omega) = B[j + 1]'(by omega) := by
      rw [List.getElem_append_right (by omega : A.length ≤ a + 1 + j + 1)]; congr 1; omega
    rw [h1, h2]

/- ### 1. Base case `s = 0`: standard zigzag `[0, n, 1, n - 1, ...]` -/

def zigzag (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map (fun i => if i % 2 = 0 then i / 2 else n - i / 2)

def alphaPath_zero (n : ℕ) : AlphaPathList n 0 where
  L := zigzag n
  len := by simp [zigzag]
  head := by simp [zigzag]
  last := by
    simp only [zigzag, List.getElem_map, List.getElem_range]
    by_cases h : n % 2 = 0
    · simp [h]
    · simp [h]; omega
  nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi' : i < n + 1 := by simpa [zigzag] using hi
    have hj' : j < n + 1 := by simpa [zigzag] using hj
    dsimp only at hij
    simp only [zigzag, List.getElem_map, List.getElem_range] at hij
    simp only [Fin.mk.injEq]
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0 <;>
      simp only [h1, h2, ↓reduceIte] at hij <;> omega
  mem_le := by
    intro x hx
    simp only [zigzag, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    by_cases h : i % 2 = 0
    · simp [h]; omega
    · simp [h]
  bipartite := by
    intro i hi
    simp only [zigzag, List.getElem_map, List.getElem_range]
    by_cases h : i % 2 = 0 <;> simp [h] <;> omega
  weights_mem := by
    intro i hi
    simp only [zigzag, List.getElem_map, List.getElem_range]
    by_cases h : i % 2 = 0 <;> simp [h, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega] <;> omega
  weights_nodup := by
    have hmap : ((List.range n).map (fun i => ew (zigzag n)[i]! (zigzag n)[i + 1]!)) =
        (List.range n).map (fun i => n - i) := by
      refine List.map_congr_left fun i hi => ?_
      have hi_lt : i < n := List.mem_range.mp hi
      rw [getElem!_eq_getElem_of_lt (by simp [zigzag]; omega),
          getElem!_eq_getElem_of_lt (by simp [zigzag]; omega)]
      simp only [zigzag, List.getElem_map, List.getElem_range, ew]
      by_cases h : i % 2 = 0 <;> simp [h, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega] <;> omega
    rw [hmap]
    refine List.nodup_range.map_on fun a ha b hb hab => ?_
    have := List.mem_range.mp ha; have := List.mem_range.mp hb; omega

/- ### 2. Duality for `2s > n / 2` -/

def alphaPath_rev_even (m s : ℕ) (hs : s ≤ m) (h : AlphaPathList (2 * m) (m - s)) :
    AlphaPathList (2 * m) s where
  L := h.L.reverse
  len := by rw [List.length_reverse, h.len]
  head := by
    rw [List.getElem_reverse]
    have hlast := h.last
    have hm : 2 * m % 2 = 0 := by omega
    have hdiv : 2 * m / 2 = m := by omega
    rw [if_pos hm, hdiv] at hlast
    have hidx : h.L.length - 1 - 0 = 2 * m := by rw [h.len]; omega
    simpa [hidx] using (show h.L[2 * m]'(by rw [h.len]; omega) = s by omega)
  last := by
    rw [List.getElem_reverse]
    have hidx : h.L.length - 1 - 2 * m = 0 := by rw [h.len]; omega
    have hm : 2 * m % 2 = 0 := by omega
    have hdiv : 2 * m / 2 = m := by omega
    rw [if_pos hm, hdiv]
    simpa [hidx] using h.head
  nodup := List.nodup_reverse.mpr h.nodup
  mem_le := fun x hx => h.mem_le x (List.mem_reverse.mp hx)
  bipartite := by
    intro i hi
    rw [List.getElem_reverse]
    have hidx : h.L.length - 1 - i = 2 * m - i := by rw [h.len]; omega
    have hb := h.bipartite (2 * m - i) (by omega)
    have hpar : (2 * m - i) % 2 = i % 2 := by omega
    rw [hpar] at hb
    simpa [hidx] using hb
  weights_mem := by
    intro i hi
    simp only [List.getElem_reverse]
    have hw := h.weights_mem (2 * m - 1 - i) (by omega)
    have ha : h.L[h.L.length - 1 - i]'(by rw [h.len]; omega) =
        h.L[2 * m - 1 - i + 1]'(by rw [h.len]; omega) := by congr 1; rw [h.len]; omega
    have hb : h.L[h.L.length - 1 - (i + 1)]'(by rw [h.len]; omega) =
        h.L[2 * m - 1 - i]'(by rw [h.len]; omega) := by congr 1; rw [h.len]; omega
    have heq : Int.natAbs ((h.L[h.L.length - 1 - i]'(by rw [h.len]; omega) : ℤ) -
        (h.L[h.L.length - 1 - (i + 1)]'(by rw [h.len]; omega) : ℤ)) =
        Int.natAbs ((h.L[2 * m - 1 - i]'(by rw [h.len]; omega) : ℤ) -
        (h.L[2 * m - 1 - i + 1]'(by rw [h.len]; omega) : ℤ)) := by
      rw [ha, hb]; omega
    simpa [heq] using hw
  weights_nodup := by
    have hlen : h.L.length = 2 * m + 1 := h.len
    have hmap : ((List.range (2 * m)).map (fun i => ew h.L.reverse[i]! h.L.reverse[i + 1]!)) =
        ((List.range (2 * m)).map (fun j => ew h.L[j]! h.L[j + 1]!)).reverse := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi_lt : i < 2 * m := by simp at hi1; exact hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
          List.length_map, List.length_range]
        rw [getElem!_eq_getElem_of_lt (by rw [List.length_reverse, hlen]; omega),
            getElem!_eq_getElem_of_lt (by rw [List.length_reverse, hlen]; omega),
            getElem!_eq_getElem_of_lt (by rw [hlen]; omega),
            getElem!_eq_getElem_of_lt (by rw [hlen]; omega)]
        rw [List.getElem_reverse, List.getElem_reverse]
        have h1 : h.L.length - 1 - i = 2 * m - 1 - i + 1 := by omega
        have h2 : h.L.length - 1 - (i + 1) = 2 * m - 1 - i := by omega
        simp only [ew, h1, h2]; omega
    rw [hmap, List.nodup_reverse]
    exact h.weights_nodup

def alphaPath_rev_comp_odd (m s : ℕ) (hs : s ≤ m) (h : AlphaPathList (2 * m + 1) (m - s)) :
    AlphaPathList (2 * m + 1) s where
  L := h.L.reverse.map (fun x => 2 * m + 1 - x)
  len := by rw [List.length_map, List.length_reverse, h.len]
  head := by
    simp only [List.getElem_map, List.getElem_reverse]
    have hlast := h.last
    have hm : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [hm, (by decide : ¬ (1 = 0)), ↓reduceIte, hdiv] at hlast
    have hidx : h.L.length - 1 - 0 = 2 * m + 1 := by rw [h.len]; omega
    have heq : h.L[h.L.length - 1 - 0]'(by rw [h.len]; omega) = m - s + m + 1 := by
      simpa [hidx] using hlast
    rw [heq]; omega
  last := by
    simp only [List.getElem_map, List.getElem_reverse]
    have hm : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [hm, (by decide : ¬ (1 = 0)), ↓reduceIte, hdiv]
    have hidx : h.L.length - 1 - (2 * m + 1) = 0 := by rw [h.len]; omega
    have heq : h.L[h.L.length - 1 - (2 * m + 1)]'(by rw [h.len]; omega) = m - s := by
      simpa [hidx] using h.head
    rw [heq]; omega
  nodup := by
    refine (List.nodup_reverse.mpr h.nodup).map_on fun a ha b hb hab => ?_
    have := h.mem_le a (List.mem_reverse.mp ha)
    have := h.mem_le b (List.mem_reverse.mp hb)
    omega
  mem_le := by
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩; omega
  bipartite := by
    intro i hi
    simp only [List.getElem_map, List.getElem_reverse]
    have hidx : h.L.length - 1 - i = 2 * m + 1 - i := by rw [h.len]; omega
    have hb := h.bipartite (2 * m + 1 - i) (by omega)
    have hle := h.mem_le _ (List.getElem_mem (by rw [h.len]; omega))
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv] at hb ⊢
    by_cases he : i % 2 = 0
    · have hpar : ¬ (2 * m + 1 - i) % 2 = 0 := by omega
      rw [if_neg hpar] at hb
      rw [if_pos he]
      have : h.L[h.L.length - 1 - i]'(by rw [h.len]; omega) =
          h.L[2 * m + 1 - i]'(by rw [h.len]; omega) := by congr 1
      omega
    · have hpar : (2 * m + 1 - i) % 2 = 0 := by omega
      rw [if_pos hpar] at hb
      rw [if_neg he]
      have : h.L[h.L.length - 1 - i]'(by rw [h.len]; omega) =
          h.L[2 * m + 1 - i]'(by rw [h.len]; omega) := by congr 1
      omega
  weights_mem := by
    intro i hi
    simp only [List.getElem_map, List.getElem_reverse]
    have hlen : h.L.length = 2 * m + 2 := h.len
    have hw := h.weights_mem (2 * m - i) (by omega)
    have ha : h.L[h.L.length - 1 - i]'(by omega) = h.L[2 * m - i + 1]'(by omega) := by congr 1; omega
    have hb : h.L[h.L.length - 1 - (i + 1)]'(by omega) = h.L[2 * m - i]'(by omega) := by congr 1; omega
    have hle1 := h.mem_le _ (List.getElem_mem (show 2 * m - i + 1 < h.L.length by omega))
    have hle2 := h.mem_le _ (List.getElem_mem (show 2 * m - i < h.L.length by omega))
    have heq : Int.natAbs (((2 * m + 1 - h.L[h.L.length - 1 - i]'(by omega) : ℕ) : ℤ) -
        ((2 * m + 1 - h.L[h.L.length - 1 - (i + 1)]'(by omega) : ℕ) : ℤ)) =
        Int.natAbs ((h.L[2 * m - i]'(by omega) : ℤ) - (h.L[2 * m - i + 1]'(by omega) : ℤ)) := by
      rw [ha, hb]; omega
    simpa [heq] using hw
  weights_nodup := by
    have hlen : h.L.length = 2 * m + 2 := h.len
    let L' := h.L.reverse.map (fun x => 2 * m + 1 - x)
    have hL'_len : L'.length = 2 * m + 2 := by simp [L', hlen]
    have hmap : ((List.range (2 * m + 1)).map (fun i => ew L'[i]! L'[i + 1]!)) =
        ((List.range (2 * m + 1)).map (fun j => ew h.L[j]! h.L[j + 1]!)).reverse := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi_lt : i < 2 * m + 1 := by simp at hi1; omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
          List.length_map, List.length_range]
        rw [getElem!_eq_getElem_of_lt (by rw [hL'_len]; omega),
            getElem!_eq_getElem_of_lt (by rw [hL'_len]; omega),
            getElem!_eq_getElem_of_lt (by rw [hlen]; omega),
            getElem!_eq_getElem_of_lt (by rw [hlen]; omega)]
        simp only [L', List.getElem_map, List.getElem_reverse, ew]
        have ha : h.L[h.L.length - 1 - i]'(by omega) = h.L[2 * m - i + 1]'(by omega) := by congr 1; omega
        have hb : h.L[h.L.length - 1 - (i + 1)]'(by omega) = h.L[2 * m - i]'(by omega) := by congr 1; omega
        have hc : h.L[2 * m + 1 - 1 - i]'(by omega) = h.L[2 * m - i]'(by omega) := by congr 1
        have hd : h.L[2 * m + 1 - 1 - i + 1]'(by omega) = h.L[2 * m - i + 1]'(by omega) := by congr 1
        have hle1 := h.mem_le _ (List.getElem_mem (show 2 * m - i + 1 < h.L.length by omega))
        have hle2 := h.mem_le _ (List.getElem_mem (show 2 * m - i < h.L.length by omega))
        rw [ha, hb, hc, hd]; omega
    change ((List.range (2 * m + 1)).map (fun i => ew L'[i]! L'[i + 1]!)).Nodup
    rw [hmap, List.nodup_reverse]
    exact h.weights_nodup

/- ### 3. Base case `n = 4s + 1` (explicit 1-line closed form!) -/

def balTail4s1 (s : ℕ) : List ℕ :=
  (2 * s + 1) :: (List.range s).flatMap (fun j => [2 * s - j, 2 * s + 2 + j])

lemma balTail4s1_length (s : ℕ) : (balTail4s1 s).length = 2 * s + 1 := by
  unfold balTail4s1
  rw [List.length_cons, List.length_flatMap]
  have : (fun j => ([2 * s - j, 2 * s + 2 + j] : List ℕ).length) = (fun _ => 2) := by
    funext j; rfl
  rw [this, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; omega

lemma balTail4s1_getElem (s i : ℕ) (hi : i < 2 * s + 1) :
    (balTail4s1 s)[i]'(by rw [balTail4s1_length]; exact hi) =
      if i % 2 = 0 then 2 * s + 1 + i / 2 else 2 * s - i / 2 := by
  have hflat_eq : ∀ (r c d : ℕ),
      ((List.range r).flatMap (fun j => [c - j, d + j])).length = 2 * r := by
    intro r c d
    rw [List.length_flatMap]
    have : (fun j => ([c - j, d + j] : List ℕ).length) = (fun _ => 2) := by
      funext j; rfl
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; omega
  have hflat_get : ∀ (r c d t : ℕ) (ht : t < 2 * r),
      ((List.range r).flatMap (fun j => [c - j, d + j]))[t]'(by rw [hflat_eq]; exact ht) =
        if t % 2 = 0 then c - t / 2 else d + t / 2 := by
    intro r c d
    induction r generalizing c d with
    | zero => intro t ht; omega
    | succ r ih =>
      intro t ht
      have hrange : List.range (r + 1) = 0 :: (List.range r).map Nat.succ := by
        simp [List.range_succ_eq_map]
      have hrew : (List.range (r + 1)).flatMap (fun j => [c - j, d + j]) =
          c :: d :: (List.range r).flatMap (fun j => [(c - 1) - j, (d + 1) + j]) := by
        rw [hrange, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.sub_zero, Nat.add_zero, List.cons_append, List.nil_append]
        congr 2
        refine List.flatMap_congr fun j _ => ?_
        rw [show c - (j + 1) = c - 1 - j by omega, show d + (j + 1) = d + 1 + j by omega]
      simp only [hrew]
      cases t with
      | zero => simp
      | succ t1 =>
        cases t1 with
        | zero => simp
        | succ t2 =>
          have h := ih (c - 1) (d + 1) t2 (by omega)
          have hpar : (t2 + 1 + 1) % 2 = t2 % 2 := by omega
          have hdiv : (t2 + 1 + 1) / 2 = t2 / 2 + 1 := by omega
          simp only [List.getElem_cons_succ, h, hpar, hdiv]
          by_cases he : t2 % 2 = 0 <;> simp [he] <;> omega
  cases i with
  | zero => simp [balTail4s1]
  | succ t =>
    simp only [balTail4s1, List.getElem_cons_succ]
    have h := hflat_get s (2 * s) (2 * s + 2) t (by omega)
    rw [h]
    by_cases ht : t % 2 = 0
    · have hp : ¬ (t + 1) % 2 = 0 := by omega
      simp [ht, hp]; omega
    · have hp : (t + 1) % 2 = 0 := by omega
      simp [ht, hp]; omega

lemma balTail4s1_mem_iff (s x : ℕ) :
    x ∈ balTail4s1 s ↔ s + 1 ≤ x ∧ x ≤ 3 * s + 1 := by
  simp only [balTail4s1, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | ⟨j, hj, rfl | rfl⟩) <;> omega
  · rintro ⟨h1, h2⟩
    by_cases hmid : x = 2 * s + 1
    · left; exact hmid
    · right
      by_cases hlo : x ≤ 2 * s
      · exact ⟨2 * s - x, by omega, Or.inl (by omega)⟩
      · exact ⟨x - (2 * s + 2), by omega, Or.inr (by omega)⟩

lemma balTail4s1_nodup (s : ℕ) : (balTail4s1 s).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < 2 * s + 1 := by rwa [balTail4s1_length] at hi
  have hj' : j < 2 * s + 1 := by rwa [balTail4s1_length] at hj
  dsimp only at hij
  have h1 := balTail4s1_getElem s i hi'
  have h2 := balTail4s1_getElem s j hj'
  rw [h1, h2] at hij
  simp only [Fin.mk.injEq]
  by_cases hei : i % 2 = 0 <;> by_cases hej : j % 2 = 0 <;>
    simp only [hei, hej, ↓reduceIte] at hij <;> omega

lemma balTail4s1_edgeWeights_eq (s : ℕ) :
    edgeWeights (2 * s) (balTail4s1 s) = (List.range (2 * s)).map (fun i => i + 1) := by
  unfold edgeWeights
  refine List.map_congr_left fun i hi => ?_
  have hi_lt : i < 2 * s := List.mem_range.mp hi
  rw [getElem!_eq_getElem_of_lt (by rw [balTail4s1_length]; omega),
      getElem!_eq_getElem_of_lt (by rw [balTail4s1_length]; omega),
      balTail4s1_getElem s i (by omega),
      balTail4s1_getElem s (i + 1) (by omega)]
  by_cases he : i % 2 = 0
  · simp [he, show ¬ (i + 1) % 2 = 0 by omega, ew]; omega
  · simp [he, show (i + 1) % 2 = 0 by omega, ew]; omega

def alphaPath_4s1 (s : ℕ) (hs : 1 ≤ s) : AlphaPathList (4 * s + 1) s :=
  let P := altPrefix s (3 * s + 2)
  let Q := balTail4s1 s
  have hPlen : P.length = 2 * s + 1 := altPrefix_length s (3 * s + 2)
  have hQlen : Q.length = 2 * s + 1 := balTail4s1_length s
  { L := P ++ Q
    len := by rw [List.length_append, hPlen, hQlen]; omega
    head := by
      rw [List.getElem_append_left (by omega : 0 < P.length)]
      simpa using altPrefix_getElem_even s (3 * s + 2) 0 (by omega)
    last := by
      rw [List.getElem_append_right (by omega : P.length ≤ 4 * s + 1)]
      have hidx : 4 * s + 1 - P.length = 2 * s := by omega
      have hpar : (4 * s + 1) % 2 = 1 := by omega
      have hdiv : (4 * s + 1) / 2 = 2 * s := by omega
      simp only [hpar, (by decide : ¬ (1 = 0)), ↓reduceIte, hdiv]
      have := balTail4s1_getElem s (2 * s) (by omega)
      have h2s : (2 * s) % 2 = 0 := by omega
      simp only [h2s, ↓reduceIte] at this
      simpa [hidx] using this.trans (by omega)
    nodup := by
      rw [List.nodup_append]
      refine ⟨altPrefix_nodup s (3 * s + 2) (by omega), balTail4s1_nodup s, ?_⟩
      intro x hx1 y hy2 heq
      subst heq
      rw [altPrefix_mem_iff] at hx1
      rw [balTail4s1_mem_iff] at hy2
      omega
    mem_le := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rw [altPrefix_mem_iff] at hx1; omega
      · rw [balTail4s1_mem_iff] at hx2; omega
    bipartite := by
      intro i hi
      have hdiv : (4 * s + 1) / 2 = 2 * s := by omega
      rw [hdiv]
      by_cases hlt : i < 2 * s + 1
      · rw [List.getElem_append_left (by omega : i < P.length)]
        have hp := altPrefix_getElem_eq s (3 * s + 2) i hlt
        by_cases he : i % 2 = 0
        · rw [if_pos he]; rw [if_pos he] at hp
          change P[i]'(by omega) ≤ 2 * s
          rw [show P[i]'(by omega) = (altPrefix s (3 * s + 2))[i]'(by rw [altPrefix_length]; omega) from rfl, hp]; omega
        · rw [if_neg he]; rw [if_neg he] at hp
          change 2 * s < P[i]'(by omega)
          rw [show P[i]'(by omega) = (altPrefix s (3 * s + 2))[i]'(by rw [altPrefix_length]; omega) from rfl, hp]; omega
      · rw [List.getElem_append_right (by omega : P.length ≤ i)]
        have hq := balTail4s1_getElem s (i - P.length) (by omega)
        have hpar : (i - P.length) % 2 = (i + 1) % 2 := by omega
        by_cases he : i % 2 = 0
        · have hp : ¬ (i - P.length) % 2 = 0 := by omega
          rw [if_pos he]; rw [if_neg hp] at hq
          have : Q[i - P.length]'(by omega) = 2 * s - (i - P.length) / 2 := hq
          omega
        · have hp : (i - P.length) % 2 = 0 := by omega
          rw [if_neg he]; rw [if_pos hp] at hq
          have : Q[i - P.length]'(by omega) = 2 * s + 1 + (i - P.length) / 2 := hq
          omega
    weights_mem := by
      have hW : edgeWeights (4 * s + 1) (P ++ Q) =
          (List.range (2 * s)).map (fun i => 2 * s + 2 + i) ++
          [2 * s + 1] ++
          (List.range (2 * s)).map (fun i => i + 1) := by
        have h := edgeWeights_append_eq hPlen hQlen
        have h1 := altPrefix_edgeWeights_eq s (3 * s + 2) (by omega)
        have h2 := balTail4s1_edgeWeights_eq s
        have hseam : ew (P[2 * s]'(by omega)) (Q[0]'(by omega)) = 2 * s + 1 := by
          have hp := altPrefix_getElem_even s (3 * s + 2) s (by omega)
          have hq := balTail4s1_getElem s 0 (by omega)
          simp only [Nat.sub_self, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.add_zero] at hp hq
          rw [hp, hq]; simp [ew]; omega
        rw [show 2 * s + 2 * s + 1 = 4 * s + 1 by omega] at h
        rw [h, h1, h2, hseam]
        congr 2; refine List.map_congr_left fun i _ => by omega
      intro i hi
      have hmem : ew ((P ++ Q)[i]'(by rw [List.length_append, hPlen, hQlen]; omega))
                     ((P ++ Q)[i + 1]'(by rw [List.length_append, hPlen, hQlen]; omega)) ∈
          edgeWeights (4 * s + 1) (P ++ Q) :=
        (mem_edgeWeights_iff (by rw [List.length_append, hPlen, hQlen]; omega) _).mpr ⟨i, hi, rfl⟩
      rw [hW] at hmem
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
      rcases hmem with (⟨k, hk, heq⟩ | heq) | ⟨k, hk, heq⟩ <;> (simp only [ew] at heq ⊢; omega)
    weights_nodup := by
      have hW : edgeWeights (4 * s + 1) (P ++ Q) =
          (List.range (2 * s)).map (fun i => 2 * s + 2 + i) ++
          [2 * s + 1] ++
          (List.range (2 * s)).map (fun i => i + 1) := by
        have h := edgeWeights_append_eq hPlen hQlen
        have h1 := altPrefix_edgeWeights_eq s (3 * s + 2) (by omega)
        have h2 := balTail4s1_edgeWeights_eq s
        have hseam : ew (P[2 * s]'(by omega)) (Q[0]'(by omega)) = 2 * s + 1 := by
          have hp := altPrefix_getElem_even s (3 * s + 2) s (by omega)
          have hq := balTail4s1_getElem s 0 (by omega)
          simp only [Nat.sub_self, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.add_zero] at hp hq
          rw [hp, hq]; simp [ew]; omega
        rw [show 2 * s + 2 * s + 1 = 4 * s + 1 by omega] at h
        rw [h, h1, h2, hseam]
        congr 2; refine List.map_congr_left fun i _ => by omega
      change (edgeWeights (4 * s + 1) (P ++ Q)).Nodup
      rw [hW, List.nodup_append, List.nodup_append]
      refine ⟨⟨?_, List.nodup_singleton _, ?_⟩, ?_, ?_⟩
      · exact List.nodup_range.map_on fun a _ b _ hab => by omega
      · intro x hx1 y hy2 heq
        subst heq
        simp only [List.mem_map, List.mem_range, List.mem_singleton] at hx1 hy2
        rcases hx1 with ⟨k, hk, rfl⟩; omega
      · exact List.nodup_range.map_on fun a _ b _ hab => by omega
      · intro x hx1 y hy2 heq
        subst heq
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx1 hy2
        rcases hy2 with ⟨j, hj, rfl⟩
        rcases hx1 with ⟨k, hk, hk_eq⟩ | heq <;> omega }

/- ### 4. Reduction `alphaPath_step`: `n ≥ 4s + 2` reduces to `(n - 2s - 1, s)` -/

lemma alphaPath_weights_mem_iff {n s : ℕ} (h : AlphaPathList n s) (w : ℕ) :
    w ∈ edgeWeights n h.L ↔ 1 ≤ w ∧ w ≤ n := by
  constructor
  · intro hw
    rcases (mem_edgeWeights_iff h.len w).mp hw with ⟨i, hi, rfl⟩
    exact h.weights_mem i hi
  · intro ⟨hw1, hw2⟩
    let W := (edgeWeights n h.L).toFinset
    have hsub : W ⊆ Finset.Icc 1 n := by
      intro x hx
      rcases (mem_edgeWeights_iff h.len x).mp (List.mem_toFinset.mp hx) with ⟨i, hi, rfl⟩
      exact Finset.mem_Icc.mpr (h.weights_mem i hi)
    have hcard : W.card = (Finset.Icc 1 n).card := by
      have hnd : (edgeWeights n h.L).Nodup := h.weights_nodup
      dsimp only [W]
      rw [List.toFinset_card_of_nodup hnd, Nat.card_Icc]
      simp [edgeWeights]
    have heq : W = Finset.Icc 1 n := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : w ∈ W := heq.symm ▸ Finset.mem_Icc.mpr ⟨hw1, hw2⟩
    exact List.mem_toFinset.mp hmem

def alphaPath_step (n s : ℕ) (hs : 1 ≤ s) (hgt : 4 * s + 2 ≤ n)
    (h : AlphaPathList (n - 2 * s - 1) s) : AlphaPathList n s :=
  let m' := n - 2 * s - 1
  let P := altPrefix s (n - s + 1)
  let Q := h.L.map (fun x => s + 1 + (m' - x))
  have hPlen : P.length = 2 * s + 1 := altPrefix_length s (n - s + 1)
  have hQlen : Q.length = m' + 1 := by simp only [Q, List.length_map, h.len]; rfl
  have hPQlen : (P ++ Q).length = n + 1 := by rw [List.length_append, hPlen, hQlen]; omega
  have hW_eq : edgeWeights n (P ++ Q) =
      (List.range (2 * s)).map (fun i => n - 2 * s + 1 + i) ++
      [n - 2 * s] ++
      edgeWeights m' h.L := by
    have ha := edgeWeights_append_eq (a := 2 * s) (b := m') hPlen hQlen
    rw [show 2 * s + m' + 1 = n by omega] at ha
    rw [ha, altPrefix_edgeWeights_eq s (n - s + 1) (by omega)]
    have hseam : ew (P[2 * s]'(by omega)) (Q[0]'(by omega)) = n - 2 * s := by
      have hp := altPrefix_getElem_even s (n - s + 1) s (by omega)
      simp only [Nat.sub_self] at hp
      have hq : Q[0]'(by omega) = s + 1 + (m' - s) := by
        simp [Q, h.head]
      rw [hp, hq]; simp [ew]; omega
    have hq_w : edgeWeights m' Q = edgeWeights m' h.L := by
      unfold edgeWeights
      refine List.map_congr_left fun j hj => ?_
      have hj_lt : j < m' := List.mem_range.mp hj
      rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega),
          getElem!_eq_getElem_of_lt (by rw [h.len]; omega),
          getElem!_eq_getElem_of_lt (by rw [h.len]; omega)]
      simp only [Q, List.getElem_map, ew]
      have h1 := h.mem_le _ (List.getElem_mem (show j < h.L.length by rw [h.len]; omega))
      have h2 := h.mem_le _ (List.getElem_mem (show j + 1 < h.L.length by rw [h.len]; omega))
      omega
    rw [hseam, hq_w]
    congr 2; refine List.map_congr_left fun i _ => by omega
  { L := P ++ Q
    len := hPQlen
    head := by
      rw [List.getElem_append_left (by omega : 0 < P.length)]
      simpa using altPrefix_getElem_even s (n - s + 1) 0 (by omega)
    last := by
      have hlast : (P ++ Q)[n]'(by omega) = s + 1 + (m' - h.L[m']'(by rw [h.len]; omega)) := by
        rw [List.getElem_append_right (by omega : P.length ≤ n)]
        simp only [Q, List.getElem_map]
        congr 3; omega
      rw [hlast]
      have hl := h.last
      by_cases hpar : n % 2 = 0
      · have hp' : ¬ m' % 2 = 0 := by omega
        rw [if_pos hpar]
        rw [if_neg hp'] at hl
        rw [hl]; omega
      · have hp' : m' % 2 = 0 := by omega
        rw [if_neg hpar]
        rw [if_pos hp'] at hl
        rw [hl]; omega
    nodup := by
      rw [List.nodup_append]
      refine ⟨altPrefix_nodup s (n - s + 1) (by omega), ?_, ?_⟩
      · refine h.nodup.map_on fun a ha b hb hab => ?_
        have := h.mem_le a ha; have := h.mem_le b hb; omega
      · intro x hx1 y hy2 heq
        subst heq
        rw [altPrefix_mem_iff] at hx1
        simp only [Q, List.mem_map] at hy2
        rcases hy2 with ⟨z, hz, rfl⟩
        have := h.mem_le z hz
        omega
    mem_le := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rw [altPrefix_mem_iff] at hx1; omega
      · simp only [Q, List.mem_map] at hx2
        rcases hx2 with ⟨y, hy, rfl⟩
        have := h.mem_le y hy; omega
    bipartite := by
      intro i hi
      by_cases hlt : i < 2 * s + 1
      · rw [List.getElem_append_left (by omega : i < P.length)]
        have hp := altPrefix_getElem_eq s (n - s + 1) i hlt
        by_cases he : i % 2 = 0
        · rw [if_pos he]; rw [if_pos he] at hp
          change P[i]'(by omega) ≤ n / 2
          rw [show P[i]'(by omega) = (altPrefix s (n - s + 1))[i]'(by rw [altPrefix_length]; omega) from rfl, hp]; omega
        · rw [if_neg he]; rw [if_neg he] at hp
          change n / 2 < P[i]'(by omega)
          rw [show P[i]'(by omega) = (altPrefix s (n - s + 1))[i]'(by rw [altPrefix_length]; omega) from rfl, hp]; omega
      · rw [List.getElem_append_right (by omega : P.length ≤ i)]
        simp only [Q, List.getElem_map]
        have hb := h.bipartite (i - P.length) (by omega)
        have hle := h.mem_le _ (List.getElem_mem (show i - P.length < h.L.length by rw [h.len]; omega))
        by_cases he : i % 2 = 0
        · have hp : ¬ (i - P.length) % 2 = 0 := by omega
          rw [if_pos he]; rw [if_neg hp] at hb; omega
        · have hp : (i - P.length) % 2 = 0 := by omega
          rw [if_neg he]; rw [if_pos hp] at hb; omega
    weights_mem := by
      intro i hi
      have hmem : ew ((P ++ Q)[i]'(by omega)) ((P ++ Q)[i + 1]'(by omega)) ∈
          edgeWeights n (P ++ Q) :=
        (mem_edgeWeights_iff hPQlen _).mpr ⟨i, hi, rfl⟩
      rw [hW_eq] at hmem
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
      rcases hmem with (⟨k, hk, heq⟩ | heq) | hsub
      · simp only [ew] at heq ⊢; omega
      · simp only [ew] at heq ⊢; omega
      · have := (alphaPath_weights_mem_iff h _).mp hsub; simp only [ew] at this ⊢; omega
    weights_nodup := by
      change (edgeWeights n (P ++ Q)).Nodup
      rw [hW_eq, List.nodup_append, List.nodup_append]
      refine ⟨⟨?_, List.nodup_singleton _, ?_⟩, h.weights_nodup, ?_⟩
      · exact List.nodup_range.map_on fun a _ b _ hab => by omega
      · intro x hx1 y hy2 heq
        subst heq
        simp only [List.mem_map, List.mem_range, List.mem_singleton] at hx1 hy2
        rcases hx1 with ⟨k, hk, rfl⟩; omega
      · intro x hx1 y hy2 heq
        subst heq
        have ⟨h1, h2⟩ := (alphaPath_weights_mem_iff h x).mp hy2
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx1
        rcases hx1 with ⟨k, hk, rfl⟩ | rfl <;> omega }

/- ### 5. Reduction `alphaPath_6s1`: `n = 6s + 1` reduces to `(4s - 1, s)` -/

def alphaPath_6s1 (s : ℕ) (hs : 1 ≤ s) (h : AlphaPathList (4 * s - 1) s) :
    AlphaPathList (6 * s + 1) s :=
  let n := 6 * s + 1
  let m' := 4 * s - 1
  let P := altPrefix s (5 * s + 1) ++ [n]
  let Q := h.L.map (fun x => s + 1 + x)
  have hPlen : P.length = 2 * s + 2 := by
    simp only [P, List.length_append, altPrefix_length, List.length_singleton]
  have hQlen : Q.length = m' + 1 := by simp only [Q, List.length_map, h.len]; rfl
  have hPQlen : (P ++ Q).length = n + 1 := by rw [List.length_append, hPlen, hQlen]; omega
  have hP_weights : edgeWeights (2 * s + 1) P =
      (List.range (2 * s)).map (fun i => 4 * s + 1 + i) ++ [6 * s + 1] := by
    have h0 := edgeWeights_append_eq (A := altPrefix s (5 * s + 1)) (B := [n])
      (a := 2 * s) (b := 0) (altPrefix_length s (5 * s + 1)) rfl
    have h1 := altPrefix_edgeWeights_eq s (5 * s + 1) (by omega)
    have hseam : ew ((altPrefix s (5 * s + 1))[2 * s]'(by rw [altPrefix_length]; omega)) n = 6 * s + 1 := by
      have hp := altPrefix_getElem_even s (5 * s + 1) s (by omega)
      simp only [Nat.sub_self] at hp; rw [hp]; simp only [ew, n]; omega
    rw [show 2 * s + 0 + 1 = 2 * s + 1 by omega] at h0
    have hseam' : ew ((altPrefix s (5 * s + 1))[2 * s]'(by rw [altPrefix_length]; omega)) ([n][0]'(by simp)) = 6 * s + 1 := hseam
    rw [show P = altPrefix s (5 * s + 1) ++ [n] from rfl, h0, h1, hseam']
    simp only [edgeWeights, List.range_zero, List.map_nil, List.append_nil]
    congr 1; refine List.map_congr_left fun i _ => by omega
  have hW_eq : edgeWeights n (P ++ Q) =
      (List.range (2 * s)).map (fun i => 4 * s + 1 + i) ++ [6 * s + 1] ++
      [4 * s] ++
      edgeWeights m' h.L := by
    have ha := edgeWeights_append_eq (A := P) (B := Q) (a := 2 * s + 1) (b := m') hPlen hQlen
    rw [show 2 * s + 1 + m' + 1 = n by omega] at ha
    rw [ha, hP_weights]
    have hseam : ew (P[2 * s + 1]'(by omega)) (Q[0]'(by omega)) = 4 * s := by
      have hp : P[2 * s + 1]'(by omega) = n := by
        simp [P, List.getElem_append_right (by rw [altPrefix_length] : (altPrefix s (5 * s + 1)).length ≤ 2 * s + 1), altPrefix_length]
      have hq : Q[0]'(by omega) = s + 1 + s := by simp [Q, h.head]
      rw [hp, hq]; simp [ew, n]; omega
    have hq_w : edgeWeights m' Q = edgeWeights m' h.L := by
      unfold edgeWeights
      refine List.map_congr_left fun j hj => ?_
      have hj_lt : j < m' := List.mem_range.mp hj
      rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega),
          getElem!_eq_getElem_of_lt (by rw [h.len]; omega),
          getElem!_eq_getElem_of_lt (by rw [h.len]; omega)]
      simp only [Q, List.getElem_map, ew]; omega
    rw [hseam, hq_w]
  { L := P ++ Q
    len := hPQlen
    head := by
      rw [List.getElem_append_left (by omega : 0 < P.length)]
      rw [show P[0]'(by omega) = (altPrefix s (5 * s + 1))[0]'(by rw [altPrefix_length]; omega) from
        List.getElem_append_left (by rw [altPrefix_length]; omega)]
      simpa using altPrefix_getElem_even s (5 * s + 1) 0 (by omega)
    last := by
      have hpar : ¬ n % 2 = 0 := by omega
      have hdiv : n / 2 = 3 * s := by omega
      rw [if_neg hpar, hdiv]
      rw [List.getElem_append_right (by omega : P.length ≤ n)]
      simp only [Q, List.getElem_map]
      have hl := h.last
      have hp' : ¬ m' % 2 = 0 := by omega
      have hd' : m' / 2 = 2 * s - 1 := by omega
      rw [if_neg hp', hd'] at hl
      have hidx : n - P.length = m' := by omega
      have heq : h.L[n - P.length]'(by rw [h.len]; omega) = h.L[m']'(by rw [h.len]; omega) := by congr 1
      rw [heq, hl]; omega
    nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨altPrefix_nodup s (5 * s + 1) (by omega), List.nodup_singleton _, ?_⟩
        intro x hx1 y hy2 heq
        subst heq
        rw [altPrefix_mem_iff] at hx1; simp only [List.mem_singleton] at hy2; omega
      · exact h.nodup.map_on fun a _ b _ hab => by omega
      · intro x hx1 y hy2 heq
        subst heq
        simp only [P, List.mem_append, altPrefix_mem_iff, List.mem_singleton] at hx1
        simp only [Q, List.mem_map] at hy2
        rcases hy2 with ⟨z, hz, rfl⟩
        have := h.mem_le z hz; omega
    mem_le := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · simp only [P, List.mem_append, altPrefix_mem_iff, List.mem_singleton] at hx1; omega
      · simp only [Q, List.mem_map] at hx2
        rcases hx2 with ⟨y, hy, rfl⟩
        have := h.mem_le y hy; omega
    bipartite := by
      intro i hi
      have hdiv : n / 2 = 3 * s := by omega
      rw [hdiv]
      by_cases hlt1 : i < 2 * s + 1
      · rw [List.getElem_append_left (by omega : i < P.length)]
        rw [show P[i]'(by omega) = (altPrefix s (5 * s + 1))[i]'(by rw [altPrefix_length]; omega) from
          List.getElem_append_left (by rw [altPrefix_length]; omega)]
        have hp := altPrefix_getElem_eq s (5 * s + 1) i hlt1
        by_cases he : i % 2 = 0
        · rw [if_pos he]; rw [if_pos he] at hp; rw [hp]; omega
        · rw [if_neg he]; rw [if_neg he] at hp; rw [hp]; omega
      · by_cases hEq : i = 2 * s + 1
        · subst hEq
          have hp : ¬ (2 * s + 1) % 2 = 0 := by omega
          rw [if_neg hp]
          rw [List.getElem_append_left (by omega : 2 * s + 1 < P.length)]
          have : P[2 * s + 1]'(by omega) = n := by
            simp [P, List.getElem_append_right (by rw [altPrefix_length] : (altPrefix s (5 * s + 1)).length ≤ 2 * s + 1), altPrefix_length]
          rw [this]; omega
        · rw [List.getElem_append_right (by omega : P.length ≤ i)]
          simp only [Q, List.getElem_map]
          have hb := h.bipartite (i - P.length) (by omega)
          have hd' : m' / 2 = 2 * s - 1 := by omega
          rw [hd'] at hb
          by_cases he : i % 2 = 0
          · have hp : (i - P.length) % 2 = 0 := by omega
            rw [if_pos he]; rw [if_pos hp] at hb; omega
          · have hp : ¬ (i - P.length) % 2 = 0 := by omega
            rw [if_neg he]; rw [if_neg hp] at hb; omega
    weights_mem := by
      intro i hi
      have hmem : ew ((P ++ Q)[i]'(by omega)) ((P ++ Q)[i + 1]'(by omega)) ∈
          edgeWeights n (P ++ Q) :=
        (mem_edgeWeights_iff hPQlen _).mpr ⟨i, hi, rfl⟩
      rw [hW_eq] at hmem
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
      rcases hmem with ((⟨k, hk, heq⟩ | heq) | heq) | hsub
      · simp only [ew] at heq ⊢; omega
      · simp only [ew] at heq ⊢; omega
      · simp only [ew] at heq ⊢; omega
      · have := (alphaPath_weights_mem_iff h _).mp hsub; simp only [ew] at this ⊢; omega
    weights_nodup := by
      change (edgeWeights n (P ++ Q)).Nodup
      rw [hW_eq, List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨?_, List.nodup_singleton _, ?_⟩, List.nodup_singleton _, ?_⟩, h.weights_nodup, ?_⟩
      · exact List.nodup_range.map_on fun a _ b _ hab => by omega
      · intro x hx1 y hy2 heq
        subst heq
        simp only [List.mem_map, List.mem_range, List.mem_singleton] at hx1 hy2
        rcases hx1 with ⟨k, hk, rfl⟩; omega
      · intro x hx1 y hy2 heq
        subst heq
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx1 hy2
        rcases hx1 with ⟨k, hk, rfl⟩ | rfl <;> omega
      · intro x hx1 y hy2 heq
        subst heq
        have ⟨h1, h2⟩ := (alphaPath_weights_mem_iff h x).mp hy2
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx1
        rcases hx1 with (⟨k, hk, rfl⟩ | rfl) | rfl <;> omega }

/- ### 6. Master Existence Theorem (ALL `n, s` with `s ≤ n / 2` and `(n, s) ≠ (4k, k)`) -/

/-- **Rosa (1977) / Huang–Kotzig–Rosa (1982) Prescribed-Endpoint α-Labeling Theorem:**
For every `n : ℕ` and `s ≤ n / 2` with `¬(4 ∣ n ∧ s = n / 4)`, the path `P_{n+1}` admits
an α-labeling with `f(0) = s` and `f(n) = n / 2 - s` (for `n` even) or `s + n / 2 + 1` (for `n` odd). -/
theorem alphaPath_exists : ∀ (n s : ℕ), s ≤ n / 2 → ¬ (n % 4 = 0 ∧ s = n / 4) →
    Nonempty (AlphaPathList n s) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs hne
    by_cases hs0 : s = 0
    · subst hs0; exact ⟨alphaPath_zero n⟩
    have hs1 : 1 ≤ s := by omega
    by_cases hpar : n % 2 = 0
    · let m := n / 2
      have hn : n = 2 * m := by omega
      have hm_ne : 2 * s ≠ m := by intro heq; exact hne ⟨by omega, by omega⟩
      by_cases hgt : 2 * s > m
      · have hsm : m - s ≤ (2 * m) / 2 := by omega
        -- Use inner induction? Wait: m - s < s, so `4*(m-s) + 2 <= 2*m = n`!
        have hlt_sub : 4 * (m - s) + 2 ≤ n := by omega
        have hrec_n : n - 2 * (m - s) - 1 < n := by omega
        have hne' : ¬ ((n - 2 * (m - s) - 1) % 4 = 0 ∧ (m - s) = (n - 2 * (m - s) - 1) / 4) := by
          omega
        have hsm_le : m - s ≤ (n - 2 * (m - s) - 1) / 2 := by omega
        obtain ⟨hsub⟩ := ih (n - 2 * (m - s) - 1) hrec_n (m - s) hsm_le hne'
        have hbase : AlphaPathList n (m - s) := by
          by_cases hms0 : m - s = 0
          · rw [hms0]; exact alphaPath_zero n
          · exact alphaPath_step n (m - s) (by omega) hlt_sub hsub
        rw [hn] at hbase ⊢
        exact ⟨alphaPath_rev_even m s (by omega) hbase⟩
      · have hlt_sub : 4 * s + 2 ≤ n := by omega
        have hrec_n : n - 2 * s - 1 < n := by omega
        have hne' : ¬ ((n - 2 * s - 1) % 4 = 0 ∧ s = (n - 2 * s - 1) / 4) := by omega
        have hs_le : s ≤ (n - 2 * s - 1) / 2 := by omega
        obtain ⟨hsub⟩ := ih (n - 2 * s - 1) hrec_n s hs_le hne'
        exact ⟨alphaPath_step n s hs1 hlt_sub hsub⟩
    · let m := n / 2
      have hn : n = 2 * m + 1 := by omega
      by_cases hgt : 2 * s > m
      · have hms_le : m - s < m := by omega
        have hlt_ms : 2 * (m - s) < m := by omega
        by_cases hms0 : m - s = 0
        · have hbase : AlphaPathList (2 * m + 1) (m - s) := by rw [hms0]; exact alphaPath_zero _
          rw [hn]; exact ⟨alphaPath_rev_comp_odd m s (by omega) hbase⟩
        · by_cases h6 : m = 3 * (m - s)
          · have hn6 : n = 6 * (m - s) + 1 := by omega
            have hrec : 4 * (m - s) - 1 < n := by omega
            obtain ⟨hsub⟩ := ih (4 * (m - s) - 1) hrec (m - s) (by omega) (by omega)
            have hbase : AlphaPathList n (m - s) := by
              rw [hn6]; exact alphaPath_6s1 (m - s) (by omega) hsub
            rw [hn] at hbase ⊢
            exact ⟨alphaPath_rev_comp_odd m s (by omega) hbase⟩
          · have hlt_sub : 4 * (m - s) + 2 ≤ n := by omega
            have hrec : n - 2 * (m - s) - 1 < n := by omega
            have hne' : ¬ ((n - 2 * (m - s) - 1) % 4 = 0 ∧ (m - s) = (n - 2 * (m - s) - 1) / 4) := by
              omega
            obtain ⟨hsub⟩ := ih (n - 2 * (m - s) - 1) hrec (m - s) (by omega) hne'
            have hbase : AlphaPathList n (m - s) := alphaPath_step n (m - s) (by omega) hlt_sub hsub
            rw [hn] at hbase ⊢
            exact ⟨alphaPath_rev_comp_odd m s (by omega) hbase⟩
      · by_cases h4 : 2 * s = m
        · have hn4 : n = 4 * s + 1 := by omega
          rw [hn4]; exact ⟨alphaPath_4s1 s hs1⟩
        · by_cases h6 : m = 3 * s
          · have hn6 : n = 6 * s + 1 := by omega
            have hrec : 4 * s - 1 < n := by omega
            obtain ⟨hsub⟩ := ih (4 * s - 1) hrec s (by omega) (by omega)
            rw [hn6]; exact ⟨alphaPath_6s1 s hs1 hsub⟩
          · have hlt_sub : 4 * s + 2 ≤ n := by omega
            have hrec : n - 2 * s - 1 < n := by omega
            have hne' : ¬ ((n - 2 * s - 1) % 4 = 0 ∧ s = (n - 2 * s - 1) / 4) := by omega
            obtain ⟨hsub⟩ := ih (n - 2 * s - 1) hrec s (by omega) hne'
            exact ⟨alphaPath_step n s hs1 hlt_sub hsub⟩

end GracefulH2AlphaPaths


/-
# Bridge from `GracefulH2AlphaPaths.alphaPath_exists` to ALL H2 List Theorems

Constructs (zero `sorry`, zero `native_decide`, strictly standard axioms):
1. `GracefulPathList n s` and `gracefulPath_exists` (ALL `0 ≤ s ≤ n`)
2. `PathZeroAtList a b` and `pathZeroAt_exists` (ALL `1 ≤ a, 1 ≤ b`)
3. `PathAlphaZeroAtList a b` and `pathAlphaZeroAt_exists` (ALL `1 ≤ a, 1 ≤ b`, `(a, b) ≠ (2, 2)`)
4. `S22KList k` and `s22k_exists` (ALL `k ≥ 4`)
5. `D22List r` and `d22_exists` (ALL `r ≥ 1`)
-/

namespace GracefulH2Bridge

open GracefulH2AlphaPaths

/- ### 1. General helpers for `edgeWeights` and `Nodup` -/

lemma ew_sub_sym (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) : ew (n - a) (n - b) = ew a b := by
  simp only [ew]; omega

lemma ew_add_left (c a b : ℕ) : ew (c + a) (c + b) = ew a b := by
  simp only [ew]; omega

lemma edgeWeights_len (n : ℕ) (L : List ℕ) : (edgeWeights n L).length = n := by
  simp [edgeWeights]

lemma edgeWeights_getElem (n : ℕ) (L : List ℕ) (i : ℕ) (hi : i < n) (hlen : L.length = n + 1) :
    (edgeWeights n L)[i]'(by rw [edgeWeights_len]; exact hi) =
      ew (L[i]'(by omega)) (L[i + 1]'(by omega)) := by
  simp only [edgeWeights, List.getElem_map, List.getElem_range]
  rw [getElem!_eq_getElem_of_lt (by omega), getElem!_eq_getElem_of_lt (by omega)]

lemma edgeWeights_reverse (n : ℕ) (L : List ℕ) (hlen : L.length = n + 1) :
    edgeWeights n L.reverse = (edgeWeights n L).reverse := by
  apply List.ext_getElem
  · simp [edgeWeights]
  · intro i h1 h2
    have hi : i < n := by simp [edgeWeights] at h1; exact h1
    have hrlen : L.reverse.length = n + 1 := by simp [hlen]
    rw [edgeWeights_getElem n L.reverse i hi hrlen]
    have hrhs : (edgeWeights n L).reverse[i]'h2 = (edgeWeights n L)[n - 1 - i]'(by rw [edgeWeights_len]; omega) := by
      rw [List.getElem_reverse]; congr 1; rw [edgeWeights_len]
    rw [hrhs, edgeWeights_getElem n L (n - 1 - i) (by omega) hlen]
    have hrev1 : L.reverse[i]'(by rw [hrlen]; omega) = L[n - i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hrev2 : L.reverse[i + 1]'(by rw [hrlen]; omega) = L[n - 1 - i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [hrev1, hrev2]
    simp only [show n - 1 - i + 1 = n - i by omega]
    exact ew_comm _ _

lemma edgeWeights_map_comp (n : ℕ) (L : List ℕ) (hlen : L.length = n + 1)
    (hle : ∀ x ∈ L, x ≤ n) :
    edgeWeights n (L.map (fun x => n - x)) = edgeWeights n L := by
  apply List.ext_getElem
  · simp [edgeWeights]
  · intro i h1 h2
    have hi : i < n := by simp [edgeWeights] at h1; exact h1
    rw [edgeWeights_getElem n _ i hi (by simp [hlen])]
    rw [edgeWeights_getElem n _ i hi hlen]
    simp only [List.getElem_map]
    exact ew_sub_sym n _ _ (hle _ (List.getElem_mem _)) (hle _ (List.getElem_mem _))

lemma edgeWeights_map_shift (c n : ℕ) (L : List ℕ) (hlen : L.length = n + 1) :
    edgeWeights n (L.map (fun x => c + x)) = edgeWeights n L := by
  apply List.ext_getElem
  · simp [edgeWeights]
  · intro i h1 h2
    have hi : i < n := by simp [edgeWeights] at h1; exact h1
    rw [edgeWeights_getElem n _ i hi (by simp [hlen])]
    rw [edgeWeights_getElem n _ i hi hlen]
    simp only [List.getElem_map]
    exact ew_add_left c _ _

lemma edgeWeights_append_seam (L₁ L₂ : List ℕ) (n₁ n₂ : ℕ)
    (h1 : L₁.length = n₁ + 1) (h2 : L₂.length = n₂ + 1) :
    edgeWeights (n₁ + 1 + n₂) (L₁ ++ L₂) =
      edgeWeights n₁ L₁ ++ [ew (L₁[n₁]'(by omega)) (L₂[0]'(by omega))] ++ edgeWeights n₂ L₂ := by
  have hlen : (L₁ ++ L₂).length = n₁ + 1 + n₂ + 1 := by simp [h1, h2]; omega
  apply List.ext_getElem
  · simp [edgeWeights]; omega
  · intro i hi1 hi2
    have hi : i < n₁ + 1 + n₂ := by rw [edgeWeights_len] at hi1; exact hi1
    rw [edgeWeights_getElem _ _ i hi hlen]
    by_cases hlt : i < n₁
    · have h_len1 : i < (edgeWeights n₁ L₁).length := by rw [edgeWeights_len]; exact hlt
      have h_len2 : i < (edgeWeights n₁ L₁ ++ [ew (L₁[n₁]'(by omega)) (L₂[0]'(by omega))]).length := by
        rw [List.length_append, edgeWeights_len, List.length_singleton]; omega
      rw [List.getElem_append_left (h := h_len2), List.getElem_append_left (h := h_len1)]
      rw [edgeWeights_getElem n₁ L₁ i hlt h1]
      rw [List.getElem_append_left (h := by rw [h1]; omega),
          List.getElem_append_left (h := by rw [h1]; omega)]
    · by_cases heq : i = n₁
      · subst i
        have h_len1 : ¬ n₁ < (edgeWeights n₁ L₁).length := by rw [edgeWeights_len]; omega
        have h_len2 : n₁ < (edgeWeights n₁ L₁ ++ [ew (L₁[n₁]'(by omega)) (L₂[0]'(by omega))]).length := by
          rw [List.length_append, edgeWeights_len, List.length_singleton]; omega
        rw [List.getElem_append_left h_len2, List.getElem_append_right (Nat.le_of_not_lt h_len1)]
        simp only [edgeWeights_len, Nat.sub_self, List.getElem_singleton]
        rw [List.getElem_append_left (by rw [h1]; omega),
            List.getElem_append_right (by rw [h1])]
        congr 1; congr 1; omega
      · have h_len2 : (edgeWeights n₁ L₁ ++ [ew (L₁[n₁]'(by omega)) (L₂[0]'(by omega))]).length ≤ i := by
          rw [List.length_append, edgeWeights_len, List.length_singleton]; omega
        rw [List.getElem_append_right h_len2]
        have hidx : i - (edgeWeights n₁ L₁ ++ [ew (L₁[n₁]'(by omega)) (L₂[0]'(by omega))]).length =
            i - (n₁ + 1) := by rw [List.length_append, edgeWeights_len, List.length_singleton]
        simp only [hidx]
        rw [edgeWeights_getElem n₂ L₂ (i - (n₁ + 1)) (by omega) h2]
        rw [List.getElem_append_right (by rw [h1]; omega),
            List.getElem_append_right (by rw [h1]; omega)]
        congr 1 <;> (congr 1; omega)

lemma flatMap_pair_len (q : ℕ) (f g : ℕ → ℕ) :
    ((List.range q).flatMap (fun k => [f k, g k])).length = 2 * q := by
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; omega

lemma flatMap_pair_getElem (q : ℕ) (f g : ℕ → ℕ) (j : ℕ) (hj : j < q) :
    ((List.range q).flatMap (fun k => [f k, g k]))[2 * j]'(by rw [flatMap_pair_len]; omega) = f j ∧
    ((List.range q).flatMap (fun k => [f k, g k]))[2 * j + 1]'(by rw [flatMap_pair_len]; omega) = g j := by
  induction q generalizing f g j with
  | zero => omega
  | succ q ih =>
    have hrange : List.range (q + 1) = 0 :: (List.range q).map Nat.succ := by
      simp [List.range_succ_eq_map]
    have hflat : (List.range (q + 1)).flatMap (fun k => [f k, g k]) =
        f 0 :: g 0 :: (List.range q).flatMap (fun k => [f (k + 1), g (k + 1)]) := by
      rw [hrange, List.flatMap_cons, List.flatMap_map]; rfl
    cases j with
    | zero => simp [hflat]
    | succ j' =>
      have h := ih (fun k => f (k + 1)) (fun k => g (k + 1)) j' (by omega)
      have hget : ∀ (L : List ℕ) (i : ℕ) (h1 : L = f 0 :: g 0 :: (List.range q).flatMap (fun k => [f (k + 1), g (k + 1)]))
          (hi : i + 2 < L.length),
          L[i + 2]'hi = ((List.range q).flatMap (fun k => [f (k + 1), g (k + 1)]))[i]'(by
            subst h1; simp only [List.length_cons] at hi; omega) := by
        intro L i h1 hi; subst h1; rfl
      constructor
      · have h1 := hget _ (2 * j') hflat (by rw [flatMap_pair_len]; omega)
        simpa only [show 2 * j' + 2 = 2 * (j' + 1) by omega] using h1.trans h.1
      · have h2 := hget _ (2 * j' + 1) hflat (by rw [flatMap_pair_len]; omega)
        simpa only [show 2 * j' + 1 + 2 = 2 * (j' + 1) + 1 by omega] using h2.trans h.2

/-- Alternating leg `[0, top, 1, top-1, ...]` of length `a + 1` (`a` edges, `a ≤ top`). -/
def altLeg (a top : ℕ) : List ℕ :=
  0 :: ((List.range (a / 2)).flatMap (fun j => [top - j, j + 1]) ++
    if a % 2 = 0 then [] else [top - a / 2])

lemma altLeg_length (a top : ℕ) : (altLeg a top).length = a + 1 := by
  simp only [altLeg, List.length_cons, List.length_append, flatMap_pair_len]
  by_cases h : a % 2 = 0 <;> simp [h] <;> omega

lemma altLeg_getElem_even (a top j : ℕ) (hj : 2 * j ≤ a) :
    (altLeg a top)[2 * j]'(by rw [altLeg_length]; omega) = j := by
  cases j with
  | zero => simp [altLeg]
  | succ j' =>
    have hj' : j' < a / 2 := by omega
    have hstep : (altLeg a top)[2 * (j' + 1)]'(by rw [altLeg_length]; omega) =
        ((List.range (a / 2)).flatMap (fun k => [top - k, k + 1]) ++
          if a % 2 = 0 then [] else [top - a / 2])[2 * j' + 1]'(by
          simp; split_ifs <;> omega) := by
      simp only [altLeg]; rfl
    rw [hstep, List.getElem_append_left (by rw [flatMap_pair_len]; omega)]
    exact (flatMap_pair_getElem (a / 2) (fun k => top - k) (fun k => k + 1) j' hj').2

lemma altLeg_getElem_odd (a top j : ℕ) (hj : 2 * j + 1 ≤ a) :
    (altLeg a top)[2 * j + 1]'(by rw [altLeg_length]; omega) = top - j := by
  have hstep : (altLeg a top)[2 * j + 1]'(by rw [altLeg_length]; omega) =
      ((List.range (a / 2)).flatMap (fun k => [top - k, k + 1]) ++
        if a % 2 = 0 then [] else [top - a / 2])[2 * j]'(by
        simp only [List.length_append, flatMap_pair_len]; by_cases h : a % 2 = 0 <;> simp [h] <;> omega) := by
    simp only [altLeg]; rfl
  rw [hstep]
  by_cases hj' : j < a / 2
  · rw [List.getElem_append_left (by rw [flatMap_pair_len]; omega)]
    exact (flatMap_pair_getElem (a / 2) (fun k => top - k) (fun k => k + 1) j hj').1
  · have hjeq : j = a / 2 := by omega
    have hodd : a % 2 ≠ 0 := by omega
    rw [List.getElem_append_right (by rw [flatMap_pair_len]; omega)]
    simp [hodd, hjeq]

lemma altLeg_mem_bounds (a top x : ℕ) (ha : a ≤ top) (hx : x ∈ altLeg a top) :
    x ≤ a / 2 ∨ (top - (a - 1) / 2 ≤ x ∧ x ≤ top) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < a + 1 := by simpa [altLeg_length] using hi
  by_cases hp : i % 2 = 0
  · left
    have h := altLeg_getElem_even a top (i / 2) (by omega)
    have : 2 * (i / 2) = i := by omega
    simp only [this] at h; rw [h]; omega
  · right
    have h := altLeg_getElem_odd a top (i / 2) (by omega)
    have : 2 * (i / 2) + 1 = i := by omega
    simp only [this] at h; rw [h]; omega

lemma altLeg_nodup (a top : ℕ) (ha : a ≤ top) : (altLeg a top).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < a + 1 := by simpa [altLeg_length] using i.2
  have hj : j.1 < a + 1 := by simpa [altLeg_length] using j.2
  by_cases hpi : i.1 % 2 = 0 <;> by_cases hpj : j.1 % 2 = 0
  · have h1 := altLeg_getElem_even a top (i.1 / 2) (by omega)
    have h2 := altLeg_getElem_even a top (j.1 / 2) (by omega)
    have hi' : 2 * (i.1 / 2) = i.1 := by omega
    have hj' : 2 * (j.1 / 2) = j.1 := by omega
    simp only [hi'] at h1; simp only [hj'] at h2
    have : i.1 / 2 = j.1 / 2 := by rw [← h1, ← h2]; exact hij
    exact Fin.ext (by omega)
  · have h1 := altLeg_getElem_even a top (i.1 / 2) (by omega)
    have h2 := altLeg_getElem_odd a top (j.1 / 2) (by omega)
    have hi' : 2 * (i.1 / 2) = i.1 := by omega
    have hj' : 2 * (j.1 / 2) + 1 = j.1 := by omega
    simp only [hi'] at h1; simp only [hj'] at h2
    have : i.1 / 2 = top - j.1 / 2 := by rw [← h1, ← h2]; exact hij
    omega
  · have h1 := altLeg_getElem_odd a top (i.1 / 2) (by omega)
    have h2 := altLeg_getElem_even a top (j.1 / 2) (by omega)
    have hi' : 2 * (i.1 / 2) + 1 = i.1 := by omega
    have hj' : 2 * (j.1 / 2) = j.1 := by omega
    simp only [hi'] at h1; simp only [hj'] at h2
    have : top - i.1 / 2 = j.1 / 2 := by rw [← h1, ← h2]; exact hij
    omega
  · have h1 := altLeg_getElem_odd a top (i.1 / 2) (by omega)
    have h2 := altLeg_getElem_odd a top (j.1 / 2) (by omega)
    have hi' : 2 * (i.1 / 2) + 1 = i.1 := by omega
    have hj' : 2 * (j.1 / 2) + 1 = j.1 := by omega
    simp only [hi'] at h1; simp only [hj'] at h2
    have : top - i.1 / 2 = top - j.1 / 2 := by rw [← h1, ← h2]; exact hij
    exact Fin.ext (by omega)

lemma altLeg_edgeWeights_getElem (a top i : ℕ) (hi : i < a) (ha : a ≤ top) :
    (edgeWeights a (altLeg a top))[i]'(by rw [edgeWeights_len]; exact hi) = top - i := by
  rw [edgeWeights_getElem a (altLeg a top) i hi (altLeg_length a top)]
  by_cases hp : i % 2 = 0
  · have h1 := altLeg_getElem_even a top (i / 2) (by omega)
    have h2 := altLeg_getElem_odd a top (i / 2) (by omega)
    have hi1 : 2 * (i / 2) = i := by omega
    have hi2 : 2 * (i / 2) + 1 = i + 1 := by omega
    simp only [hi1] at h1; simp only [hi2] at h2
    rw [h1, h2]; simp only [ew]; omega
  · have h1 := altLeg_getElem_odd a top (i / 2) (by omega)
    have h2 := altLeg_getElem_even a top (i / 2 + 1) (by omega)
    have hi1 : 2 * (i / 2) + 1 = i := by omega
    have hi2 : 2 * (i / 2 + 1) = i + 1 := by omega
    simp only [hi1] at h1; simp only [hi2] at h2
    rw [h1, h2]; simp only [ew]; omega

lemma altLeg_edgeWeights_bounds (a top w : ℕ) (ha : a ≤ top) (hw : w ∈ edgeWeights a (altLeg a top)) :
    top - a + 1 ≤ w ∧ w ≤ top := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < a := by simpa [edgeWeights_len] using hi
  rw [altLeg_edgeWeights_getElem a top i hi' ha]
  omega

lemma altLeg_edgeWeights_nodup (a top : ℕ) (ha : a ≤ top) : (edgeWeights a (altLeg a top)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < a := by simpa [edgeWeights_len] using i.2
  have hj : j.1 < a := by simpa [edgeWeights_len] using j.2
  have h1 := altLeg_edgeWeights_getElem a top i.1 hi ha
  have h2 := altLeg_edgeWeights_getElem a top j.1 hj ha
  have : top - i.1 = top - j.1 := by rw [← h1, ← h2]; exact hij
  exact Fin.ext (by omega)

lemma altLeg_head (a top : ℕ) : (altLeg a top)[0]'(by rw [altLeg_length]; omega) = 0 := by
  simp [altLeg]

lemma altLeg_rev_last (a top : ℕ) :
    (altLeg a top).reverse[a]'(by simp [altLeg_length]) = 0 := by
  rw [List.getElem_reverse (by simp [altLeg_length])]
  simp only [altLeg_length, Nat.add_sub_cancel, Nat.sub_self]
  exact altLeg_head a top

/- ### 2. `GracefulPathList` (ALL `0 ≤ s ≤ n`, zero exceptions!) -/

structure GracefulPathList (n s : ℕ) where
  L : List ℕ
  len : L.length = n + 1
  head : L[0]'(by omega) = s
  nodup : L.Nodup
  mem_le : ∀ x ∈ L, x ≤ n
  weights_mem : ∀ i (hi : i < n),
    1 ≤ ew (L[i]'(by omega)) (L[i + 1]'(by omega)) ∧
    ew (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ n
  weights_nodup : (edgeWeights n L).Nodup

def ofAlphaPath {n s : ℕ} (P : AlphaPathList n s) : GracefulPathList n s where
  L := P.L
  len := P.len
  head := P.head
  nodup := P.nodup
  mem_le := P.mem_le
  weights_mem := P.weights_mem
  weights_nodup := P.weights_nodup

def gracefulPath_comp {n s : ℕ} (P : GracefulPathList n s) :
    GracefulPathList n (n - s) where
  L := P.L.map (fun x => n - x)
  len := by simp [P.len]
  head := by simp [P.head]
  nodup := P.nodup.map_on fun a ha b hb hab => by
    have := P.mem_le a ha; have := P.mem_le b hb; omega
  mem_le := by
    intro x hx; simp only [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩; omega
  weights_mem := by
    intro i hi
    simp only [List.getElem_map]
    rw [ew_sub_sym n _ _ (P.mem_le _ (List.getElem_mem _)) (P.mem_le _ (List.getElem_mem _))]
    exact P.weights_mem i hi
  weights_nodup := by
    rw [edgeWeights_map_comp n P.L P.len P.mem_le]
    exact P.weights_nodup

/-- Helper: edge weight bounds of `altPrefix s hi` when `s < hi`. -/
lemma altPrefix_ew_bounds (s hi w : ℕ) (hsep : s < hi) (hw : w ∈ edgeWeights (2 * s) (altPrefix s hi)) :
    hi - s ≤ w ∧ w ≤ hi + s - 1 := by
  obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < 2 * s := by simpa [edgeWeights_len] using hi_lt
  rw [edgeWeights_getElem (2 * s) (altPrefix s hi) i hi' (altPrefix_length s hi)]
  rw [altPrefix_edge_weight s hi i hsep hi']; omega

/-- The single `(4s, s)` case (`s ≥ 1`): `altPrefix s (3s+1) ++ (alphaPath (2s-1) (s-1)).map (s+1+·)`. -/
def gracefulPath_4s (s : ℕ) (hs : 1 ≤ s) (Q : AlphaPathList (2 * s - 1) (s - 1)) :
    GracefulPathList (4 * s) s := by
  let P := altPrefix s (3 * s + 1)
  let R := Q.L.map (fun x => s + 1 + x)
  have hP_len : P.length = 2 * s + 1 := altPrefix_length s (3 * s + 1)
  have hR_len : R.length = 2 * s := by simp [R, Q.len]; omega
  refine ⟨P ++ R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hP_len, hR_len]; omega
  · rw [List.getElem_append_left (by omega)]
    have h := altPrefix_getElem_even s (3 * s + 1) 0 (by omega)
    simpa using h
  · rw [List.nodup_append]
    refine ⟨altPrefix_nodup s (3 * s + 1) (by omega),
      Q.nodup.map (fun a b hab => by omega), ?_⟩
    intro x hx y hy hxy
    rw [hxy] at hx
    simp only [R, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hz_le := Q.mem_le z hz
    rw [altPrefix_mem_iff] at hx
    omega
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [altPrefix_mem_iff] at hx; omega
    · simp only [R, List.mem_map] at hx
      rcases hx with ⟨z, hz, rfl⟩
      have := Q.mem_le z hz; omega
  · intro i hi
    by_cases h1 : i < 2 * s
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have hw := altPrefix_edge_weight s (3 * s + 1) i (by omega) h1
      rw [hw]; omega
    · by_cases h2 : i = 2 * s
      · subst i
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hP_last := altPrefix_getElem_even s (3 * s + 1) s (le_refl s)
        have hPl : P[2 * s]'(by omega) = 0 := by simpa using altPrefix_getElem_even s (3 * s + 1) s (le_refl s)
        have hR0 : R[2 * s + 1 - P.length]'(by omega) = s + 1 + (s - 1) := by
          simp only [hP_len, Nat.sub_self, R, List.getElem_map, Q.head]
        rw [hPl, hR0]; simp only [ew]; omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hR1 : R[i - P.length]'(by omega) = s + 1 + Q.L[i - (2 * s + 1)]'(by have := Q.len; omega) := by
          simp only [hP_len, R, List.getElem_map]
        have hR2 : R[i + 1 - P.length]'(by omega) = s + 1 + Q.L[i - (2 * s + 1) + 1]'(by have := Q.len; omega) := by
          simp only [hP_len, show i + 1 - (2 * s + 1) = i - (2 * s + 1) + 1 by omega, R, List.getElem_map]
        rw [hR1, hR2, ew_add_left (s + 1)]
        have hq := Q.weights_mem (i - (2 * s + 1)) (by omega); dsimp only [ew] at hq; simp only [ew]; exact ⟨hq.1, by omega⟩
  · have hseam : edgeWeights (4 * s) (P ++ R) =
        edgeWeights (2 * s) P ++ [2 * s] ++ edgeWeights (2 * s - 1) Q.L := by
      have h := edgeWeights_append_seam P R (2 * s) (2 * s - 1) hP_len (by omega)
      have heq_n : 2 * s + 1 + (2 * s - 1) = 4 * s := by omega
      rw [heq_n] at h; rw [h]; congr 1
      · congr 1
        have hPl : P[2 * s]'(by omega) = 0 := by simpa using altPrefix_getElem_even s (3 * s + 1) s (le_refl s)
        have hR0 : R[0]'(by omega) = s + 1 + (s - 1) := by simp only [R, List.getElem_map, Q.head]
        rw [hPl, hR0]; simp only [ew]; congr 1; omega
      · exact edgeWeights_map_shift (s + 1) (2 * s - 1) Q.L Q.len
    rw [hseam, List.nodup_append, List.nodup_append]
    have hP_ew_nd : (edgeWeights (2 * s) P).Nodup := by
      rw [List.nodup_iff_injective_getElem]; intro i j hij
      have hi' : i.1 < 2 * s := by simpa [edgeWeights_len] using i.2
      have hj' : j.1 < 2 * s := by simpa [edgeWeights_len] using j.2
      have h1 := edgeWeights_getElem (2 * s) P i.1 hi' hP_len
      have h2 := edgeWeights_getElem (2 * s) P j.1 hj' hP_len
      dsimp only at hij
      rw [h1, h2, altPrefix_edge_weight s (3 * s + 1) i.1 (by omega) hi',
          altPrefix_edge_weight s (3 * s + 1) j.1 (by omega) hj'] at hij
      exact Fin.ext (by omega)
    refine ⟨⟨hP_ew_nd, List.nodup_singleton _, ?_⟩, Q.weights_nodup, ?_⟩
    · intro w hw1 w2 hw2 hww
      rw [List.mem_singleton] at hw2; subst hw2; rw [hww] at hw1
      have := altPrefix_ew_bounds s (3 * s + 1) (2 * s) (by omega) hw1
      omega
    · intro w hw1 w2 hw2 hww
      rw [hww] at hw1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw2
      have hj' : j < 2 * s - 1 := by rw [edgeWeights_len] at hj; exact hj
      rw [edgeWeights_getElem (2 * s - 1) Q.L j hj' Q.len] at hw1
      have hqb := Q.weights_mem j hj'
      have hql := Q.len
      have hq2 : ew (Q.L[j]'(by omega)) (Q.L[j + 1]'(by omega)) ≤ 2 * s - 1 := hqb.2
      rw [List.mem_append, List.mem_singleton] at hw1
      rcases hw1 with hw1 | hw1
      · have hab := altPrefix_ew_bounds s (3 * s + 1) _ (by omega) hw1
        have hle' := le_trans hab.1 hq2
        omega
      · rw [hw1] at hq2; omega

theorem gracefulPath_exists (n s : ℕ) (hs : s ≤ n) : Nonempty (GracefulPathList n s) := by
  by_cases hle : s ≤ n / 2
  · by_cases h4 : n % 4 = 0 ∧ s = n / 4
    · by_cases hs0 : s = 0
      · subst hs0; exact ⟨ofAlphaPath (alphaPath_zero n)⟩
      · have hn : n = 4 * s := by omega
        obtain ⟨Q⟩ := alphaPath_exists (2 * s - 1) (s - 1) (by omega) (by omega)
        rw [hn]; exact ⟨gracefulPath_4s s (by omega) Q⟩
    · obtain ⟨P⟩ := alphaPath_exists n s hle h4
      exact ⟨ofAlphaPath P⟩
  · have hle' : n - s ≤ n / 2 := by omega
    by_cases h4 : n % 4 = 0 ∧ n - s = n / 4
    · have hn : n = 4 * (n - s) := by omega
      have hs1 : 1 ≤ n - s := by omega
      obtain ⟨Q⟩ := alphaPath_exists (2 * (n - s) - 1) ((n - s) - 1) (by omega) (by omega)
      have hP : GracefulPathList n (n - s) := by
        generalize hk : n - s = k at hn hs1 Q ⊢
        subst hn
        exact gracefulPath_4s k hs1 Q
      have hret := gracefulPath_comp hP
      have : n - (n - s) = s := by omega
      rw [this] at hret
      exact ⟨hret⟩
    · obtain ⟨P⟩ := alphaPath_exists n (n - s) hle' h4
      have hret := gracefulPath_comp (ofAlphaPath P)
      have : n - (n - s) = s := by omega
      rw [this] at hret
      exact ⟨hret⟩

/- ### 3. `PathZeroAtList a b` (ALL `1 ≤ a, 1 ≤ b`, zero exceptions!) -/

structure PathZeroAtList (a b : ℕ) where
  L : List ℕ
  len : L.length = a + b + 1
  zero_at : L[a]'(by omega) = 0
  nodup : L.Nodup
  mem_le : ∀ x ∈ L, x ≤ a + b
  weights_mem : ∀ i (hi : i < a + b),
    1 ≤ ew (L[i]'(by omega)) (L[i + 1]'(by omega)) ∧
    ew (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ a + b
  weights_nodup : (edgeWeights (a + b) L).Nodup

def pathZeroAt_rev {a b : ℕ} (P : PathZeroAtList a b) : PathZeroAtList b a where
  L := P.L.reverse
  len := by simp [P.len]; omega
  zero_at := by
    rw [List.getElem_reverse]
    have hidx : P.L.length - 1 - b = a := by rw [P.len]; omega
    simp only [hidx]; exact P.zero_at
  nodup := List.nodup_reverse.mpr P.nodup
  mem_le := by intro x hx; have := P.mem_le x (List.mem_reverse.mp hx); omega
  weights_mem := by
    intro i hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have h1 : P.L.length - 1 - i = (a + b - 1 - i) + 1 := by rw [P.len]; omega
    have h2 : P.L.length - 1 - (i + 1) = a + b - 1 - i := by rw [P.len]; omega
    simp only [h1, h2]
    rw [ew_comm]
    have := P.weights_mem (a + b - 1 - i) (by omega); omega
  weights_nodup := by
    rw [show b + a = a + b by omega, edgeWeights_reverse (a + b) P.L P.len]
    exact List.nodup_reverse.mpr P.weights_nodup

theorem pathZeroAt_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    Nonempty (PathZeroAtList a b) := by
  let n := a + b
  let lo := a / 2 + 1
  let P := (altLeg a n).reverse
  obtain ⟨Q⟩ := gracefulPath_exists (b - 1) (b - lo) (by omega)
  let R := Q.L.map (fun x => lo + x)
  have hP_len : P.length = a + 1 := by simp [P, altLeg_length]
  have hR_len : R.length = b := by simp [R, Q.len]; omega
  refine ⟨⟨P ++ R, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [hP_len, hR_len]; omega
  · rw [List.getElem_append_left (by omega)]
    exact altLeg_rev_last a n
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (altLeg_nodup a n (by omega)),
      Q.nodup.map (fun x y h => by omega), ?_⟩
    intro x hx y hy hxy
    rw [hxy] at hx
    have hxa : y ∈ altLeg a n := List.mem_reverse.mp hx
    simp only [R, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hzb := Q.mem_le z hz
    have hbd := altLeg_mem_bounds a n (lo + z) (by omega) hxa
    omega
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have hbd := altLeg_mem_bounds a n x (by omega) (List.mem_reverse.mp hx); omega
    · simp only [R, List.mem_map] at hx
      rcases hx with ⟨z, hz, rfl⟩
      have := Q.mem_le z hz; omega
  · intro i hi
    by_cases h1 : i < a
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have hw : ew (P[i]'(by omega)) (P[i + 1]'(by omega)) =
          (edgeWeights a P)[i]'(by rw [edgeWeights_len]; exact h1) :=
        (edgeWeights_getElem a P i h1 hP_len).symm
      rw [hw]
      have heq : edgeWeights a P = (edgeWeights a (altLeg a n)).reverse :=
        edgeWeights_reverse a (altLeg a n) (altLeg_length a n)
      have hmem : (edgeWeights a P)[i]'(by rw [edgeWeights_len]; exact h1) ∈
          edgeWeights a (altLeg a n) := by
        rw [← List.mem_reverse, ← heq]; exact List.getElem_mem _
      have := altLeg_edgeWeights_bounds a n _ (by omega) hmem
      omega
    · by_cases h2 : i = a
      · subst i
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx : a + 1 - P.length = 0 := by omega
        simp only [hidx, R, List.getElem_map, Q.head]
        have hPl : P[a]'(by omega) = 0 := altLeg_rev_last a n
        simp only [hPl, ew]; omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx1 : i - P.length = i - (a + 1) := by omega
        have hidx2 : i + 1 - P.length = i - (a + 1) + 1 := by omega
        simp only [hidx1, hidx2, R, List.getElem_map]
        rw [ew_add_left lo]
        have := Q.weights_mem (i - (a + 1)) (by omega)
        omega
  · have hseam : edgeWeights (a + b) (P ++ R) =
        edgeWeights a P ++ [b] ++ edgeWeights (b - 1) Q.L := by
      have h := edgeWeights_append_seam P R a (b - 1) hP_len (by omega)
      have heq_n : a + 1 + (b - 1) = a + b := by omega
      rw [heq_n] at h; rw [h]
      congr 1
      · congr 1
        have hPl : P[a]'(by omega) = 0 := altLeg_rev_last a n
        simp only [hPl, R, List.getElem_map, Q.head, ew]; congr 1; omega
      · exact edgeWeights_map_shift lo (b - 1) Q.L Q.len
    rw [hseam, List.nodup_append, List.nodup_append]
    have hP_rev : edgeWeights a P = (edgeWeights a (altLeg a n)).reverse :=
      edgeWeights_reverse a (altLeg a n) (altLeg_length a n)
    refine ⟨⟨by rw [hP_rev]; exact List.nodup_reverse.mpr (altLeg_edgeWeights_nodup a n (by omega)),
      List.nodup_singleton _, ?_⟩, Q.weights_nodup, ?_⟩
    · intro w hw1 w2 hw2 hww
      rw [List.mem_singleton] at hw2; subst w2; rw [hww, hP_rev, List.mem_reverse] at hw1
      have := altLeg_edgeWeights_bounds a n _ (by omega) hw1; omega
    · intro w hw1 w2 hw2 hww
      rw [hww] at hw1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw2
      have hj' : j < b - 1 := by rw [edgeWeights_len] at hj; exact hj
      rw [edgeWeights_getElem (b - 1) Q.L j hj' Q.len] at hw1
      have hqb := Q.weights_mem j hj'
      rw [List.mem_append, List.mem_singleton] at hw1
      rcases hw1 with hw1 | hw1
      · rw [hP_rev, List.mem_reverse] at hw1
        have := altLeg_edgeWeights_bounds a n _ (by omega) hw1; omega
      · omega

theorem pathZeroAt_exists (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Nonempty (PathZeroAtList a b) := by
  by_cases hab : a ≤ b
  · exact pathZeroAt_le ha hb hab
  · obtain ⟨P⟩ := pathZeroAt_le hb ha (by omega)
    exact ⟨pathZeroAt_rev P⟩

/- ### 4. `PathAlphaZeroAtList a b` (ALL `1 ≤ a, 1 ≤ b`, `(a, b) ≠ (2, 2)`!) -/

structure PathAlphaZeroAtList (a b : ℕ) where
  L : List ℕ
  α : ℕ
  len : L.length = a + b + 1
  zero_at : L[a]'(by omega) = 0
  α_le : α ≤ a + b
  nodup : L.Nodup
  mem_le : ∀ x ∈ L, x ≤ a + b
  bipartite : ∀ i (hi : i < a + b + 1),
    if i % 2 = a % 2 then L[i]'(by omega) ≤ α else α < L[i]'(by omega)
  weights_mem : ∀ i (hi : i < a + b),
    1 ≤ ew (L[i]'(by omega)) (L[i + 1]'(by omega)) ∧
    ew (L[i]'(by omega)) (L[i + 1]'(by omega)) ≤ a + b
  weights_nodup : (edgeWeights (a + b) L).Nodup

def pathAlphaZeroAt_rev {a b : ℕ} (P : PathAlphaZeroAtList a b) : PathAlphaZeroAtList b a where
  L := P.L.reverse
  α := P.α
  len := by simp [P.len]; omega
  zero_at := by
    rw [List.getElem_reverse]
    have hidx : P.L.length - 1 - b = a := by rw [P.len]; omega
    simp only [hidx]; exact P.zero_at
  α_le := by have := P.α_le; omega
  nodup := List.nodup_reverse.mpr P.nodup
  mem_le := by intro x hx; have := P.mem_le x (List.mem_reverse.mp hx); omega
  bipartite := by
    intro i hi
    rw [List.getElem_reverse]
    have hidx : P.L.length - 1 - i = a + b - i := by rw [P.len]; omega
    simp only [hidx]
    have hb := P.bipartite (a + b - i) (by omega)
    have hpar : (a + b - i) % 2 = a % 2 ↔ i % 2 = b % 2 := by omega
    by_cases h1 : i % 2 = b % 2
    · rw [if_pos h1]; rw [if_pos (hpar.mpr h1)] at hb; exact hb
    · rw [if_neg h1]; rw [if_neg (fun h => h1 (hpar.mp h))] at hb; exact hb
  weights_mem := by
    intro i hi
    have h1 : P.L.reverse[i]'(by simp [P.len]; omega) = P.L[a + b - 1 - i + 1]'(by rw [P.len]; omega) := by
      rw [List.getElem_reverse]; congr 1; rw [P.len]; omega
    have h2 : P.L.reverse[i + 1]'(by simp [P.len]; omega) = P.L[a + b - 1 - i]'(by rw [P.len]; omega) := by
      rw [List.getElem_reverse]; congr 1; rw [P.len]; omega
    rw [h1, h2, ew_comm]
    have hw := P.weights_mem (a + b - 1 - i) (by omega)
    exact ⟨hw.1, by omega⟩
  weights_nodup := by
    rw [show b + a = a + b by omega, edgeWeights_reverse (a + b) P.L P.len]
    exact List.nodup_reverse.mpr P.weights_nodup

/-- Helper: `pazR k = [0, 4k, 1, 4k-1, ..., k-2, 3k+2, k, 3k+1, k+1]` (`k ≥ 3`, skips `k-1`). -/
def pazR (k : ℕ) : List ℕ :=
  0 :: ((List.range (k - 2)).flatMap (fun j => [4 * k - j, j + 1]) ++ [3 * k + 2, k, 3 * k + 1, k + 1])

lemma pazR_length (k : ℕ) (hk : 3 ≤ k) : (pazR k).length = 2 * k + 1 := by
  simp only [pazR, List.length_cons, List.length_append, List.length_nil, flatMap_pair_len]; omega

lemma pazR_getElem_even (k j : ℕ) (hk : 3 ≤ k) (hj : j ≤ k) :
    (pazR k)[2 * j]'(by rw [pazR_length k hk]; omega) =
      if j ≤ k - 2 then j else j + 1 := by
  cases j with
  | zero => simp [pazR]
  | succ j' =>
    have hstep : (pazR k)[2 * (j' + 1)]'(by rw [pazR_length k hk]; omega) =
        ((List.range (k - 2)).flatMap (fun m => [4 * k - m, m + 1]) ++ [3 * k + 2, k, 3 * k + 1, k + 1])[2 * j' + 1]'(by
          simp; omega) := by
      simp only [pazR]; rfl
    rw [hstep]
    by_cases h1 : j' + 1 ≤ k - 2
    · rw [if_pos h1, List.getElem_append_left (by rw [flatMap_pair_len]; omega)]
      exact (flatMap_pair_getElem (k - 2) (fun m => 4 * k - m) (fun m => m + 1) j' (by omega)).2
    · rw [if_neg h1, List.getElem_append_right (by rw [flatMap_pair_len]; omega)]
      have hcases : j' + 1 = k - 1 ∨ j' + 1 = k := by omega
      rcases hcases with hc | hc
      · have h1 : 2 * j' + 1 - 2 * (k - 2) = 1 := by omega
        simp only [flatMap_pair_len, h1, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · have h3 : 2 * j' + 1 - 2 * (k - 2) = 3 := by omega
        simp only [flatMap_pair_len, h3, List.getElem_cons_succ, List.getElem_cons_zero]; omega

lemma pazR_getElem_odd (k j : ℕ) (hk : 3 ≤ k) (hj : j < k) :
    (pazR k)[2 * j + 1]'(by rw [pazR_length k hk]; omega) = 4 * k - j := by
  have hstep : (pazR k)[2 * j + 1]'(by rw [pazR_length k hk]; omega) =
      ((List.range (k - 2)).flatMap (fun m => [4 * k - m, m + 1]) ++ [3 * k + 2, k, 3 * k + 1, k + 1])[2 * j]'(by
        simp; omega) := by
    simp only [pazR]; rfl
  rw [hstep]
  by_cases h1 : j < k - 2
  · rw [List.getElem_append_left (by rw [flatMap_pair_len]; omega)]
    exact (flatMap_pair_getElem (k - 2) (fun m => 4 * k - m) (fun m => m + 1) j h1).1
  · rw [List.getElem_append_right (by rw [flatMap_pair_len]; omega)]
    have hcases : j = k - 2 ∨ j = k - 1 := by omega
    rcases hcases with hc | hc
    · have h0 : 2 * j - 2 * (k - 2) = 0 := by omega
      simp only [flatMap_pair_len, h0, List.getElem_cons_zero]; omega
    · have h2 : 2 * j - 2 * (k - 2) = 2 := by omega
      simp only [flatMap_pair_len, h2, List.getElem_cons_succ, List.getElem_cons_zero]; omega

lemma pazR_nodup (k : ℕ) (hk : 3 ≤ k) : (pazR k).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < 2 * k + 1 := by simpa [pazR_length k hk] using i.2
  have hj : j.1 < 2 * k + 1 := by simpa [pazR_length k hk] using j.2
  by_cases hpi : i.1 % 2 = 0 <;> by_cases hpj : j.1 % 2 = 0
  · have h1 := pazR_getElem_even k (i.1 / 2) hk (by omega)
    have h2 := pazR_getElem_even k (j.1 / 2) hk (by omega)
    simp only [show 2 * (i.1 / 2) = i.1 by omega] at h1
    simp only [show 2 * (j.1 / 2) = j.1 by omega] at h2
    have heq : (if i.1 / 2 ≤ k - 2 then i.1 / 2 else i.1 / 2 + 1) =
        (if j.1 / 2 ≤ k - 2 then j.1 / 2 else j.1 / 2 + 1) := by
      rw [← h1, ← h2]; exact hij
    split_ifs at heq <;> exact Fin.ext (by omega)
  · have h1 := pazR_getElem_even k (i.1 / 2) hk (by omega)
    have h2 := pazR_getElem_odd k (j.1 / 2) hk (by omega)
    simp only [show 2 * (i.1 / 2) = i.1 by omega] at h1
    simp only [show 2 * (j.1 / 2) + 1 = j.1 by omega] at h2
    have heq : (if i.1 / 2 ≤ k - 2 then i.1 / 2 else i.1 / 2 + 1) = 4 * k - j.1 / 2 := by
      rw [← h1, ← h2]; exact hij
    split_ifs at heq <;> omega
  · have h1 := pazR_getElem_odd k (i.1 / 2) hk (by omega)
    have h2 := pazR_getElem_even k (j.1 / 2) hk (by omega)
    simp only [show 2 * (i.1 / 2) + 1 = i.1 by omega] at h1
    simp only [show 2 * (j.1 / 2) = j.1 by omega] at h2
    have heq : 4 * k - i.1 / 2 = (if j.1 / 2 ≤ k - 2 then j.1 / 2 else j.1 / 2 + 1) := by
      rw [← h1, ← h2]; exact hij
    split_ifs at heq <;> omega
  · have h1 := pazR_getElem_odd k (i.1 / 2) hk (by omega)
    have h2 := pazR_getElem_odd k (j.1 / 2) hk (by omega)
    simp only [show 2 * (i.1 / 2) + 1 = i.1 by omega] at h1
    simp only [show 2 * (j.1 / 2) + 1 = j.1 by omega] at h2
    have heq : 4 * k - i.1 / 2 = 4 * k - j.1 / 2 := by rw [← h1, ← h2]; exact hij
    exact Fin.ext (by omega)

lemma pazR_mem_bounds (k x : ℕ) (hk : 3 ≤ k) (hx : x ∈ pazR k) :
    (x ≤ k + 1 ∧ x ≠ k - 1) ∨ (3 * k + 1 ≤ x ∧ x ≤ 4 * k) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < 2 * k + 1 := by rw [pazR_length k hk] at hi; exact hi
  by_cases hp : i % 2 = 0
  · have h := pazR_getElem_even k (i / 2) hk (by omega)
    simp only [show 2 * (i / 2) = i by omega] at h
    rw [h]; left; split_ifs <;> omega
  · have h := pazR_getElem_odd k (i / 2) hk (by omega)
    simp only [show 2 * (i / 2) + 1 = i by omega] at h
    rw [h]; right; omega

lemma pazR_ew_getElem (k i : ℕ) (hk : 3 ≤ k) (hi : i < 2 * k) :
    (edgeWeights (2 * k) (pazR k))[i]'(by rw [edgeWeights_len]; exact hi) =
      if i ≤ 2 * k - 4 then 4 * k - i else 4 * k - 1 - i := by
  rw [edgeWeights_getElem (2 * k) (pazR k) i hi (pazR_length k hk)]
  by_cases hp : i % 2 = 0
  · have h1 := pazR_getElem_even k (i / 2) hk (by omega)
    have h2 := pazR_getElem_odd k (i / 2) hk (by omega)
    simp only [show 2 * (i / 2) = i by omega] at h1
    simp only [show 2 * (i / 2) + 1 = i + 1 by omega] at h2
    rw [h1, h2]; simp only [ew]; split_ifs <;> omega
  · have h1 := pazR_getElem_odd k (i / 2) hk (by omega)
    have h2 := pazR_getElem_even k (i / 2 + 1) hk (by omega)
    simp only [show 2 * (i / 2) + 1 = i by omega] at h1
    simp only [show 2 * (i / 2 + 1) = i + 1 by omega] at h2
    rw [h1, h2]; simp only [ew]; split_ifs <;> omega

lemma pazR_ew_nodup (k : ℕ) (hk : 3 ≤ k) : (edgeWeights (2 * k) (pazR k)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < 2 * k := by simpa [edgeWeights_len] using i.2
  have hj : j.1 < 2 * k := by simpa [edgeWeights_len] using j.2
  have h1 := pazR_ew_getElem k i.1 hk hi
  have h2 := pazR_ew_getElem k j.1 hk hj
  have heq : (if i.1 ≤ 2 * k - 4 then 4 * k - i.1 else 4 * k - 1 - i.1) =
      (if j.1 ≤ 2 * k - 4 then 4 * k - j.1 else 4 * k - 1 - j.1) := by
    rw [← h1, ← h2]; exact hij
  split_ifs at heq <;> exact Fin.ext (by omega)

lemma pazR_ew_bounds (k w : ℕ) (hk : 3 ≤ k) (hw : w ∈ edgeWeights (2 * k) (pazR k)) :
    2 * k ≤ w ∧ w ≤ 4 * k ∧ w ≠ 2 * k + 3 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < 2 * k := by rw [edgeWeights_len] at hi; exact hi
  rw [pazR_ew_getElem k i hk hi']
  split_ifs <;> omega

/-- `pathAlphaZeroAt (2k) (2k)` for all `k ≥ 2`! -/
theorem pathAlphaZeroAt_2k_2k (k : ℕ) (hk : 2 ≤ k) : Nonempty (PathAlphaZeroAtList (2 * k) (2 * k)) := by
  by_cases h2 : k = 2
  · subst h2
    exact ⟨⟨[3, 5, 4, 7, 0, 8, 2, 6, 1], 4, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩⟩
  by_cases h5 : k = 5
  · subst h5
    exact ⟨⟨[3, 19, 2, 17, 4, 16, 5, 12, 8, 18, 0, 20, 1, 15, 6, 14, 9, 11, 10, 13, 7],
      10, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  have hk3 : 3 ≤ k := by omega
  have hne_sub : ¬ ((2 * k - 2) % 4 = 0 ∧ k - 3 = (2 * k - 2) / 4) := by omega
  obtain ⟨Q⟩ := alphaPath_exists (2 * k - 2) (k - 3) (by omega) hne_sub
  let L_body := (Q.L.map (fun x => 3 * k - x)) ++ [k - 1]
  let P := L_body.reverse
  let R := pazR k
  have hL_body_len : L_body.length = 2 * k := by simp [L_body, Q.len]; omega
  have hP_len : P.length = 2 * k := by simp [P, hL_body_len]
  have hR_len : R.length = 2 * k + 1 := pazR_length k hk3
  have hL_ew_get : ∀ i (hi : i < 2 * k - 1),
      (edgeWeights (2 * k - 1) L_body)[i]'(by rw [edgeWeights_len]; exact hi) =
        if hq : i < 2 * k - 2 then ew (Q.L[i]'(by have := Q.len; omega)) (Q.L[i + 1]'(by have := Q.len; omega))
        else 2 * k - 1 := by
    intro i hi
    rw [edgeWeights_getElem (2 * k - 1) L_body i hi (by omega)]
    by_cases h1 : i < 2 * k - 2
    · rw [dif_pos h1]
      have ha : Q.L[i]'(by have := Q.len; omega) ≤ 2 * k - 2 := Q.mem_le _ (List.getElem_mem _)
      have hb : Q.L[i + 1]'(by have := Q.len; omega) ≤ 2 * k - 2 := Q.mem_le _ (List.getElem_mem _)
      have hL1 : L_body[i]'(by omega) = 3 * k - Q.L[i]'(by have := Q.len; omega) := by
        simp only [L_body]; rw [List.getElem_append_left (by simp [Q.len]; omega), List.getElem_map]
      have hL2 : L_body[i + 1]'(by omega) = 3 * k - Q.L[i + 1]'(by have := Q.len; omega) := by
        simp only [L_body]; rw [List.getElem_append_left (by simp [Q.len]; omega), List.getElem_map]
      rw [hL1, hL2]; simp only [ew]; omega
    · have heq : i = 2 * k - 2 := by omega
      subst heq
      rw [dif_neg (by omega)]
      have hlast := Q.last
      simp only [show (2 * k - 2) % 2 = 0 by omega, ↓reduceIte] at hlast
      have hL1 : L_body[2 * k - 2]'(by omega) = 3 * k - Q.L[2 * k - 2]'(by have := Q.len; omega) := by
        simp only [L_body]; rw [List.getElem_append_left (by simp [Q.len]), List.getElem_map]
      have hL2 : L_body[2 * k - 2 + 1]'(by omega) = k - 1 := by
        simp only [L_body]; rw [List.getElem_append_right (by simp [Q.len])]
        simp [Q.len]
      rw [hL1, hL2, hlast]; simp only [ew]; omega
  have hL_ew_nodup : (edgeWeights (2 * k - 1) L_body).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < 2 * k - 1 := by simpa [edgeWeights_len] using i.2
    have hj : j.1 < 2 * k - 1 := by simpa [edgeWeights_len] using j.2
    have h1 := hL_ew_get i.1 hi
    have h2 := hL_ew_get j.1 hj
    dsimp only at hij
    rw [h1, h2] at hij
    by_cases a1 : i.1 < 2 * k - 2 <;> by_cases a2 : j.1 < 2 * k - 2
    · simp only [dif_pos a1, dif_pos a2] at hij
      have hnd := Q.weights_nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have heq' : (edgeWeights (2 * k - 2) Q.L)[i.1]'(by simp [edgeWeights_len]; exact a1) =
          (edgeWeights (2 * k - 2) Q.L)[j.1]'(by simp [edgeWeights_len]; exact a2) := by
        rw [edgeWeights_getElem (2 * k - 2) Q.L i.1 a1 Q.len,
            edgeWeights_getElem (2 * k - 2) Q.L j.1 a2 Q.len]; exact hij
      exact Fin.ext (Fin.mk.inj (hnd (a₁ := ⟨i.1, by simp [edgeWeights, a1]⟩) (a₂ := ⟨j.1, by simp [edgeWeights, a2]⟩) heq'))
    · simp only [dif_pos a1, dif_neg a2] at hij
      have hq : ew (Q.L[i.1]'(by have := Q.len; omega)) (Q.L[i.1 + 1]'(by have := Q.len; omega)) ≤ 2 * k - 2 :=
        (Q.weights_mem i.1 a1).2
      omega
    · simp only [dif_neg a1, dif_pos a2] at hij
      have hq : ew (Q.L[j.1]'(by have := Q.len; omega)) (Q.L[j.1 + 1]'(by have := Q.len; omega)) ≤ 2 * k - 2 :=
        (Q.weights_mem j.1 a2).2
      omega
    · exact Fin.ext (by omega)
  have hL_ew_bounds : ∀ w ∈ edgeWeights (2 * k - 1) L_body, 1 ≤ w ∧ w ≤ 2 * k - 1 := by
    intro w hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < 2 * k - 1 := by rw [edgeWeights_len] at hi; exact hi
    rw [hL_ew_get i hi']
    split_ifs with h1
    · have hq := Q.weights_mem i h1; exact ⟨hq.1, le_trans hq.2 (by omega)⟩
    · omega
  refine ⟨⟨P ++ R, 2 * k, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [hP_len, hR_len]; omega
  · rw [List.getElem_append_right (by omega)]
    simp only [hP_len, Nat.sub_self]; simp [R, pazR]
  · rw [List.nodup_append]
    refine ⟨?_, pazR_nodup k hk3, ?_⟩
    · refine List.nodup_reverse.mpr ?_
      rw [List.nodup_append]
      refine ⟨Q.nodup.map_on (fun a ha b hb h => by
          have := Q.mem_le a ha; have := Q.mem_le b hb; omega),
        List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy; rw [List.mem_singleton] at hy; subst hy; rw [hxy] at hx
      simp only [List.mem_map] at hx; rcases hx with ⟨z, hz, hzeq⟩
      have := Q.mem_le z hz; omega
    · intro x hx y hy hxy; rw [hxy] at hx
      have hxb := pazR_mem_bounds k y hk3 hy
      have hxl : y ∈ L_body := List.mem_reverse.mp hx
      simp only [L_body, List.mem_append, List.mem_map, List.mem_singleton] at hxl
      rcases hxl with ⟨z, hz, rfl⟩ | rfl
      · have := Q.mem_le z hz; omega
      · omega
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have hxl : x ∈ L_body := List.mem_reverse.mp hx
      simp only [L_body, List.mem_append, List.mem_map, List.mem_singleton] at hxl
      rcases hxl with ⟨z, hz, rfl⟩ | rfl
      · have := Q.mem_le z hz; omega
      · omega
    · have := pazR_mem_bounds k x hk3 hx; omega
  · intro i hi
    have hpar_a : (2 * k) % 2 = 0 := by omega
    simp only [hpar_a]
    by_cases h1 : i < 2 * k
    · rw [List.getElem_append_left (by omega)]
      have hPr : P[i]'(by omega) = L_body[2 * k - 1 - i]'(by omega) := by
        simp only [P]; rw [List.getElem_reverse]; congr 1; omega
      rw [hPr]
      by_cases h0 : i = 0
      · subst h0
        have hLb : L_body[2 * k - 1]'(by omega) = k - 1 := by
          simp only [L_body]; rw [List.getElem_append_right (by simp [Q.len]; omega)]
          simp [Q.len]
        have h0eq : L_body[2 * k - 1 - 0]'(by omega) = k - 1 := by simpa using hLb
        rw [h0eq]; simp only [Nat.zero_mod, ↓reduceIte]; omega
      · have hLb : L_body[2 * k - 1 - i]'(by omega) =
            3 * k - Q.L[2 * k - 1 - i]'(by have := Q.len; omega) := by
          simp only [L_body]; rw [List.getElem_append_left (by simp [Q.len]; omega), List.getElem_map]
        rw [hLb]
        have hqb := Q.bipartite (2 * k - 1 - i) (by omega)
        have hqle := Q.mem_le (Q.L[2 * k - 1 - i]'(by have := Q.len; omega)) (List.getElem_mem _)
        by_cases hp : i % 2 = 0
        · rw [if_pos hp]; rw [if_neg (by omega)] at hqb; omega
        · rw [if_neg hp]; rw [if_pos (by omega)] at hqb; omega
    · rw [List.getElem_append_right (by omega)]
      have hidx : i - P.length = i - 2 * k := by omega
      simp only [hidx]
      by_cases hp : i % 2 = 0
      · rw [if_pos hp]
        have h := pazR_getElem_even k ((i - 2 * k) / 2) hk3 (by omega)
        simp only [show 2 * ((i - 2 * k) / 2) = i - 2 * k by omega] at h
        rw [h]; split_ifs <;> omega
      · rw [if_neg hp]
        have h := pazR_getElem_odd k ((i - 2 * k) / 2) hk3 (by omega)
        simp only [show 2 * ((i - 2 * k) / 2) + 1 = i - 2 * k by omega] at h
        rw [h]; omega
  · intro i hi
    by_cases h1 : i < 2 * k - 1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have hw : ew (P[i]'(by omega)) (P[i + 1]'(by omega)) ∈ edgeWeights (2 * k - 1) P := by
        have hge := edgeWeights_getElem (2 * k - 1) P i h1 (by omega)
        rw [← hge]; exact List.getElem_mem _
      rw [edgeWeights_reverse (2 * k - 1) L_body (by omega), List.mem_reverse] at hw
      have := hL_ew_bounds _ hw; omega
    · by_cases h2 : i = 2 * k - 1
      · subst i
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hPl : P[2 * k - 1]'(by omega) = 3 * k - (k - 3) := by
          simp only [P]; rw [List.getElem_reverse]
          have hidx : L_body.length - 1 - (2 * k - 1) = 0 := by omega
          simp only [hidx, L_body]
          rw [List.getElem_append_left (by simp [Q.len]), List.getElem_map, Q.head]
        have hR0 : R[2 * k - 1 + 1 - P.length]'(by omega) = 0 := by
          simp only [hP_len, show 2 * k - 1 + 1 - 2 * k = 0 by omega, R, pazR, List.getElem_cons_zero]
        rw [hPl, hR0]; simp only [ew]; omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hw : ew (R[i - 2 * k]'(by omega)) (R[i + 1 - 2 * k]'(by omega)) ∈
            edgeWeights (2 * k) R := by
          have h := edgeWeights_getElem (2 * k) R (i - 2 * k) (by omega) hR_len
          have hadd : i - 2 * k + 1 = i + 1 - 2 * k := by omega
          simp only [hadd] at h
          rw [← h]; exact List.getElem_mem _
        have hrb := pazR_ew_bounds k _ hk3 hw
        have hpeq : i - P.length = i - 2 * k := by rw [hP_len]
        have hpeq2 : i + 1 - P.length = i + 1 - 2 * k := by rw [hP_len]
        simp only [hpeq, hpeq2]
        exact ⟨by omega, by omega⟩
  · have hseam : edgeWeights (2 * k + 2 * k) (P ++ R) =
        edgeWeights (2 * k - 1) P ++ [2 * k + 3] ++ edgeWeights (2 * k) R := by
      have h := edgeWeights_append_seam P R (2 * k - 1) (2 * k) (by omega) hR_len
      have heq_n : 2 * k - 1 + 1 + 2 * k = 2 * k + 2 * k := by omega
      rw [heq_n] at h; rw [h]; congr 1; congr 1
      have hPl : P[2 * k - 1]'(by omega) = 3 * k - (k - 3) := by
        simp only [P]; rw [List.getElem_reverse]
        have hidx : L_body.length - 1 - (2 * k - 1) = 0 := by omega
        simp only [hidx, L_body]
        rw [List.getElem_append_left (by simp [Q.len]), List.getElem_map, Q.head]
      have hR0 : R[0]'(by omega) = 0 := by simp [R, pazR]
      rw [hPl, hR0]; simp only [ew]; congr 1; omega
    rw [hseam, List.nodup_append, List.nodup_append]
    have hP_rev := edgeWeights_reverse (2 * k - 1) L_body (by omega)
    refine ⟨⟨by rw [hP_rev]; exact List.nodup_reverse.mpr hL_ew_nodup, List.nodup_singleton _, ?_⟩,
      pazR_ew_nodup k hk3, ?_⟩
    · intro w hw1 w2 hw2 hww
      rw [List.mem_singleton] at hw2; subst hw2; rw [hww, hP_rev, List.mem_reverse] at hw1
      have := hL_ew_bounds (2 * k + 3) hw1; omega
    · intro w hw1 w2 hw2 hww; rw [hww] at hw1
      have hrb := pazR_ew_bounds k w2 hk3 hw2
      rw [List.mem_append, List.mem_singleton] at hw1
      rcases hw1 with hw1 | hw1
      · rw [hP_rev, List.mem_reverse] at hw1
        have := hL_ew_bounds w2 hw1; omega
      · omega

theorem pathAlphaZeroAt_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b)
    (hne : ¬ (a = 2 ∧ b = 2)) : Nonempty (PathAlphaZeroAtList a b) := by
  by_cases h2k : a = b ∧ a % 2 = 0
  · obtain ⟨heq, hev⟩ := h2k
    have hk : 2 ≤ a / 2 := by omega
    have ha_eq : a = 2 * (a / 2) := by omega
    have hb_eq : b = 2 * (a / 2) := by omega
    rw [ha_eq, hb_eq]; exact pathAlphaZeroAt_2k_2k (a / 2) hk
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    exact ⟨⟨[1, 0, 2], 0, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩⟩
  by_cases h35 : a = 3 ∧ b = 5
  · obtain ⟨rfl, rfl⟩ := h35
    exact ⟨⟨[7, 2, 6, 0, 8, 1, 4, 3, 5], 3, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩⟩
  let n := a + b
  by_cases hdiag : 5 ≤ b ∧ b % 4 = 1 ∧ a / 2 = (b - 1) / 4
  · let lo := a / 2 + 1
    let P := (altLeg a (n - 1)).reverse
    obtain ⟨Q⟩ := alphaPath_exists (b - 2) ((a + 1) / 2) (by omega) (by omega)
    let R := n :: Q.L.map (fun x => lo + x)
    have hP_len : P.length = a + 1 := by simp [P, altLeg_length]
    have hR_len : R.length = b := by simp [R, Q.len]; omega
    refine ⟨⟨P ++ R, (n - 1 + (1 - a % 2)) / 2, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [hP_len, hR_len]; omega
    · rw [List.getElem_append_left (by omega)]; exact altLeg_rev_last a (n - 1)
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (altLeg_nodup a (n - 1) (by omega)), ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, Q.nodup.map (fun x y h => by omega)⟩
        intro hm; simp only [List.mem_map] at hm; rcases hm with ⟨z, hz, hzeq⟩
        have := Q.mem_le z hz; omega
      · intro x hx y hy hxy; rw [hxy] at hx
        have hxa := altLeg_mem_bounds a (n - 1) y (by omega) (List.mem_reverse.mp hx)
        simp only [R, List.mem_cons, List.mem_map] at hy
        rcases hy with rfl | ⟨z, hz, rfl⟩
        · omega
        · have := Q.mem_le z hz; omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := altLeg_mem_bounds a (n - 1) x (by omega) (List.mem_reverse.mp hx); omega
      · simp only [R, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨z, hz, rfl⟩
        · omega
        · have := Q.mem_le z hz; omega
    · intro i hi
      by_cases h1 : i ≤ a
      · rw [List.getElem_append_left (by omega)]
        have hPr : P[i]'(by omega) = (altLeg a (n - 1))[a - i]'(by rw [altLeg_length]; omega) := by
          simp only [P]; rw [List.getElem_reverse (by simp [altLeg_length]; omega)]; congr 1
          rw [altLeg_length]; omega
        rw [hPr]
        by_cases hpi : i % 2 = a % 2
        · rw [if_pos hpi]
          have h := altLeg_getElem_even a (n - 1) ((a - i) / 2) (by omega)
          simp only [show 2 * ((a - i) / 2) = a - i by omega] at h; rw [h]; omega
        · rw [if_neg hpi]
          have h := altLeg_getElem_odd a (n - 1) ((a - i) / 2) (by omega)
          simp only [show 2 * ((a - i) / 2) + 1 = a - i by omega] at h; rw [h]; omega
      · rw [List.getElem_append_right (by omega)]
        by_cases h2 : i = a + 1
        · subst h2
          have hR0 : R[a + 1 - P.length]'(by omega) = n := by
            simp only [hP_len, Nat.sub_self, R, List.getElem_cons_zero]
          rw [hR0, if_neg (by omega)]; omega
        · have hR1 : R[i - P.length]'(by omega) = lo + Q.L[i - (a + 2)]'(by have := Q.len; omega) := by
            have : i - P.length = (i - (a + 2)) + 1 := by omega
            simp only [this, R, List.getElem_cons_succ, List.getElem_map]
          rw [hR1]
          have hqb := Q.bipartite (i - (a + 2)) (by omega)
          by_cases hpi : i % 2 = a % 2
          · rw [if_pos hpi]; rw [if_pos (by omega)] at hqb; omega
          · rw [if_neg hpi]; rw [if_neg (by omega)] at hqb; omega
    · intro i hi
      by_cases h1 : i < a
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have hw : ew (P[i]'(by omega)) (P[i + 1]'(by omega)) ∈ edgeWeights a P := by
          rw [← edgeWeights_getElem a P i h1 hP_len]; exact List.getElem_mem _
        rw [edgeWeights_reverse a (altLeg a (n - 1)) (altLeg_length a (n - 1)), List.mem_reverse] at hw
        have := altLeg_edgeWeights_bounds a (n - 1) _ (by omega) hw; omega
      · by_cases h2 : i = a
        · subst i
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hR0 : R[a + 1 - P.length]'(by omega) = n := by
            simp only [hP_len, Nat.sub_self, R, List.getElem_cons_zero]
          rw [altLeg_rev_last a (n - 1), hR0]; simp only [ew]; omega
        · by_cases h3 : i = a + 1
          · subst i
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hR0 : R[a + 1 - P.length]'(by omega) = n := by
              simp only [hP_len, Nat.sub_self, R, List.getElem_cons_zero]
            have hR1 : R[a + 1 + 1 - P.length]'(by omega) = lo + (a + 1) / 2 := by
              simp only [hP_len, show a + 1 + 1 - (a + 1) = 1 by omega, R,
                List.getElem_cons_succ, List.getElem_map, Q.head]
            rw [hR0, hR1]; simp only [ew]; omega
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hR1 : R[i - P.length]'(by omega) = lo + Q.L[i - (a + 2)]'(by have := Q.len; omega) := by
              have : i - P.length = (i - (a + 2)) + 1 := by omega
              simp only [this, R, List.getElem_cons_succ, List.getElem_map]
            have hR2 : R[i + 1 - P.length]'(by omega) = lo + Q.L[i - (a + 2) + 1]'(by have := Q.len; omega) := by
              have : i + 1 - P.length = (i - (a + 2) + 1) + 1 := by omega
              simp only [this, R, List.getElem_cons_succ, List.getElem_map]
            rw [hR1, hR2, ew_add_left lo]
            have hq := Q.weights_mem (i - (a + 2)) (by omega)
            have hidx : i - (a + 2) + 1 = i + 1 - (a + 2) := by omega
            exact ⟨hq.1, le_trans hq.2 (by omega)⟩
    · have hseam : edgeWeights (a + b) (P ++ R) =
          edgeWeights a P ++ [n] ++ [b - 1] ++ edgeWeights (b - 2) Q.L := by
        have h1 := edgeWeights_append_seam P R a (b - 1) hP_len (by omega)
        have h2 := edgeWeights_append_seam [n] (Q.L.map (fun x => lo + x)) 0 (b - 2) rfl (by simp [Q.len])
        have heq1 : a + 1 + (b - 1) = a + b := by omega
        have heq2 : 0 + 1 + (b - 2) = b - 1 := by omega
        rw [heq1] at h1; rw [heq2] at h2
        rw [h1]
        have hR_ew : edgeWeights (b - 1) R = [b - 1] ++ edgeWeights (b - 2) Q.L := by
          change edgeWeights (b - 1) ([n] ++ Q.L.map (fun x => lo + x)) = _
          rw [h2]
          simp only [edgeWeights, List.range_zero, List.map_nil, List.nil_append,
            List.getElem_cons_zero, List.getElem_map, Q.head, ew]
          congr 1
          · congr 1; omega
          · exact edgeWeights_map_shift lo (b - 2) Q.L Q.len
        rw [hR_ew]
        have hPl : P[a]'(by omega) = 0 := altLeg_rev_last a (n - 1)
        have hR0 : R[0]'(by omega) = n := rfl
        have hzero : ew 0 n = n := by simp only [ew]; omega
        rw [hPl, hR0, hzero]; simp only [List.append_assoc]
      rw [hseam]
      have hP_rev := edgeWeights_reverse a (altLeg a (n - 1)) (altLeg_length a (n - 1))
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨by rw [hP_rev]; exact List.nodup_reverse.mpr (altLeg_edgeWeights_nodup a (n - 1) (by omega)),
        List.nodup_singleton _, ?_⟩, List.nodup_singleton _, ?_⟩, Q.weights_nodup, ?_⟩
      · intro w hw1 w2 hw2 hww; rw [List.mem_singleton] at hw2; subst hw2
        rw [hww, hP_rev, List.mem_reverse] at hw1
        have := altLeg_edgeWeights_bounds a (n - 1) n (by omega) hw1; omega
      · intro w hw1 w2 hw2 hww; rw [List.mem_singleton] at hw2; subst hw2
        rw [hww, List.mem_append, List.mem_singleton] at hw1
        rcases hw1 with hw1 | hw1
        · rw [hP_rev, List.mem_reverse] at hw1
          have := altLeg_edgeWeights_bounds a (n - 1) (b - 1) (by omega) hw1; omega
        · omega
      · intro w hw1 w2 hw2 hww; rw [hww] at hw1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw2
        have hj' : j < b - 2 := by rw [edgeWeights_len] at hj; exact hj
        rw [edgeWeights_getElem (b - 2) Q.L j hj' Q.len] at hw1
        have hqb := Q.weights_mem j hj'; dsimp only at hqb
        rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hw1
        have hql := Q.len
        have hq2 : ew (Q.L[j]'(by omega)) (Q.L[j + 1]'(by omega)) ≤ b - 2 := hqb.2
        rcases hw1 with (hw1 | hw1) | hw1
        · rw [hP_rev, List.mem_reverse] at hw1
          have hab := altLeg_edgeWeights_bounds a (n - 1) _ (by omega) hw1
          have := le_trans hab.1 hq2; omega
        · rw [hw1] at hq2; omega
        · rw [hw1] at hq2; omega
  · let lo := a / 2 + 1
    let P := (altLeg a n).reverse
    have hs_le : a / 2 ≤ (b - 1) / 2 := by omega
    have hne_sub : ¬ ((b - 1) % 4 = 0 ∧ a / 2 = (b - 1) / 4) := by
      rintro ⟨hd, hs⟩
      by_cases hb1 : b = 1
      · omega
      · exact hdiag ⟨by omega, by omega, by omega⟩
    obtain ⟨Q⟩ := (by
      by_cases ha1 : a = 1
      · subst ha1; exact ⟨alphaPath_zero (b - 1)⟩
      · exact alphaPath_exists (b - 1) (a / 2) hs_le hne_sub : Nonempty (AlphaPathList (b - 1) (a / 2)))
    let R := Q.L.map (fun x => lo + (b - 1 - x))
    have hP_len : P.length = a + 1 := by simp [P, altLeg_length]
    have hR_len : R.length = b := by simp [R, Q.len]; omega
    refine ⟨⟨P ++ R, (n - 1 + (1 - a % 2)) / 2, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [hP_len, hR_len]; omega
    · rw [List.getElem_append_left (by omega)]; exact altLeg_rev_last a n
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (altLeg_nodup a n (by omega)),
        Q.nodup.map_on (fun x hx y hy h => by
          have := Q.mem_le x hx; have := Q.mem_le y hy; omega), ?_⟩
      intro x hx y hy hxy; rw [hxy] at hx
      have hxa := altLeg_mem_bounds a n y (by omega) (List.mem_reverse.mp hx)
      simp only [R, List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
      have := Q.mem_le z hz; omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := altLeg_mem_bounds a n x (by omega) (List.mem_reverse.mp hx); omega
      · simp only [R, List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩
        have := Q.mem_le z hz; omega
    · intro i hi
      by_cases h1 : i ≤ a
      · rw [List.getElem_append_left (by omega)]
        have hPr : P[i]'(by omega) = (altLeg a n)[a - i]'(by rw [altLeg_length]; omega) := by
          simp only [P]; rw [List.getElem_reverse (by simp [altLeg_length]; omega)]; congr 1
          rw [altLeg_length]; omega
        rw [hPr]
        by_cases hpi : i % 2 = a % 2
        · rw [if_pos hpi]
          have h := altLeg_getElem_even a n ((a - i) / 2) (by omega)
          simp only [show 2 * ((a - i) / 2) = a - i by omega] at h; rw [h]; omega
        · rw [if_neg hpi]
          have h := altLeg_getElem_odd a n ((a - i) / 2) (by omega)
          simp only [show 2 * ((a - i) / 2) + 1 = a - i by omega] at h; rw [h]; omega
      · rw [List.getElem_append_right (by omega)]
        have hR1 : R[i - P.length]'(by omega) = lo + (b - 1 - Q.L[i - (a + 1)]'(by have := Q.len; omega)) := by
          simp only [hP_len, R, List.getElem_map]
        rw [hR1]
        have hqb := Q.bipartite (i - (a + 1)) (by omega)
        have hqle := Q.mem_le (Q.L[i - (a + 1)]'(by have := Q.len; omega)) (List.getElem_mem _)
        by_cases hpi : i % 2 = a % 2
        · rw [if_pos hpi]; rw [if_neg (by omega)] at hqb; omega
        · rw [if_neg hpi]; rw [if_pos (by omega)] at hqb; omega
    · intro i hi
      by_cases h1 : i < a
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have hw : ew (P[i]'(by omega)) (P[i + 1]'(by omega)) ∈ edgeWeights a P := by
          rw [← edgeWeights_getElem a P i h1 hP_len]; exact List.getElem_mem _
        rw [edgeWeights_reverse a (altLeg a n) (altLeg_length a n), List.mem_reverse] at hw
        have := altLeg_edgeWeights_bounds a n _ (by omega) hw; omega
      · by_cases h2 : i = a
        · subst i
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hR0 : R[a + 1 - P.length]'(by omega) = lo + (b - 1 - a / 2) := by
            simp only [hP_len, Nat.sub_self, R, List.getElem_map, Q.head]
          rw [altLeg_rev_last a n, hR0]; simp only [ew]; omega
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hR1 : R[i - P.length]'(by omega) = lo + (b - 1 - Q.L[i - (a + 1)]'(by have := Q.len; omega)) := by
            simp only [hP_len, R, List.getElem_map]
          have hR2 : R[i + 1 - P.length]'(by omega) = lo + (b - 1 - Q.L[i - (a + 1) + 1]'(by have := Q.len; omega)) := by
            simp only [hP_len, show i + 1 - (a + 1) = i - (a + 1) + 1 by omega, R, List.getElem_map]
          rw [hR1, hR2, ew_add_left lo, ew_sub_sym (b - 1) _ _
            (Q.mem_le _ (List.getElem_mem _)) (Q.mem_le _ (List.getElem_mem _))]
          have hq := Q.weights_mem (i - (a + 1)) (by omega)
          exact ⟨hq.1, le_trans hq.2 (by omega)⟩
    · have hseam : edgeWeights (a + b) (P ++ R) =
          edgeWeights a P ++ [b] ++ edgeWeights (b - 1) Q.L := by
        have h := edgeWeights_append_seam P R a (b - 1) hP_len (by omega)
        have heq_n : a + 1 + (b - 1) = a + b := by omega
        rw [heq_n] at h; rw [h]; congr 1
        · congr 1
          have hPl : P[a]'(by omega) = 0 := altLeg_rev_last a n
          have hR0 : R[0]'(by omega) = lo + (b - 1 - a / 2) := by
            simp only [R, List.getElem_map, Q.head]
          rw [hPl, hR0]; simp only [ew]; congr 1; omega
        · have hReq : R = (Q.L.map (fun x => b - 1 - x)).map (fun x => lo + x) := by
            simp [R, List.map_map, Function.comp_def]
          rw [hReq, edgeWeights_map_shift lo (b - 1) _ (by simp [Q.len]),
              edgeWeights_map_comp (b - 1) Q.L Q.len Q.mem_le]
      rw [hseam, List.nodup_append, List.nodup_append]
      have hP_rev := edgeWeights_reverse a (altLeg a n) (altLeg_length a n)
      refine ⟨⟨by rw [hP_rev]; exact List.nodup_reverse.mpr (altLeg_edgeWeights_nodup a n (by omega)),
        List.nodup_singleton _, ?_⟩, Q.weights_nodup, ?_⟩
      · intro w hw1 w2 hw2 hww; rw [List.mem_singleton] at hw2; rw [hw2] at hww
        rw [hww, hP_rev, List.mem_reverse] at hw1
        have hab := altLeg_edgeWeights_bounds a n b (by omega) hw1
        have hw2eq : w2 = b := by omega
        omega
      · intro w hw1 w2 hw2 hww; rw [hww] at hw1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw2
        have hj' : j < b - 1 := by rw [edgeWeights_len] at hj; exact hj
        rw [edgeWeights_getElem (b - 1) Q.L j hj' Q.len] at hw1
        have hqb := Q.weights_mem j hj'; dsimp only at hqb
        rw [List.mem_append, List.mem_singleton] at hw1
        have hql := Q.len
        have hq2 : ew (Q.L[j]'(by omega)) (Q.L[j + 1]'(by omega)) ≤ b - 1 := hqb.2
        rcases hw1 with hw1 | hw1
        · rw [hP_rev, List.mem_reverse] at hw1
          have hab := altLeg_edgeWeights_bounds a n _ (by omega) hw1
          have := le_trans hab.1 hq2; omega
        · rw [hw1] at hq2; omega

theorem pathAlphaZeroAt_exists (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : ¬ (a = 2 ∧ b = 2)) :
    Nonempty (PathAlphaZeroAtList a b) := by
  by_cases hab : a ≤ b
  · exact pathAlphaZeroAt_le ha hb hab hne
  · obtain ⟨P⟩ := pathAlphaZeroAt_le hb ha (by omega) (by omega)
    exact ⟨pathAlphaZeroAt_rev P⟩

/- ### 5. `S(2, 2, k)` with `f(leaf_k) = 1` (ALL `k ≥ 4`) and `D(2, 2; r; 2, 2)` (ALL `r ≥ 1`) -/

structure S22KList (k : ℕ) where
  hub : ℕ
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  leg : List ℕ
  len : leg.length = k + 1
  head : leg[0]'(by omega) = hub
  last : leg[k]'(by omega) = 1
  nodup : (a2 :: a1 :: b1 :: b2 :: leg).Nodup
  mem_le : ∀ x ∈ (a2 :: a1 :: b1 :: b2 :: leg), x ≤ k + 4
  weights_nodup :
    (ew hub a1 :: ew a1 a2 :: ew hub b1 :: ew b1 b2 :: edgeWeights k leg).Nodup
  weights_mem :
    ∀ w ∈ (ew hub a1 :: ew a1 a2 :: ew hub b1 :: ew b1 b2 :: edgeWeights k leg),
      1 ≤ w ∧ w ≤ k + 4

lemma edgeWeights_cons_map_shift (n hub : ℕ) (hn : 1 ≤ n) (L : List ℕ) (hlen : L.length = n)
    (f : ℕ → ℕ) (h0 : f (L[0]'(by omega)) = hub + 5 ∨ hub = f (L[0]'(by omega)) + 5)
    (hstep : ∀ i (hi : i + 1 < n),
      ew (f (L[i]'(by omega))) (f (L[i + 1]'(by omega))) =
        ew (L[i]'(by omega)) (L[i + 1]'(by omega)) + 5) :
    edgeWeights n (hub :: L.map f) = 5 :: (edgeWeights (n - 1) L).map (· + 5) := by
  have hn1 : 1 ≤ n := by omega
  apply List.ext_getElem
  · simp [edgeWeights]; omega
  · intro i h1 h2
    have hi : i < n := by rw [edgeWeights_len] at h1; exact h1
    rw [edgeWeights_getElem n (hub :: L.map f) i hi (by simp [hlen])]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
      simp only [ew]; rcases h0 with h | h <;> omega
    | succ j =>
      have hj : j < n - 1 := by omega
      simp only [List.getElem_cons_succ, List.getElem_map]
      rw [edgeWeights_getElem (n - 1) L j hj (by omega)]
      exact hstep j (by omega)

theorem s22k_even (t : ℕ) (ht : 2 ≤ t) : Nonempty (S22KList (2 * t)) := by
  obtain ⟨Q⟩ := alphaPath_exists (2 * t - 1) (t - 2) (by omega) (by omega)
  let f : ℕ → ℕ := fun x =>
    let y := 2 * t - 1 - x
    if y < t then y else y + 5
  have hf_inj : ∀ a b, a ≤ 2 * t - 1 → b ≤ 2 * t - 1 → f a = f b → a = b := by
    intro a b ha hb h; simp only [f] at h; split_ifs at h <;> omega
  let leg := (t + 1) :: Q.L.map f
  have hQ_len : Q.L.length = 2 * t := by have := Q.len; omega
  have hnotin : ∀ c, t ≤ c → c ≤ t + 4 → c ∉ Q.L.map f := by
    intro c hc1 hc2 hm; simp only [List.mem_map] at hm; rcases hm with ⟨z, hz, hzeq⟩
    have := Q.mem_le z hz; simp only [f] at hzeq; split_ifs at hzeq <;> omega
  have hleg_ew : edgeWeights (2 * t) leg = 5 :: (edgeWeights (2 * t - 1) Q.L).map (· + 5) :=
    edgeWeights_cons_map_shift (2 * t) (t + 1) (by omega) Q.L hQ_len f
      (Or.inl (by simp only [Q.head, f]; split_ifs <;> omega))
      (fun i hi => by
        have hb1 := Q.bipartite i (by omega)
        have hb2 := Q.bipartite (i + 1) (by omega)
        have hm1 := Q.mem_le (Q.L[i]'(by omega)) (List.getElem_mem _)
        have hm2 := Q.mem_le (Q.L[i + 1]'(by omega)) (List.getElem_mem _)
        by_cases hp : i % 2 = 0
        · rw [if_pos hp] at hb1; rw [if_neg (by omega)] at hb2
          simp only [f, ew]; split_ifs <;> omega
        · rw [if_neg hp] at hb1; rw [if_pos (by omega)] at hb2
          simp only [f, ew]; split_ifs <;> omega)
  have hw_eq : ew (t + 1) (t + 4) = 3 ∧ ew (t + 4) t = 4 ∧ ew (t + 1) (t + 3) = 2 ∧
      ew (t + 3) (t + 2) = 1 := by simp only [ew]; exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨⟨t + 1, t + 4, t, t + 3, t + 2, leg, by simp [leg, hQ_len], rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hstep : leg[2 * t]'(by simp [leg, hQ_len]) = f (Q.L[2 * t - 1]'(by omega)) := by
      have hget : ∀ (xs : List ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < ((t + 1) :: xs).length),
          ((t + 1) :: xs)[k]'hk2 = xs[k - 1]'(by simp at hk2; omega) := by
        intro xs k hk1 hk2; cases k with | zero => omega | succ u => rfl
      rw [hget (Q.L.map f) (2 * t) (by omega) (by simp [hQ_len]), List.getElem_map]
    rw [hstep]
    have hl := Q.last
    have hodd : ¬ (2 * t - 1) % 2 = 0 := by omega
    rw [if_neg hodd] at hl
    rw [hl]; simp only [f]; split_ifs <;> omega
  · have hleg_nd : leg.Nodup := List.nodup_cons.mpr
      ⟨hnotin (t + 1) (by omega) (by omega),
       Q.nodup.map_on (fun a ha b hb h => hf_inj a b (Q.mem_le a ha) (Q.mem_le b hb) h)⟩
    have hmem_leg : ∀ c, t ≤ c → c ≤ t + 4 → c ≠ t + 1 → c ∉ leg := by
      intro c hc1 hc2 hcne hm
      simp only [leg, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hcne rfl
      · exact hnotin c hc1 hc2 hm
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega, by omega, by omega, hmem_leg t (by omega) (by omega) (by omega)⟩,
      ⟨by omega, by omega, hmem_leg (t + 4) (by omega) (by omega) (by omega)⟩,
      ⟨by omega, hmem_leg (t + 3) (by omega) (by omega) (by omega)⟩,
      hmem_leg (t + 2) (by omega) (by omega) (by omega), hleg_nd⟩
  · intro x hx
    simp only [leg, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨z, hz, rfl⟩ <;>
      first | omega | (have := Q.mem_le z hz; simp only [f]; split_ifs <;> omega)
  · rw [hw_eq.1, hw_eq.2.1, hw_eq.2.2.1, hw_eq.2.2.2, hleg_ew]
    have hqw_b : ∀ w ∈ edgeWeights (2 * t - 1) Q.L, 1 ≤ w := by
      intro w hw; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hj' : j < 2 * t - 1 := by rw [edgeWeights_len] at hj; exact hj
      rw [edgeWeights_getElem (2 * t - 1) Q.L j hj' Q.len]
      have hwj := Q.weights_mem j hj'; dsimp only [ew] at hwj; simp only [ew]; omega
    simp only [List.nodup_cons, List.mem_cons, List.mem_map, not_or]
    refine ⟨⟨by omega, by omega, by omega, by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      ⟨by omega, by omega, by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      ⟨by omega, by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      ⟨by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega,
      Q.weights_nodup.map (fun a b h => by omega)⟩
  · intro w hw
    rw [hw_eq.1, hw_eq.2.1, hw_eq.2.2.1, hw_eq.2.2.2, hleg_ew] at hw
    simp only [List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj' : j < 2 * t - 1 := by rw [edgeWeights_len] at hj; exact hj
      rw [edgeWeights_getElem (2 * t - 1) Q.L j hj' Q.len]
      have hwj := Q.weights_mem j hj'; dsimp only [ew] at hwj; simp only [ew]; omega

theorem s22k_odd (t : ℕ) (ht : 2 ≤ t) : Nonempty (S22KList (2 * t + 1)) := by
  by_cases h2 : t = 2
  · subst h2
    exact ⟨⟨9, 2, 7, 0, 8, [9, 3, 6, 4, 5, 1], by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩⟩
  have ht3 : 3 ≤ t := by omega
  obtain ⟨Q⟩ := alphaPath_exists (2 * t) (t - 1) (by omega) (by omega)
  let f : ℕ → ℕ := fun x => if x < t + 1 then x else x + 5
  have hf_inj : ∀ a b, f a = f b → a = b := by
    intro a b h; simp only [f] at h; split_ifs at h <;> omega
  let leg := (t + 4) :: Q.L.map f
  have hQ_len : Q.L.length = 2 * t + 1 := Q.len
  have hnotin : ∀ c, t + 1 ≤ c → c ≤ t + 5 → c ∉ Q.L.map f := by
    intro c hc1 hc2 hm; simp only [List.mem_map] at hm; rcases hm with ⟨z, hz, hzeq⟩
    simp only [f] at hzeq; split_ifs at hzeq <;> omega
  have hleg_ew : edgeWeights (2 * t + 1) leg = 5 :: (edgeWeights (2 * t) Q.L).map (· + 5) :=
    edgeWeights_cons_map_shift (2 * t + 1) (t + 4) (by omega) Q.L hQ_len f
      (Or.inr (by simp only [Q.head, f]; split_ifs <;> omega))
      (fun i hi => by
        have hb1 := Q.bipartite i (by omega)
        have hb2 := Q.bipartite (i + 1) (by omega)
        by_cases hp : i % 2 = 0
        · rw [if_pos hp] at hb1; rw [if_neg (by omega)] at hb2
          simp only [f, ew]; split_ifs <;> omega
        · rw [if_neg hp] at hb1; rw [if_pos (by omega)] at hb2
          simp only [f, ew]; split_ifs <;> omega)
  have hw_eq : ew (t + 4) (t + 1) = 3 ∧ ew (t + 1) (t + 5) = 4 ∧ ew (t + 4) (t + 2) = 2 ∧
      ew (t + 2) (t + 3) = 1 := by simp only [ew]; exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨⟨t + 4, t + 1, t + 5, t + 2, t + 3, leg, by simp [leg, hQ_len], rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hstep : leg[2 * t + 1]'(by simp [leg, hQ_len]) = f (Q.L[2 * t]'(by omega)) := by
      have h1 : leg[2 * t + 1]'(by simp [leg, hQ_len]) = (Q.L.map f)[2 * t]'(by simp [hQ_len]) := rfl
      rw [h1, List.getElem_map]
    rw [hstep]
    have hl := Q.last; simp only [show (2 * t) % 2 = 0 by omega, ↓reduceIte] at hl
    rw [hl]; simp only [f]; split_ifs <;> omega
  · have hleg_nd : leg.Nodup := List.nodup_cons.mpr
      ⟨hnotin (t + 4) (by omega) (by omega), Q.nodup.map hf_inj⟩
    have hmem_leg : ∀ c, t + 1 ≤ c → c ≤ t + 5 → c ≠ t + 4 → c ∉ leg := by
      intro c hc1 hc2 hcne hm
      simp only [leg, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hcne rfl
      · exact hnotin c hc1 hc2 hm
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega, by omega, by omega, hmem_leg (t + 5) (by omega) (by omega) (by omega)⟩,
      ⟨by omega, by omega, hmem_leg (t + 1) (by omega) (by omega) (by omega)⟩,
      ⟨by omega, hmem_leg (t + 2) (by omega) (by omega) (by omega)⟩,
      hmem_leg (t + 3) (by omega) (by omega) (by omega), hleg_nd⟩
  · intro x hx
    simp only [leg, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨z, hz, rfl⟩ <;>
      first | omega | (have := Q.mem_le z hz; simp only [f]; split_ifs <;> omega)
  · rw [hw_eq.1, hw_eq.2.1, hw_eq.2.2.1, hw_eq.2.2.2, hleg_ew]
    have hqw_b : ∀ w ∈ edgeWeights (2 * t) Q.L, 1 ≤ w := by
      intro w hw; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hj' : j < 2 * t := by rw [edgeWeights_len] at hj; exact hj
      rw [edgeWeights_getElem (2 * t) Q.L j hj' Q.len]
      have hwj := Q.weights_mem j hj'; dsimp only [ew] at hwj; simp only [ew]; omega
    simp only [List.nodup_cons, List.mem_cons, List.mem_map, not_or]
    refine ⟨⟨by omega, by omega, by omega, by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      ⟨by omega, by omega, by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      ⟨by omega, by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      ⟨by omega, fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega⟩,
      fun ⟨w, hw, h⟩ => by have := hqw_b w hw; omega,
      Q.weights_nodup.map (fun a b h => by omega)⟩
  · intro w hw
    rw [hw_eq.1, hw_eq.2.1, hw_eq.2.2.1, hw_eq.2.2.2, hleg_ew] at hw
    simp only [List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj' : j < 2 * t := by rw [edgeWeights_len] at hj; exact hj
      rw [edgeWeights_getElem (2 * t) Q.L j hj' Q.len]
      have hwj := Q.weights_mem j hj'; dsimp only [ew] at hwj; simp only [ew]; omega

theorem s22k_exists (k : ℕ) (hk : 4 ≤ k) : Nonempty (S22KList k) := by
  by_cases hp : k % 2 = 0
  · rw [show k = 2 * (k / 2) by omega]; exact s22k_even (k / 2) (by omega)
  · rw [show k = 2 * (k / 2) + 1 by omega]; exact s22k_odd (k / 2) (by omega)

/-- Complete graceful labeling of `D(2, 2; r; 2, 2)` for ALL `r ≥ 1`! -/
structure D22List (r : ℕ) where
  c1 : ℕ
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  c2 : ℕ
  d1 : ℕ
  d2 : ℕ
  e1 : ℕ
  e2 : ℕ
  br : List ℕ
  br_len : br.length = r + 1
  br_head : br[0]'(by omega) = c1
  br_last : br[r]'(by omega) = c2
  nodup : ([a2, a1, b1, b2, d1, d2, e1, e2] ++ br).Nodup
  mem_le : ∀ x ∈ ([a2, a1, b1, b2, d1, d2, e1, e2] ++ br), x ≤ r + 8
  weights_nodup :
    ([ew c1 a1, ew a1 a2, ew c1 b1, ew b1 b2, ew c2 d1, ew d1 d2, ew c2 e1, ew e1 e2] ++
      edgeWeights r br).Nodup
  weights_mem :
    ∀ w ∈ ([ew c1 a1, ew a1 a2, ew c1 b1, ew b1 b2, ew c2 d1, ew d1 d2, ew c2 e1, ew e1 e2] ++
      edgeWeights r br), 1 ≤ w ∧ w ≤ r + 8

theorem d22_exists (r : ℕ) (hr : 1 ≤ r) : Nonempty (D22List r) := by
  by_cases h1 : r = 1
  · subst h1; exact ⟨⟨0, 7, 3, 9, 1, 5, 4, 6, 2, 8, [0, 5],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  by_cases h2 : r = 2
  · subst h2; exact ⟨⟨0, 7, 3, 9, 1, 5, 8, 2, 6, 4, [0, 10, 5],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  by_cases h3 : r = 3
  · subst h3; exact ⟨⟨0, 9, 4, 11, 1, 6, 3, 10, 5, 7, [0, 8, 2, 6],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  by_cases h4 : r = 4
  · subst h4; exact ⟨⟨1, 12, 0, 11, 2, 5, 7, 6, 8, 4, [1, 9, 3, 10, 5],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  by_cases h5 : r = 5
  · subst h5; exact ⟨⟨1, 13, 0, 12, 2, 8, 4, 9, 6, 7, [1, 10, 3, 11, 5, 8],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  by_cases h6 : r = 6
  · subst h6; exact ⟨⟨1, 14, 0, 13, 2, 3, 9, 5, 12, 4, [1, 11, 6, 8, 7, 10, 3],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  by_cases h7 : r = 7
  · subst h7; exact ⟨⟨1, 15, 0, 14, 2, 9, 7, 8, 6, 10, [1, 12, 3, 13, 5, 11, 4, 9],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  have hr8 : 8 ≤ r := by omega
  let k := r - 4
  let m := r + 8
  obtain ⟨S⟩ := s22k_exists k (by omega)
  let tail := (S.leg.map (· + 4)).reverse
  let br := [1, m - 3, 3, m - 2] ++ tail
  have htail_len : tail.length = k + 1 := by simp [tail, S.len]
  have htail_head : tail[0]'(by omega) = 5 := by
    have h0 : tail[0]'(by omega) = (S.leg.map (· + 4))[k]'(by simp [S.len]) := by
      simp only [tail]; rw [List.getElem_reverse (by simp [S.len])]; congr 1; simp [S.len]
    rw [h0, List.getElem_map, S.last]
  have htail_last : tail[k]'(by omega) = S.hub + 4 := by
    have hk0 : tail[k]'(by omega) = (S.leg.map (· + 4))[0]'(by simp [S.len]) := by
      simp only [tail]; rw [List.getElem_reverse (by simp [S.len])]; congr 1; simp [S.len]
    rw [hk0, List.getElem_map, S.head]
  have htail_ew : edgeWeights k tail = (edgeWeights k S.leg).reverse := by
    have h1 := edgeWeights_reverse k (S.leg.map (· + 4)) (by simp [S.len])
    have h2 := edgeWeights_map_shift 4 k S.leg S.len
    rw [show S.leg.map (fun x => 4 + x) = S.leg.map (· + 4) by congr; funext x; omega] at h2
    rw [h1, h2]
  have htail_ew_b : ∀ w ∈ edgeWeights k tail, 1 ≤ w ∧ w ≤ m - 8 := by
    intro w hw; rw [htail_ew, List.mem_reverse] at hw
    have := S.weights_mem w (by simp [hw]); omega
  have hbr_ew : edgeWeights r br = [m - 4, m - 6, m - 5, m - 7] ++ edgeWeights k tail := by
    have hseam := edgeWeights_append_seam [1, m - 3, 3, m - 2] tail 3 k rfl (by omega)
    have heq_n : 3 + 1 + k = r := by omega
    rw [heq_n] at hseam
    change edgeWeights r ([1, m - 3, 3, m - 2] ++ tail) = _
    rw [hseam]
    have hpre : edgeWeights 3 [1, m - 3, 3, m - 2] = [m - 4, m - 6, m - 5] := by
      simp only [edgeWeights, show List.range 3 = [0, 1, 2] by decide, List.map_cons,
        List.map_nil, ew]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi3 : i < 3 := by simpa using h2
      interval_cases i <;> simp <;> omega
    have hmid : ew (([1, m - 3, 3, m - 2] : List ℕ)[3]'(by simp)) (tail[0]'(by omega)) = m - 7 := by
      simp only [htail_head, List.getElem_cons_succ, List.getElem_cons_zero, ew]; omega
    rw [hpre, hmid]; simp
  refine ⟨⟨1, m, 0, m - 1, 2, S.hub + 4, S.a1 + 4, S.a2 + 4, S.b1 + 4, S.b2 + 4, br,
    by simp [br, htail_len]; omega, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [br]; rw [List.getElem_append_right (by simp; omega)]
    simpa [show r - 4 = k by rfl] using htail_last
  · -- nodup via Perm separating exterior {0,1,2,3,m-3,m-2,m-1,m} and interior [4..m-4]
    have hS_nd : ([S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4] ++ tail).Nodup := by
      have hmap : (S.a2 :: S.a1 :: S.b1 :: S.b2 :: S.leg).map (· + 4) =
          [S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4] ++ S.leg.map (· + 4) := by simp
      have hnd1 : ([S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4] ++ S.leg.map (· + 4)).Nodup := by
        rw [← hmap]; exact S.nodup.map (fun a b h => by omega)
      rw [List.nodup_append] at hnd1 ⊢
      exact ⟨hnd1.1, List.nodup_reverse.mpr hnd1.2.1,
        fun x hx y hy => hnd1.2.2 x hx y (List.mem_reverse.mp hy)⟩
    have hS_b : ∀ x ∈ ([S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4] ++ tail), 4 ≤ x ∧ x ≤ m - 4 := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first | (have := S.mem_le S.a2 (by simp); omega)
                | (have := S.mem_le S.a1 (by simp); omega)
                | (have := S.mem_le S.b1 (by simp); omega)
                | (have := S.mem_le S.b2 (by simp); omega)
      · rw [List.mem_reverse, List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩
        have := S.mem_le z (by simp [hz]); omega
    have hperm : ([0, m, m - 1, 2, S.a1 + 4, S.a2 + 4, S.b1 + 4, S.b2 + 4] ++ br).Perm
        ([0, m, m - 1, 2, 1, m - 3, 3, m - 2] ++ ([S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4] ++ tail)) := by
      have hswap : ([S.a1 + 4, S.a2 + 4, S.b1 + 4, S.b2 + 4] : List ℕ).Perm
          [S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4] := List.Perm.swap _ _ _
      have hmid : ([S.a1 + 4, S.a2 + 4, S.b1 + 4, S.b2 + 4] ++ [1, m - 3, 3, m - 2]).Perm
          ([1, m - 3, 3, m - 2] ++ [S.a2 + 4, S.a1 + 4, S.b1 + 4, S.b2 + 4]) :=
        List.perm_append_comm.trans (List.Perm.append_left _ hswap)
      have h1 := ((hmid.append_left [0, m, m - 1, 2]).append_right tail)
      simpa [br, List.append_assoc] using h1
    refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, hS_nd, ?_⟩)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by simp⟩⟩
    · intro x hx y hy hxy; rw [hxy] at hx
      have := hS_b y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro x hx
    simp only [br, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | hx <;>
      first | omega
            | (have := S.mem_le S.a1 (by simp); omega)
            | (have := S.mem_le S.a2 (by simp); omega)
            | (have := S.mem_le S.b1 (by simp); omega)
            | (have := S.mem_le S.b2 (by simp); omega)
            | (rw [List.mem_reverse, List.mem_map] at hx; rcases hx with ⟨z, hz, rfl⟩
               have := S.mem_le z (by simp [hz]); omega)
  · have hew_eq : ew 1 m = m - 1 ∧ ew m 0 = m ∧ ew 1 (m - 1) = m - 2 ∧ ew (m - 1) 2 = m - 3 ∧
        ew (S.hub + 4) (S.a1 + 4) = ew S.hub S.a1 ∧ ew (S.a1 + 4) (S.a2 + 4) = ew S.a1 S.a2 ∧
        ew (S.hub + 4) (S.b1 + 4) = ew S.hub S.b1 ∧ ew (S.b1 + 4) (S.b2 + 4) = ew S.b1 S.b2 := by
      simp only [ew]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [hew_eq.1, hew_eq.2.1, hew_eq.2.2.1, hew_eq.2.2.2.1, hew_eq.2.2.2.2.1, hew_eq.2.2.2.2.2.1,
        hew_eq.2.2.2.2.2.2.1, hew_eq.2.2.2.2.2.2.2, hbr_ew]
    have hlow_nd : ([ew S.hub S.a1, ew S.a1 S.a2, ew S.hub S.b1, ew S.b1 S.b2] ++ edgeWeights k tail).Nodup := by
      have hperm_S : ([ew S.hub S.a1, ew S.a1 S.a2, ew S.hub S.b1, ew S.b1 S.b2] ++ edgeWeights k tail).Perm
          (ew S.hub S.a1 :: ew S.a1 S.a2 :: ew S.hub S.b1 :: ew S.b1 S.b2 :: edgeWeights k S.leg) := by
        rw [htail_ew]
        exact List.Perm.append_left _ (List.reverse_perm _)
      exact hperm_S.nodup_iff.mpr S.weights_nodup
    have hperm : ([m - 1, m, m - 2, m - 3, ew S.hub S.a1, ew S.a1 S.a2, ew S.hub S.b1, ew S.b1 S.b2] ++
        ([m - 4, m - 6, m - 5, m - 7] ++ edgeWeights k tail)).Perm
        ([m - 1, m, m - 2, m - 3, m - 4, m - 6, m - 5, m - 7] ++
         ([ew S.hub S.a1, ew S.a1 S.a2, ew S.hub S.b1, ew S.b1 S.b2] ++ edgeWeights k tail)) := by
      have hmid : ([ew S.hub S.a1, ew S.a1 S.a2, ew S.hub S.b1, ew S.b1 S.b2] ++ [m - 4, m - 6, m - 5, m - 7]).Perm
          ([m - 4, m - 6, m - 5, m - 7] ++ [ew S.hub S.a1, ew S.a1 S.a2, ew S.hub S.b1, ew S.b1 S.b2]) :=
        List.perm_append_comm
      have h1 := ((hmid.append_left [m - 1, m, m - 2, m - 3]).append_right (edgeWeights k tail))
      simpa [List.append_assoc] using h1
    refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, hlow_nd, ?_⟩)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by simp⟩⟩
    · intro x hx y hy hxy; rw [hxy] at hx
      have hyb : y ≤ m - 8 := by
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl <;>
            first | (have := S.weights_mem (ew S.hub S.a1) (by simp); omega)
                  | (have := S.weights_mem (ew S.a1 S.a2) (by simp); omega)
                  | (have := S.weights_mem (ew S.hub S.b1) (by simp); omega)
                  | (have := S.weights_mem (ew S.b1 S.b2) (by simp); omega)
        · exact (htail_ew_b y hy).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro w hw
    rw [hbr_ew] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | hw <;>
      first | (simp only [ew]; omega)
            | (have := S.weights_mem (ew S.hub S.a1) (by simp); simp only [ew] at this ⊢; omega)
            | (have := S.weights_mem (ew S.a1 S.a2) (by simp); simp only [ew] at this ⊢; omega)
            | (have := S.weights_mem (ew S.hub S.b1) (by simp); simp only [ew] at this ⊢; omega)
            | (have := S.weights_mem (ew S.b1 S.b2) (by simp); simp only [ew] at this ⊢; omega)
            | (have := htail_ew_b w hw; omega)

end GracefulH2Bridge


/-
Canonical H2 Graphs and Gluing (pathGraph, spider3Graph, spider4Graph, doubleSpiderGraph).
Connects `GracefulH2Bridge`, `GracefulH2Kit`, and `GracefulH2Glue` to prove that every
3-spider, 4-spider, and double-3-spider admits a graceful labeling.
-/

open SimpleGraph
open scoped Classical

namespace GracefulH2Main

open GracefulH2AlphaPaths GracefulH2Bridge GracefulH2Kit GracefulH2Glue

/-- `alpha_flip`: preserves `IsAlphaGraceful` and turns `f u = 0` into `g u = α`. -/
lemma graceful_of_alpha_glue_zero {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (T₁ : SimpleGraph V₁) [DecidableRel T₁.Adj]
    (T₂ : SimpleGraph V₂) [DecidableRel T₂.Adj]
    (u : V₁) (v : V₂) {f₁ : V₁ → ℕ} {α₁ : ℕ} {f₂ : V₂ → ℕ}
    (hm_pos : 1 ≤ T₁.edgeFinset.card)
    (hf₁ : GracefulH2Glue.IsAlphaGraceful T₁ f₁ α₁) (hu : f₁ u = 0)
    (hf₂ : GracefulH2Glue.IsGraceful T₂ f₂) (hv : f₂ v = 0) :
    ∃ g : GlueVert V₁ V₂ v → ℕ, GracefulH2Glue.IsGraceful (glueGraph T₁ T₂ u v) g := by
  have hα_le : α₁ ≤ T₁.edgeFinset.card := by
    have hmem : ∀ x, f₁ x ≤ T₁.edgeFinset.card := hf₁.1.2.1
    have himg : Finset.Icc 1 T₁.edgeFinset.card ⊆ T₁.edgeFinset.image (GracefulH2Glue.edgeWeight f₁) :=
      hf₁.1.2.2.symm.subset
    have hm : T₁.edgeFinset.card ∈ Finset.Icc 1 T₁.edgeFinset.card :=
      Finset.mem_Icc.mpr ⟨hm_pos, le_refl _⟩
    rcases Finset.mem_image.mp (himg hm) with ⟨e, he, _⟩
    induction e using Sym2.ind with
    | h x y =>
      have hxy : T₁.Adj x y := mem_edgeFinset.mp he
      have hx := hmem x; have hy := hmem y
      rcases hf₁.2 x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hcomp := GracefulH2Kit.alpha_complement hf₁ hα_le
  have hcomp_u : (if f₁ u ≤ α₁ then α₁ - f₁ u else α₁ + 1 + T₁.edgeFinset.card - f₁ u) = α₁ := by
    simp [hu]
  obtain ⟨g, hg, _, _, _⟩ := GracefulH2Glue.graceful_of_alpha_glue T₁ T₂ u v hcomp hcomp_u hf₂ hv
  exact ⟨g, hg⟩

/-- Universal finset shortcut: if `edgeWeight f` maps `T.edgeFinset` injectively into `Icc 1 m`,
then its image equals `Icc 1 m`. -/
lemma isGraceful_of_injOn {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ)
    (hinj : Function.Injective f)
    (hle : ∀ v, f v ≤ T.edgeFinset.card)
    (hwb : ∀ e ∈ T.edgeFinset,
      1 ≤ GracefulH2Glue.edgeWeight f e ∧ GracefulH2Glue.edgeWeight f e ≤ T.edgeFinset.card)
    (hwinj : Set.InjOn (GracefulH2Glue.edgeWeight f) (T.edgeFinset : Set (Sym2 V))) :
    GracefulH2Glue.IsGraceful T f := by
  refine ⟨hinj, hle, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨e, he, rfl⟩
    exact Finset.mem_Icc.mpr (hwb e he)
  · rw [Finset.card_image_of_injOn hwinj, Nat.card_Icc]
    omega

/- ### Canonical path graph `pathGraph n` on `Fin (n + 1)` -/

def pathGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

def pathEdge (n : ℕ) (i : Fin n) : Sym2 (Fin (n + 1)) :=
  s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

lemma pathEdge_injective (n : ℕ) : Function.Injective (pathEdge n) := by
  intro i j h
  simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at h
  exact Fin.ext (by omega)

lemma pathGraph_edgeFinset (n : ℕ) :
    (pathGraph n).edgeFinset = Finset.univ.image (pathEdge n) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_edgeFinset, mem_edgeSet]
    simp only [pathGraph, Finset.mem_image, Finset.mem_univ, true_and,
      pathEdge, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · exact ⟨⟨u.1, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨v.1, by omega⟩, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨i, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · left; omega
      · right; omega

lemma pathGraph_card_edges (n : ℕ) : (pathGraph n).edgeFinset.card = n := by
  rw [pathGraph_edgeFinset, Finset.card_image_of_injective _ (pathEdge_injective n),
    Finset.card_univ, Fintype.card_fin]

lemma pathGraph_graceful_of_zeroAt {a b : ℕ} (P : PathZeroAtList a b) :
    let f : Fin (a + b + 1) → ℕ := fun i => P.L[i.1]'(by rw [P.len]; exact i.2)
    GracefulH2Glue.IsGraceful (pathGraph (a + b)) f ∧ f ⟨a, by omega⟩ = 0 := by
  intro f
  have hcard := pathGraph_card_edges (a + b)
  refine ⟨isGraceful_of_injOn (pathGraph (a + b)) f ?_ ?_ ?_ ?_, P.zero_at⟩
  · intro i j hij
    have hnd := P.nodup; rw [List.nodup_iff_injective_getElem] at hnd
    have h := hnd (a₁ := ⟨i.1, by rw [P.len]; exact i.2⟩) (a₂ := ⟨j.1, by rw [P.len]; exact j.2⟩) hij
    exact Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)
  · intro i; rw [hcard]; exact P.mem_le _ (List.getElem_mem _)
  · intro e he; rw [hcard]; rw [pathGraph_edgeFinset] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp only [pathEdge, GracefulH2Glue.edgeWeight_mk, f]
    exact P.weights_mem i.1 i.2
  · intro e₁ he₁ e₂ he₂ hw
    rw [Finset.mem_coe, pathGraph_edgeFinset] at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
    simp only [pathEdge, GracefulH2Glue.edgeWeight_mk, f] at hw
    have hnd := P.weights_nodup; rw [List.nodup_iff_injective_getElem] at hnd
    have h1 : (edgeWeights (a + b) P.L)[i.1]'(by rw [edgeWeights_len]; exact i.2) =
        (edgeWeights (a + b) P.L)[j.1]'(by rw [edgeWeights_len]; exact j.2) := by
      rw [edgeWeights_getElem (a + b) P.L i.1 i.2 P.len,
          edgeWeights_getElem (a + b) P.L j.1 j.2 P.len]
      exact hw
    have h := hnd (a₁ := ⟨i.1, by rw [edgeWeights_len]; exact i.2⟩)
      (a₂ := ⟨j.1, by rw [edgeWeights_len]; exact j.2⟩) h1
    rw [show i = j from Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)]

lemma pathGraph_alpha_of_zeroAt {a b : ℕ} (P : PathAlphaZeroAtList a b) :
    let f : Fin (a + b + 1) → ℕ := fun i => P.L[i.1]'(by rw [P.len]; exact i.2)
    GracefulH2Glue.IsAlphaGraceful (pathGraph (a + b)) f P.α ∧ f ⟨a, by omega⟩ = 0 := by
  intro f
  have hcard := pathGraph_card_edges (a + b)
  refine ⟨⟨isGraceful_of_injOn (pathGraph (a + b)) f ?_ ?_ ?_ ?_, ?_⟩, P.zero_at⟩
  · intro i j hij
    have hnd := P.nodup; rw [List.nodup_iff_injective_getElem] at hnd
    have h := hnd (a₁ := ⟨i.1, by rw [P.len]; exact i.2⟩) (a₂ := ⟨j.1, by rw [P.len]; exact j.2⟩) hij
    exact Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)
  · intro i; rw [hcard]; exact P.mem_le _ (List.getElem_mem _)
  · intro e he; rw [hcard]; rw [pathGraph_edgeFinset] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp only [pathEdge, GracefulH2Glue.edgeWeight_mk, f]
    exact P.weights_mem i.1 i.2
  · intro e₁ he₁ e₂ he₂ hw
    rw [Finset.mem_coe, pathGraph_edgeFinset] at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
    simp only [pathEdge, GracefulH2Glue.edgeWeight_mk, f] at hw
    have hnd := P.weights_nodup; rw [List.nodup_iff_injective_getElem] at hnd
    have h1 : (edgeWeights (a + b) P.L)[i.1]'(by rw [edgeWeights_len]; exact i.2) =
        (edgeWeights (a + b) P.L)[j.1]'(by rw [edgeWeights_len]; exact j.2) := by
      rw [edgeWeights_getElem (a + b) P.L i.1 i.2 P.len,
          edgeWeights_getElem (a + b) P.L j.1 j.2 P.len]
      exact hw
    have h := hnd (a₁ := ⟨i.1, by rw [edgeWeights_len]; exact i.2⟩)
      (a₂ := ⟨j.1, by rw [edgeWeights_len]; exact j.2⟩) h1
    rw [show i = j from Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)]
  · intro u v huv
    have hbu := P.bipartite u.1 u.2
    have hbv := P.bipartite v.1 v.2
    simp only [f]
    rcases huv with h | h <;>
    by_cases hp : u.1 % 2 = a % 2
    · left; rw [if_pos hp] at hbu; rw [if_neg (by omega)] at hbv; exact ⟨hbu, hbv⟩
    · right; rw [if_neg hp] at hbu; rw [if_pos (by omega)] at hbv; exact ⟨hbv, hbu⟩
    · left; rw [if_pos hp] at hbu; rw [if_neg (by omega)] at hbv; exact ⟨hbu, hbv⟩
    · right; rw [if_neg hp] at hbu; rw [if_pos (by omega)] at hbv; exact ⟨hbv, hbu⟩

/- ### Bridge between `GracefulH2Kit.IsGraceful` and `GracefulH2Glue.IsGraceful` -/

private lemma isGraceful_glue_to_kit_inst {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {inst1 inst2 : DecidableRel T.Adj} {f : V → ℕ}
    (hf : @GracefulH2Glue.IsGraceful V _ _ T inst1 f) :
    @GracefulH2Kit.IsGraceful V _ _ T inst2 f := by
  have heq : inst1 = inst2 := Subsingleton.elim _ _
  subst heq
  exact ⟨hf.1, hf.2.1, hf.2.2⟩

private lemma isGraceful_kit_to_glue_inst {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {inst1 inst2 : DecidableRel T.Adj} {f : V → ℕ}
    (hf : @GracefulH2Kit.IsGraceful V _ _ T inst1 f) :
    @GracefulH2Glue.IsGraceful V _ _ T inst2 f := by
  have heq : inst1 = inst2 := Subsingleton.elim _ _
  subst heq
  exact ⟨hf.1, hf.2.1, hf.2.2⟩

/- ### Attaching `pathGraph r` to any 0-root using `GracefulH2Kit.graceful_attach_path` -/

private abbrev gpZ0 (r : ℕ) : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩

private def gpMkR (V : Type) (r : ℕ) (i : Fin r) : GlueVert V (Fin (r + 1)) (gpZ0 r) :=
  Sum.inr ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, fun h => Nat.succ_ne_zero i.1 (congrArg Fin.val h)⟩

private def gpRest (V : Type) (r : ℕ) : List (GlueVert V (Fin (r + 1)) (gpZ0 r)) :=
  (List.finRange r).map (gpMkR V r)

private lemma gpRest_len (V : Type) (r : ℕ) : (gpRest V r).length = r := by
  rw [gpRest, List.length_map, List.length_finRange]

private lemma gpMkR_inj (V : Type) (r : ℕ) : Function.Injective (gpMkR V r) := by
  intro a b h
  have := congrArg (fun x => match x with | Sum.inr y => y.1.1 | Sum.inl _ => 0) h
  exact Fin.ext (by dsimp only [gpMkR] at this; omega)

private lemma gpMem_rest_iff (V : Type) (r : ℕ) (x : GlueVert V (Fin (r + 1)) (gpZ0 r)) :
    x ∈ gpRest V r ↔ ∃ i : Fin r, x = gpMkR V r i := by
  simp only [gpRest, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

private lemma gpInl_not_rest (V : Type) (r : ℕ) (v : V) :
    (Sum.inl v : GlueVert V (Fin (r + 1)) (gpZ0 r)) ∉ gpRest V r := by
  intro hv; rcases (gpMem_rest_iff V r _).mp hv with ⟨i, hi⟩; exact nomatch hi

private lemma gpInr_mem_rest (V : Type) (r : ℕ) (y : {y : Fin (r + 1) // y ≠ gpZ0 r}) :
    (Sum.inr y : GlueVert V (Fin (r + 1)) (gpZ0 r)) ∈ gpRest V r := by
  rcases y with ⟨⟨y, hy⟩, hy0⟩
  have hy1 : 1 ≤ y := by have : y ≠ 0 := fun h => hy0 (Fin.ext h); omega
  refine (gpMem_rest_iff V r _).mpr ⟨⟨y - 1, by omega⟩, ?_⟩
  dsimp only [gpMkR]; apply congrArg Sum.inr; apply Subtype.ext; apply Fin.ext; dsimp only; omega

private lemma gpRest_get (V : Type) (r : ℕ) (j : ℕ) (hj : j < (gpRest V r).length) :
    (gpRest V r)[j]'hj = gpMkR V r ⟨j, by rw [gpRest_len] at hj; exact hj⟩ := by
  simp only [gpRest, List.getElem_map, List.getElem_finRange]; rfl

private lemma gpChain {V : Type} [DecidableEq V] (T : SimpleGraph V) (u : V) (r : ℕ) :
    (Sum.inl u :: gpRest V r).IsChain (glueGraph T (pathGraph r) u (gpZ0 r)).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < r := by rw [List.length_cons, gpRest_len] at hi; omega
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, gpRest, List.getElem_map,
      List.getElem_finRange]
    exact ⟨rfl, Or.inl rfl⟩
  | succ j =>
    simp only [List.getElem_cons_succ, gpRest, List.getElem_map, List.getElem_finRange]
    exact Or.inl rfl

private lemma gpAdj {V : Type} [DecidableEq V] (T : SimpleGraph V) (u : V) (r : ℕ)
    (i : ℕ) (hi : i < (gpRest V r).length) (x : GlueVert V (Fin (r + 1)) (gpZ0 r)) :
    (glueGraph T (pathGraph r) u (gpZ0 r)).Adj ((gpRest V r)[i]'hi) x ↔
      (if i = 0 then x = Sum.inl u else x = (gpRest V r)[i - 1]'(by omega)) ∨
      (∃ h' : i + 1 < (gpRest V r).length, x = (gpRest V r)[i + 1]'h') := by
  have hi' : i < r := by rw [gpRest_len] at hi; exact hi
  rw [gpRest_get V r i hi]
  cases x with
  | inl v =>
    constructor
    · rintro ⟨rfl, h⟩
      dsimp only [gpMkR, pathGraph, gpZ0] at h
      left; simp [show i = 0 by omega]
    · rintro (hprev | ⟨h', hnext⟩)
      · by_cases hi0 : i = 0
        · simp only [if_pos hi0, Sum.inl.injEq] at hprev; subst hprev
          exact ⟨rfl, Or.inr (by dsimp only [gpMkR, gpZ0]; omega)⟩
        · rw [if_neg hi0, gpRest_get V r (i - 1) (by omega)] at hprev; simp [gpMkR] at hprev
      · rw [gpRest_get V r (i + 1) h'] at hnext; simp [gpMkR] at hnext
  | inr y =>
    rcases y with ⟨⟨y, hy⟩, hy0⟩
    constructor
    · intro h
      change (i + 1) + 1 = y ∨ y + 1 = i + 1 at h
      rcases h with h | h
      · have hy_eq : y = i + 2 := by omega
        have hilt : i + 1 < r := by omega
        right; refine ⟨by rw [gpRest_len]; exact hilt, ?_⟩
        rw [gpRest_get V r (i + 1) (by rw [gpRest_len]; exact hilt)]
        apply congrArg Sum.inr; apply Subtype.ext; apply Fin.ext; dsimp only [gpMkR]; omega
      · have hy_eq : y = i := by omega
        have hne0 : i ≠ 0 := by intro hi0; apply hy0; apply Fin.ext; dsimp only [gpZ0]; omega
        left; rw [if_neg hne0, gpRest_get V r (i - 1) (by omega)]
        apply congrArg Sum.inr; apply Subtype.ext; apply Fin.ext; dsimp only [gpMkR]; omega
    · rintro (hprev | ⟨h', hnext⟩)
      · by_cases hi0 : i = 0
        · rw [if_pos hi0] at hprev; exact nomatch hprev
        · rw [if_neg hi0, gpRest_get V r (i - 1) (by omega)] at hprev
          have hval := congrArg (fun x => match x with | Sum.inr z => z.1.1 | Sum.inl _ => 0) hprev
          dsimp only [gpMkR] at hval; right; dsimp only [gpMkR]; omega
      · rw [gpRest_get V r (i + 1) h'] at hnext
        have hval := congrArg (fun x => match x with | Sum.inr z => z.1.1 | Sum.inl _ => 0) hnext
        dsimp only [gpMkR] at hval; left; dsimp only [gpMkR]; omega

private def gpSubIso {V : Type} [DecidableEq V] (T : SimpleGraph V) (u : V) (r : ℕ) :
    (glueGraph T (pathGraph r) u (gpZ0 r)).induce {v | v ∉ gpRest V r} ≃g T where
  toFun x :=
    match hx : x.1 with
    | Sum.inl v => v
    | Sum.inr y => absurd (gpInr_mem_rest V r y) (hx ▸ x.2)
  invFun v := ⟨Sum.inl v, gpInl_not_rest V r v⟩
  left_inv := by
    rintro ⟨x, hx⟩; cases x with
    | inl _ => rfl
    | inr y => exact absurd (gpInr_mem_rest V r y) hx
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | inl _ =>
      cases b with
      | inl _ => rfl
      | inr yb => exact absurd (gpInr_mem_rest V r yb) hb
    | inr ya => exact absurd (gpInr_mem_rest V r ya) ha

private lemma gpLast_eq (V : Type) (u : V) (r : ℕ) :
    (Sum.inl u :: gpRest V r).getLast (List.cons_ne_nil _ _) =
      embedRight u (gpZ0 r) ⟨r, Nat.lt_succ_self r⟩ := by
  cases r with
  | zero => simp [gpRest, embedRight, gpZ0]
  | succ r' =>
    have hlen : (gpRest V (r' + 1)).length = r' + 1 := gpRest_len V (r' + 1)
    have hne : gpRest V (r' + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [List.getLast_cons hne, List.getLast_eq_getElem, gpRest_get V (r' + 1) _ (by omega)]
    have hnr : (⟨r' + 1, Nat.lt_succ_self (r' + 1)⟩ : Fin (r' + 2)) ≠ gpZ0 (r' + 1) := by
      intro h; have := congrArg Fin.val h; dsimp only [gpZ0] at this; omega
    dsimp only [embedRight]; rw [dif_neg hnr]
    exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only [gpMkR]; omega)))

private lemma gp_attach_with_iso {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (T : SimpleGraph V) [DecidableRel T.Adj] (u : V)
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (r : ℕ) (r0 : W) (rest : List W)
    (hlen : rest.length = r)
    (hnd : (r0 :: rest).Nodup)
    (hch : (r0 :: rest).IsChain G.Adj)
    (hadj : ∀ (i : ℕ) (hi : i < rest.length), ∀ x : W, G.Adj rest[i] x ↔
      (if i = 0 then x = r0 else x = rest[i - 1]) ∨
      (∃ h' : i + 1 < rest.length, x = rest[i + 1]))
    (eSub : G.induce {v | v ∉ rest} ≃g T)
    (hr0 : eSub ⟨r0, (List.nodup_cons.mp hnd).1⟩ = u)
    {f : V → ℕ} (hf : GracefulH2Glue.IsGraceful T f) (hfu : f u = 0) :
    ∃ g : W → ℕ, GracefulH2Glue.IsGraceful G g ∧
      g ((r0 :: rest).getLast (List.cons_ne_nil r0 rest)) = 0 := by
  have hbase : ∃ f' : {v : W // v ∉ rest} → ℕ,
      GracefulH2Kit.IsGraceful (G.induce {v | v ∉ rest}) f' ∧
      f' ⟨r0, (List.nodup_cons.mp hnd).1⟩ = 0 :=
    ⟨f ∘ eSub, GracefulH2Kit.graceful_of_iso eSub (isGraceful_glue_to_kit_inst hf),
      by change f (eSub ⟨r0, _⟩) = 0; rw [hr0, hfu]⟩
  obtain ⟨g, hg, hglast⟩ := GracefulH2Kit.graceful_attach_path r G r0 rest hlen hnd hch hadj hbase
  exact ⟨g, isGraceful_kit_to_glue_inst hg, hglast⟩

theorem graceful_glue_path_zero {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (u : V) (r : ℕ)
    {f : V → ℕ} (hf : GracefulH2Glue.IsGraceful T f) (hfu : f u = 0) :
    let G := glueGraph T (pathGraph r) u (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1))
    ∃ g : GlueVert V (Fin (r + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) → ℕ,
      GracefulH2Glue.IsGraceful G g ∧
      g (embedRight u (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ⟨r, Nat.lt_succ_self r⟩) = 0 := by
  have hnd : (Sum.inl u :: gpRest V r).Nodup :=
    List.nodup_cons.mpr ⟨gpInl_not_rest V r u, (List.nodup_finRange r).map (gpMkR_inj V r)⟩
  obtain ⟨g, hg, hglast⟩ := gp_attach_with_iso T u
    (glueGraph T (pathGraph r) u (gpZ0 r)) r (Sum.inl u) (gpRest V r)
    (gpRest_len V r) hnd (gpChain T u r) (gpAdj T u r) (gpSubIso T u r) rfl hf hfu
  rw [gpLast_eq V u r] at hglast
  exact ⟨g, hg, hglast⟩

/- ### Canonical `spider3`, `spider4`, `doubleSpider` — ALL graceful! -/

abbrev spider3Graph (a b c : ℕ) :
    SimpleGraph (GlueVert (Fin (a + b + 1)) (Fin (c + 1)) ⟨0, by omega⟩) :=
  glueGraph (pathGraph (a + b)) (pathGraph c) ⟨a, by omega⟩ ⟨0, by omega⟩

theorem spider3_graceful (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ g, GracefulH2Glue.IsGraceful (spider3Graph a b c) g ∧
      g (embedRight (⟨a, by omega⟩ : Fin (a + b + 1)) (⟨0, by omega⟩ : Fin (c + 1)) ⟨c, by omega⟩) = 0 := by
  obtain ⟨P⟩ := pathZeroAt_exists a b ha hb
  obtain ⟨hf, hfu⟩ := pathGraph_graceful_of_zeroAt P
  exact graceful_glue_path_zero (pathGraph (a + b)) ⟨a, by omega⟩ c hf hfu

abbrev spider4Graph (a b c d : ℕ) :
    SimpleGraph (GlueVert (Fin (a + b + 1)) (Fin (c + d + 1)) ⟨c, by omega⟩) :=
  glueGraph (pathGraph (a + b)) (pathGraph (c + d)) ⟨a, by omega⟩ ⟨c, by omega⟩

/-- Helper: `ew` symmetry. -/
private lemma ew_comm (a b : ℕ) : ew a b = ew b a := by
  simp only [ew]
  show ((a : ℤ) - b).natAbs = ((b : ℤ) - a).natAbs
  rw [← Int.natAbs_neg, neg_sub]

/-- Helper: `edgeWeight` on `Sym2.mk` equals `ew`. -/
private lemma edgeWeight_eq_ew {V : Type*} (f : V → ℕ) (u v : V) :
    GracefulH2Glue.edgeWeight f s(u, v) = ew (f u) (f v) := rfl

/-- Explicit graceful labeling of `S(2, 2, 2, 2)`: `[1,4,0,7,6]` and `[3,5,0,8,2]`. -/
theorem spider4_2222_graceful : ∃ g, GracefulH2Glue.IsGraceful (spider4Graph 2 2 2 2) g := by
  let V := GlueVert (Fin 5) (Fin 5) ⟨2, by omega⟩
  let G := spider4Graph 2 2 2 2
  let g : V → ℕ := fun
    | Sum.inl ⟨0, _⟩ => 1
    | Sum.inl ⟨1, _⟩ => 4
    | Sum.inl ⟨2, _⟩ => 0
    | Sum.inl ⟨3, _⟩ => 7
    | Sum.inl ⟨4, _⟩ => 6
    | Sum.inr ⟨⟨0, _⟩, _⟩ => 3
    | Sum.inr ⟨⟨1, _⟩, _⟩ => 5
    | Sum.inr ⟨⟨3, _⟩, _⟩ => 8
    | Sum.inr ⟨⟨4, _⟩, _⟩ => 2
    | Sum.inr ⟨⟨2, _⟩, h⟩ => absurd rfl h
  let p1 : Fin 5 → V := Sum.inl
  let p2 : Fin 5 → V := fun i =>
    if h : i = ⟨2, by omega⟩ then Sum.inl ⟨2, by omega⟩ else Sum.inr ⟨i, h⟩
  let edgeAt : Fin 8 → Sym2 V := fun
    | ⟨0, _⟩ => s(p1 ⟨0, by omega⟩, p1 ⟨1, by omega⟩)
    | ⟨1, _⟩ => s(p1 ⟨1, by omega⟩, p1 ⟨2, by omega⟩)
    | ⟨2, _⟩ => s(p1 ⟨2, by omega⟩, p1 ⟨3, by omega⟩)
    | ⟨3, _⟩ => s(p1 ⟨3, by omega⟩, p1 ⟨4, by omega⟩)
    | ⟨4, _⟩ => s(p2 ⟨0, by omega⟩, p2 ⟨1, by omega⟩)
    | ⟨5, _⟩ => s(p2 ⟨1, by omega⟩, p2 ⟨2, by omega⟩)
    | ⟨6, _⟩ => s(p2 ⟨2, by omega⟩, p2 ⟨3, by omega⟩)
    | ⟨7, _⟩ => s(p2 ⟨3, by omega⟩, p2 ⟨4, by omega⟩)
  let wlist : List ℕ := [3, 4, 7, 1, 2, 5, 8, 6]
  have hw_eq : ∀ i : Fin 8, GracefulH2Glue.edgeWeight g (edgeAt i) = wlist[i.1]'(by simp [wlist]) := by
    intro ⟨i, hi⟩
    interval_cases i <;> simp [edgeAt, wlist, edgeWeight_eq_ew, p1, p2, g, ew]
  have hmem : ∀ i : Fin 8, edgeAt i ∈ G.edgeFinset := by
    intro ⟨i, hi⟩
    interval_cases i
    · exact mem_edgeFinset.mpr (Or.inl rfl)
    · exact mem_edgeFinset.mpr (Or.inl rfl)
    · exact mem_edgeFinset.mpr (Or.inl rfl)
    · exact mem_edgeFinset.mpr (Or.inl rfl)
    · exact mem_edgeFinset.mpr (Or.inl rfl)
    · exact mem_edgeFinset.mpr ⟨rfl, Or.inl rfl⟩
    · exact mem_edgeFinset.mpr ⟨rfl, Or.inl rfl⟩
    · exact mem_edgeFinset.mpr (Or.inl rfl)
  have hE : G.edgeFinset = Finset.univ.image edgeAt := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hxy
        rw [mem_edgeFinset, mem_edgeSet] at hxy
        rcases x with ⟨x, hx⟩ | ⟨⟨x, hx⟩, hxn⟩ <;>
        rcases y with ⟨y, hy⟩ | ⟨⟨y, hy⟩, hyn⟩
        · dsimp only [G, spider4Graph, glueGraph, pathGraph] at hxy
          interval_cases x <;> interval_cases y <;> try omega
          · exact ⟨⟨0, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨0, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨1, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨1, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨2, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨2, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨3, by omega⟩, by simp [edgeAt, p1]⟩
          · exact ⟨⟨3, by omega⟩, by simp [edgeAt, p1]⟩
        · dsimp only [G, spider4Graph, glueGraph, pathGraph] at hxy
          rcases hxy with ⟨hx2, hyadj⟩
          have hx' : x = 2 := congrArg Fin.val hx2
          subst hx'
          interval_cases y <;> try omega
          · exact ⟨⟨5, by omega⟩, by simp [edgeAt, p1, p2]⟩
          · exact ⟨⟨6, by omega⟩, by simp [edgeAt, p1, p2]⟩
        · dsimp only [G, spider4Graph, glueGraph, pathGraph] at hxy
          rcases hxy with ⟨hy2, hxadj⟩
          have hy' : y = 2 := congrArg Fin.val hy2
          subst hy'
          interval_cases x <;> try omega
          · exact ⟨⟨5, by omega⟩, by simp [edgeAt, p1, p2]⟩
          · exact ⟨⟨6, by omega⟩, by simp [edgeAt, p1, p2]⟩
        · dsimp only [G, spider4Graph, glueGraph, pathGraph] at hxy
          interval_cases x <;> interval_cases y <;> try omega
          · exact ⟨⟨4, by omega⟩, by simp [edgeAt, p2]⟩
          · exact ⟨⟨4, by omega⟩, by simp [edgeAt, p2]⟩
          · exact ⟨⟨7, by omega⟩, by simp [edgeAt, p2]⟩
          · exact ⟨⟨7, by omega⟩, by simp [edgeAt, p2]⟩
      · rintro ⟨i, hi⟩; exact hi ▸ hmem i
  have hw_nd : wlist.Nodup := by decide
  have hedgeAt_inj : Function.Injective edgeAt := by
    intro i j hij
    have hw := congrArg (GracefulH2Glue.edgeWeight g) hij
    rw [hw_eq i, hw_eq j] at hw
    rw [List.nodup_iff_injective_getElem] at hw_nd
    have h := hw_nd (a₁ := ⟨i.1, by simp [wlist]⟩) (a₂ := ⟨j.1, by simp [wlist]⟩) hw
    exact Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)
  have hcard : G.edgeFinset.card = 8 := by
    rw [hE, Finset.card_image_of_injective _ hedgeAt_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨g, isGraceful_of_injOn G g ?_ ?_ ?_ ?_⟩
  · intro x y hxy
    rcases x with ⟨x, hx⟩ | ⟨⟨x, hx⟩, hxn⟩ <;> rcases y with ⟨y, hy⟩ | ⟨⟨y, hy⟩, hyn⟩ <;>
    · interval_cases x <;> interval_cases y <;>
      first | rfl | (exact absurd rfl hxn) | (exact absurd rfl hyn) | (simp [g] at hxy)
  · intro x; rw [hcard]
    rcases x with ⟨x, hx⟩ | ⟨⟨x, hx⟩, hxn⟩ <;>
    · interval_cases x <;> first | (exact absurd rfl hxn) | (simp [g])
  · intro e he; rw [hcard]; rw [hE] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [hw_eq i]
    have hm : wlist[i.1]'(by simp [wlist]) ∈ wlist := List.getElem_mem _
    exact (by decide : ∀ w ∈ wlist, 1 ≤ w ∧ w ≤ 8) _ hm
  · intro e₁ he₁ e₂ he₂ hw
    rw [Finset.mem_coe, hE] at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
    rw [hw_eq i, hw_eq j] at hw
    rw [List.nodup_iff_injective_getElem] at hw_nd
    have h := hw_nd (a₁ := ⟨i.1, by simp [wlist]⟩) (a₂ := ⟨j.1, by simp [wlist]⟩) hw
    rw [show i = j from Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)]

theorem spider4_graceful (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∃ g, GracefulH2Glue.IsGraceful (spider4Graph a b c d) g := by
  by_cases h1 : ¬ (a = 2 ∧ b = 2)
  · obtain ⟨P1⟩ := pathAlphaZeroAt_exists a b ha hb h1
    obtain ⟨P2⟩ := pathZeroAt_exists c d hc hd
    obtain ⟨hf1, hu1⟩ := pathGraph_alpha_of_zeroAt P1
    obtain ⟨hf2, hu2⟩ := pathGraph_graceful_of_zeroAt P2
    exact graceful_of_alpha_glue_zero _ _ _ _ (by rw [pathGraph_card_edges]; omega) hf1 hu1 hf2 hu2
  by_cases h2 : ¬ (c = 2 ∧ d = 2)
  · obtain ⟨P1⟩ := pathAlphaZeroAt_exists c d hc hd h2
    obtain ⟨P2⟩ := pathZeroAt_exists a b ha hb
    obtain ⟨hf1, hu1⟩ := pathGraph_alpha_of_zeroAt P1
    obtain ⟨hf2, hu2⟩ := pathGraph_graceful_of_zeroAt P2
    obtain ⟨g, hg⟩ := graceful_of_alpha_glue_zero _ _ _ _
      (by rw [pathGraph_card_edges]; omega) hf1 hu1 hf2 hu2
    let sw : spider4Graph a b c d ≃g spider4Graph c d a b :=
      { toFun := fun
          | Sum.inl x => embedRight ⟨c, by omega⟩ ⟨a, by omega⟩ x
          | Sum.inr y => Sum.inl y.1
        invFun := fun
          | Sum.inl y => embedRight ⟨a, by omega⟩ ⟨c, by omega⟩ y
          | Sum.inr x => Sum.inl x.1
        left_inv := fun
          | Sum.inl x => by
            by_cases hx : x = ⟨a, by omega⟩
            · subst hx; simp [embedRight]
            · simp [embedRight, hx]
          | Sum.inr y => by simp [embedRight, y.2]
        right_inv := fun
          | Sum.inl y => by
            by_cases hy : y = ⟨c, by omega⟩
            · subst hy; simp [embedRight]
            · simp [embedRight, hy]
          | Sum.inr x => by simp [embedRight, x.2]
        map_rel_iff' := by
          intro x y
          cases x with
          | inl x1 =>
            cases y with
            | inl x2 =>
              simp only [spider4Graph, glueGraph, embedRight]
              by_cases h1x : x1 = ⟨a, by omega⟩ <;> by_cases h2x : x2 = ⟨a, by omega⟩ <;>
                simp_all
            | inr y2 =>
              simp only [spider4Graph, glueGraph, embedRight]
              by_cases h1x : x1 = ⟨a, by omega⟩
              · subst h1x; simp
              · simp [h1x]; intro h; exact absurd h y2.2
          | inr y1 =>
            cases y with
            | inl x2 =>
              simp only [spider4Graph, glueGraph, embedRight]
              by_cases h2x : x2 = ⟨a, by omega⟩
              · subst h2x; simp
              · simp [h2x]; intro h; exact absurd h y1.2
            | inr y2 => rfl }
    exact ⟨g ∘ sw, GracefulH2Kit.graceful_of_iso sw hg⟩
  · have ⟨ha2, hb2⟩ : a = 2 ∧ b = 2 := by tauto
    have ⟨hc2, hd2⟩ : c = 2 ∧ d = 2 := by tauto
    subst ha2; subst hb2; subst hc2; subst hd2
    exact spider4_2222_graceful

/-- Canonical double-spider graph `D(a, b; r; c, d)` formed by gluing `pathGraph (a+b)` at `a`
onto the `r`-leaf of `spider3Graph c d r`. -/
abbrev doubleSpiderGraph (a b r c d : ℕ) :
    SimpleGraph
      (GlueVert (Fin (a + b + 1)) (GlueVert (Fin (c + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩)
        (embedRight (⟨c, by omega⟩ : Fin (c + d + 1)) (⟨0, by omega⟩ : Fin (r + 1)) ⟨r, by omega⟩)) :=
  glueGraph (pathGraph (a + b)) (spider3Graph c d r) ⟨a, by omega⟩
    (embedRight (⟨c, by omega⟩ : Fin (c + d + 1)) (⟨0, by omega⟩ : Fin (r + 1)) ⟨r, by omega⟩)

/-- Helpers for `doubleSpider_22_22_graceful` (factored to keep elaboration tiny and fast). -/
private abbrev d22Leaf (r : ℕ) : GlueVert (Fin 5) (Fin (r + 1)) ⟨0, Nat.zero_lt_succ r⟩ :=
  embedRight (⟨2, by omega⟩ : Fin 5) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ⟨r, Nat.lt_succ_self r⟩

private abbrev d22V (r : ℕ) : Type :=
  GlueVert (Fin 5) (GlueVert (Fin 5) (Fin (r + 1)) ⟨0, Nat.zero_lt_succ r⟩) (d22Leaf r)

private lemma d22Leaf_eq (r : ℕ) (hr : 1 ≤ r) :
    d22Leaf r = Sum.inr ⟨⟨r, Nat.lt_succ_self r⟩, by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩ := by
  dsimp only [d22Leaf, embedRight]
  exact dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)

private lemma d22Bounds (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : k < r + 1)
    (h0 : (⟨k, hk⟩ : Fin (r + 1)) ≠ ⟨0, Nat.zero_lt_succ r⟩)
    (hnr : (Sum.inr ⟨⟨k, hk⟩, h0⟩ : GlueVert (Fin 5) (Fin (r + 1)) ⟨0, Nat.zero_lt_succ r⟩) ≠ d22Leaf r) :
    1 ≤ k ∧ k < r := by
  have hp : 1 ≤ k := by have : k ≠ 0 := fun h => h0 (Fin.ext h); omega
  have hl : k < r := by
    by_contra h; apply hnr; rw [d22Leaf_eq r hr]
    apply congrArg Sum.inr; apply Subtype.ext; apply Fin.ext; dsimp only; omega
  exact ⟨hp, hl⟩

private def d22P1 (r : ℕ) : Fin 5 → d22V r := Sum.inl

private def d22P2 (r : ℕ) (hr : 1 ≤ r) : Fin 5 → d22V r :=
  fun i => Sum.inr ⟨Sum.inl i, by rw [d22Leaf_eq r hr]; simp⟩

private def d22BrV (r : ℕ) (hr : 1 ≤ r) : Fin (r + 1) → d22V r := fun i =>
  if h0 : i.1 = 0 then d22P2 r hr ⟨2, by omega⟩
  else if hr' : i.1 = r then d22P1 r ⟨2, by omega⟩
  else Sum.inr ⟨Sum.inr ⟨i, fun h => h0 (congrArg Fin.val h)⟩, by
    rw [d22Leaf_eq r hr]; intro h
    have h1 := congrArg (fun t : {y : Fin (r + 1) // y ≠ ⟨0, Nat.zero_lt_succ r⟩} => t.1.1) (Sum.inr.inj h)
    exact hr' h1⟩

private def d22EdgeAt (r : ℕ) (hr : 1 ≤ r) : Fin (r + 8) → Sym2 (d22V r) := fun i =>
  match i.1 with
  | 0 => s(d22P1 r ⟨2, by omega⟩, d22P1 r ⟨1, by omega⟩)
  | 1 => s(d22P1 r ⟨1, by omega⟩, d22P1 r ⟨0, by omega⟩)
  | 2 => s(d22P1 r ⟨2, by omega⟩, d22P1 r ⟨3, by omega⟩)
  | 3 => s(d22P1 r ⟨3, by omega⟩, d22P1 r ⟨4, by omega⟩)
  | 4 => s(d22P2 r hr ⟨2, by omega⟩, d22P2 r hr ⟨1, by omega⟩)
  | 5 => s(d22P2 r hr ⟨1, by omega⟩, d22P2 r hr ⟨0, by omega⟩)
  | 6 => s(d22P2 r hr ⟨2, by omega⟩, d22P2 r hr ⟨3, by omega⟩)
  | 7 => s(d22P2 r hr ⟨3, by omega⟩, d22P2 r hr ⟨4, by omega⟩)
  | k + 8 => s(d22BrV r hr ⟨r - (k + 1), by omega⟩, d22BrV r hr ⟨r - k, by omega⟩)

private lemma d22EdgeAt_mem (r : ℕ) (hr : 1 ≤ r) (i : Fin (r + 8)) :
    d22EdgeAt r hr i ∈ (doubleSpiderGraph 2 2 r 2 2).edgeFinset := by
  have hleaf_eq := d22Leaf_eq r hr
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact mem_edgeFinset.mpr (Or.inr rfl)
  | 1 => exact mem_edgeFinset.mpr (Or.inr rfl)
  | 2 => exact mem_edgeFinset.mpr (Or.inl rfl)
  | 3 => exact mem_edgeFinset.mpr (Or.inl rfl)
  | 4 => exact mem_edgeFinset.mpr (Or.inr rfl)
  | 5 => exact mem_edgeFinset.mpr (Or.inr rfl)
  | 6 => exact mem_edgeFinset.mpr (Or.inl rfl)
  | 7 => exact mem_edgeFinset.mpr (Or.inl rfl)
  | k + 8 =>
    have hk : k < r := by omega
    apply mem_edgeFinset.mpr
    change (doubleSpiderGraph 2 2 r 2 2).Adj
      (d22BrV r hr ⟨r - (k + 1), by omega⟩) (d22BrV r hr ⟨r - k, by omega⟩)
    have hsub_ne_r : r - (k + 1) ≠ r := by omega
    have hsub2_ne_0 : r - k ≠ 0 := by omega
    by_cases h0 : r - (k + 1) = 0
    · by_cases hkr : r - k = r
      · dsimp only [d22BrV]; rw [dif_pos h0, dif_neg hsub2_ne_0, dif_pos hkr]
        refine ⟨rfl, ?_⟩
        show (spider3Graph 2 2 r).Adj (Sum.inl ⟨2, by omega⟩) (d22Leaf r)
        rw [hleaf_eq]; exact ⟨rfl, Or.inl (by dsimp only; omega)⟩
      · dsimp only [d22BrV]; rw [dif_pos h0, dif_neg hsub2_ne_0, dif_neg hkr]
        exact ⟨rfl, Or.inl (by dsimp only; omega)⟩
    · by_cases hkr : r - k = r
      · dsimp only [d22BrV]; rw [dif_neg h0, dif_neg hsub_ne_r, dif_neg hsub2_ne_0, dif_pos hkr]
        refine ⟨rfl, ?_⟩
        show (spider3Graph 2 2 r).Adj (Sum.inr ⟨⟨r - (k + 1), by omega⟩, _⟩) (d22Leaf r)
        rw [hleaf_eq]; exact Or.inl (by dsimp only; omega)
      · dsimp only [d22BrV]; rw [dif_neg h0, dif_neg hsub_ne_r, dif_neg hsub2_ne_0, dif_neg hkr]
        exact Or.inl (by dsimp only; omega)

private lemma d22Edges_subset (r : ℕ) (hr : 1 ≤ r) (x y : d22V r)
    (hxy : (doubleSpiderGraph 2 2 r 2 2).Adj x y) :
    ∃ i : Fin (r + 8), d22EdgeAt r hr i = s(x, y) := by
  have hleaf_eq := d22Leaf_eq r hr
  rcases x with ⟨x, hx⟩ | ⟨⟨x, hx⟩ | ⟨⟨x, hx⟩, hx0⟩, hxne⟩ <;>
  rcases y with ⟨y, hy⟩ | ⟨⟨y, hy⟩ | ⟨⟨y, hy⟩, hy0⟩, hyne⟩
  · dsimp only [doubleSpiderGraph, glueGraph, pathGraph] at hxy
    interval_cases x <;> interval_cases y <;> try omega
    · exact ⟨⟨1, by omega⟩, Sym2.eq_swap⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨0, by omega⟩, Sym2.eq_swap⟩
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, Sym2.eq_swap⟩
    · exact ⟨⟨3, by omega⟩, rfl⟩
    · exact ⟨⟨3, by omega⟩, Sym2.eq_swap⟩
  · dsimp only [doubleSpiderGraph, glueGraph] at hxy
    rcases hxy with ⟨hx2, hy_adj⟩
    change (spider3Graph 2 2 r).Adj (d22Leaf r) (Sum.inl ⟨y, hy⟩) at hy_adj
    rw [hleaf_eq] at hy_adj
    dsimp only [spider3Graph, glueGraph, pathGraph] at hy_adj
    have hx' : x = 2 := congrArg Fin.val hx2
    have hy' : y = 2 := congrArg Fin.val hy_adj.1
    have hr1 : r = 1 := by rcases hy_adj.2 with h | h <;> omega
    subst hx'; subst hy'; subst hr1
    exact ⟨⟨8, by omega⟩, by simp [d22EdgeAt, d22BrV, d22P1, d22P2]⟩
  · dsimp only [doubleSpiderGraph, glueGraph] at hxy
    rcases hxy with ⟨hx2, hy_adj⟩
    change (spider3Graph 2 2 r).Adj (d22Leaf r) (Sum.inr ⟨⟨y, hy⟩, hy0⟩) at hy_adj
    rw [hleaf_eq] at hy_adj
    dsimp only [spider3Graph, glueGraph, pathGraph] at hy_adj
    have hx' : x = 2 := congrArg Fin.val hx2
    have ⟨hy1, hy2⟩ := d22Bounds r hr y hy hy0 hyne
    have hy_val : y = r - 1 := by rcases hy_adj with h | h <;> omega
    subst hx'
    refine ⟨⟨8, by omega⟩, ?_⟩
    dsimp only [d22EdgeAt]
    have hbr_r : d22BrV r hr ⟨r - 0, by omega⟩ = d22P1 r ⟨2, by omega⟩ := by
      dsimp only [d22BrV]; rw [dif_neg (show r - 0 ≠ 0 by omega), dif_pos (show r - 0 = r by omega)]
    rw [hbr_r]
    dsimp only [d22BrV]
    rw [dif_neg (show r - 1 ≠ 0 by omega), dif_neg (show r - 1 ≠ r by omega), Sym2.eq_iff]
    right
    exact ⟨congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext hy_val.symm)))), rfl⟩
  · dsimp only [doubleSpiderGraph, glueGraph] at hxy
    rcases hxy with ⟨hy2, hx_adj⟩
    change (spider3Graph 2 2 r).Adj (Sum.inl ⟨x, hx⟩) (d22Leaf r) at hx_adj
    rw [hleaf_eq] at hx_adj
    dsimp only [spider3Graph, glueGraph, pathGraph] at hx_adj
    have hy' : y = 2 := congrArg Fin.val hy2
    have hx' : x = 2 := congrArg Fin.val hx_adj.1
    have hr1 : r = 1 := by rcases hx_adj.2 with h | h <;> omega
    subst hx'; subst hy'; subst hr1
    exact ⟨⟨8, by omega⟩, by simp [d22EdgeAt, d22BrV, d22P1, d22P2]⟩
  · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, pathGraph] at hxy
    interval_cases x <;> interval_cases y <;> try omega
    · exact ⟨⟨5, by omega⟩, Sym2.eq_swap⟩
    · exact ⟨⟨5, by omega⟩, rfl⟩
    · exact ⟨⟨4, by omega⟩, Sym2.eq_swap⟩
    · exact ⟨⟨4, by omega⟩, rfl⟩
    · exact ⟨⟨6, by omega⟩, rfl⟩
    · exact ⟨⟨6, by omega⟩, Sym2.eq_swap⟩
    · exact ⟨⟨7, by omega⟩, rfl⟩
    · exact ⟨⟨7, by omega⟩, Sym2.eq_swap⟩
  · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, pathGraph] at hxy
    rcases hxy with ⟨hx2, hy_adj⟩
    have hx' : x = 2 := congrArg Fin.val hx2
    have ⟨hy1, hy2⟩ := d22Bounds r hr y hy hy0 hyne
    have hy_eq1 : y = 1 := by rcases hy_adj with h | h <;> omega
    subst hx'
    refine ⟨⟨r - 1 + 8, by omega⟩, ?_⟩
    dsimp only [d22EdgeAt, d22BrV]
    rw [dif_pos (show r - (r - 1 + 1) = 0 by omega),
        dif_neg (show r - (r - 1) ≠ 0 by omega), dif_neg (show r - (r - 1) ≠ r by omega),
        Sym2.eq_iff]
    left
    exact ⟨rfl, congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega)))))⟩
  · dsimp only [doubleSpiderGraph, glueGraph] at hxy
    rcases hxy with ⟨hy2, hx_adj⟩
    change (spider3Graph 2 2 r).Adj (Sum.inr ⟨⟨x, hx⟩, hx0⟩) (d22Leaf r) at hx_adj
    rw [hleaf_eq] at hx_adj
    dsimp only [spider3Graph, glueGraph, pathGraph] at hx_adj
    have hy' : y = 2 := congrArg Fin.val hy2
    have ⟨hx1, hx2⟩ := d22Bounds r hr x hx hx0 hxne
    have hx_val : x = r - 1 := by rcases hx_adj with h | h <;> omega
    subst hy'
    refine ⟨⟨8, by omega⟩, ?_⟩
    dsimp only [d22EdgeAt]
    have hbr_r : d22BrV r hr ⟨r - 0, by omega⟩ = d22P1 r ⟨2, by omega⟩ := by
      dsimp only [d22BrV]; rw [dif_neg (show r - 0 ≠ 0 by omega), dif_pos (show r - 0 = r by omega)]
    rw [hbr_r]
    dsimp only [d22BrV]
    rw [dif_neg (show r - 1 ≠ 0 by omega), dif_neg (show r - 1 ≠ r by omega), Sym2.eq_iff]
    left
    exact ⟨congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext hx_val.symm)))), rfl⟩
  · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, pathGraph] at hxy
    rcases hxy with ⟨hy2, hx_adj⟩
    have hy' : y = 2 := congrArg Fin.val hy2
    have ⟨hx1, hx2⟩ := d22Bounds r hr x hx hx0 hxne
    have hx_eq1 : x = 1 := by rcases hx_adj with h | h <;> omega
    subst hy'
    refine ⟨⟨r - 1 + 8, by omega⟩, ?_⟩
    dsimp only [d22EdgeAt, d22BrV]
    rw [dif_pos (show r - (r - 1 + 1) = 0 by omega),
        dif_neg (show r - (r - 1) ≠ 0 by omega), dif_neg (show r - (r - 1) ≠ r by omega),
        Sym2.eq_iff]
    right
    exact ⟨rfl, congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega)))))⟩
  · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, pathGraph] at hxy
    have ⟨hx1, hx2⟩ := d22Bounds r hr x hx hx0 hxne
    have ⟨hy1, hy2⟩ := d22Bounds r hr y hy hy0 hyne
    rcases hxy with h | h
    · refine ⟨⟨(r - y) + 8, by omega⟩, ?_⟩
      dsimp only [d22EdgeAt, d22BrV]
      rw [dif_neg (show r - (r - y + 1) ≠ 0 by omega), dif_neg (show r - (r - y + 1) ≠ r by omega),
          dif_neg (show r - (r - y) ≠ 0 by omega), dif_neg (show r - (r - y) ≠ r by omega),
          Sym2.eq_iff]
      left
      exact ⟨congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega))))),
             congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega)))))⟩
    · refine ⟨⟨(r - x) + 8, by omega⟩, ?_⟩
      dsimp only [d22EdgeAt, d22BrV]
      rw [dif_neg (show r - (r - x + 1) ≠ 0 by omega), dif_neg (show r - (r - x + 1) ≠ r by omega),
          dif_neg (show r - (r - x) ≠ 0 by omega), dif_neg (show r - (r - x) ≠ r by omega),
          Sym2.eq_iff]
      right
      exact ⟨congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega))))),
             congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega)))))⟩

private lemma d22Edges_eq (r : ℕ) (hr : 1 ≤ r) :
    (doubleSpiderGraph 2 2 r 2 2).edgeFinset = Finset.univ.image (d22EdgeAt r hr) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hxy => d22Edges_subset r hr x y (mem_edgeFinset.mp hxy),
           fun ⟨i, hi⟩ => hi ▸ d22EdgeAt_mem r hr i⟩

/-- Helper: build `doubleSpiderGraph 2 2 r 2 2` graceful labeling directly from `D22List r`. -/
theorem doubleSpider_22_22_graceful (r : ℕ) (hr : 1 ≤ r) :
    ∃ g, GracefulH2Glue.IsGraceful (doubleSpiderGraph 2 2 r 2 2) g := by
  obtain ⟨D⟩ := d22_exists r hr
  let g : d22V r → ℕ := fun
    | Sum.inl ⟨0, _⟩ => D.a2
    | Sum.inl ⟨1, _⟩ => D.a1
    | Sum.inl ⟨2, _⟩ => D.c1
    | Sum.inl ⟨3, _⟩ => D.b1
    | Sum.inl ⟨4, _⟩ => D.b2
    | Sum.inr ⟨Sum.inl ⟨0, _⟩, _⟩ => D.d2
    | Sum.inr ⟨Sum.inl ⟨1, _⟩, _⟩ => D.d1
    | Sum.inr ⟨Sum.inl ⟨2, _⟩, _⟩ => D.c2
    | Sum.inr ⟨Sum.inl ⟨3, _⟩, _⟩ => D.e1
    | Sum.inr ⟨Sum.inl ⟨4, _⟩, _⟩ => D.e2
    | Sum.inr ⟨Sum.inr ⟨⟨k, hk⟩, _⟩, _⟩ => D.br[r - k]'(by rw [D.br_len]; omega)
  have hg_brV : ∀ (i : Fin (r + 1)), g (d22BrV r hr i) = D.br[r - i.1]'(by rw [D.br_len]; omega) := by
    intro ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0; dsimp only [d22BrV]; rw [dif_pos rfl]; exact D.br_last.symm
    · by_cases hrr : i = r
      · subst hrr; dsimp only [d22BrV]; rw [dif_neg h0, dif_pos rfl]; simp only [Nat.sub_self]; exact D.br_head.symm
      · dsimp only [d22BrV]; rw [dif_neg h0, dif_neg hrr]
  let verts : List ℕ := [D.a2, D.a1, D.b1, D.b2, D.d1, D.d2, D.e1, D.e2] ++ D.br
  have hverts_len : verts.length = r + 9 := by simp [verts, D.br_len]
  let vidx : d22V r → Fin (r + 9) := fun
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨1, by omega⟩
    | Sum.inl ⟨2, _⟩ => ⟨8, by omega⟩
    | Sum.inl ⟨3, _⟩ => ⟨2, by omega⟩
    | Sum.inl ⟨4, _⟩ => ⟨3, by omega⟩
    | Sum.inr ⟨Sum.inl ⟨0, _⟩, _⟩ => ⟨5, by omega⟩
    | Sum.inr ⟨Sum.inl ⟨1, _⟩, _⟩ => ⟨4, by omega⟩
    | Sum.inr ⟨Sum.inl ⟨2, _⟩, _⟩ => ⟨8 + r, by omega⟩
    | Sum.inr ⟨Sum.inl ⟨3, _⟩, _⟩ => ⟨6, by omega⟩
    | Sum.inr ⟨Sum.inl ⟨4, _⟩, _⟩ => ⟨7, by omega⟩
    | Sum.inr ⟨Sum.inr ⟨⟨k, hk⟩, _⟩, _⟩ => ⟨8 + (r - k), by omega⟩
  have hvidx_inj : Function.Injective vidx := by
    intro x y hxy
    have hval := congrArg Fin.val hxy
    rcases x with ⟨x, hx⟩ | ⟨⟨x, hx⟩ | ⟨⟨x, hx⟩, hx0⟩, hxne⟩ <;>
    rcases y with ⟨y, hy⟩ | ⟨⟨y, hy⟩ | ⟨⟨y, hy⟩, hy0⟩, hyne⟩
    · interval_cases x <;> interval_cases y <;> first | rfl | (simp only [vidx] at hval; omega)
    · interval_cases x <;> interval_cases y <;> (simp only [vidx] at hval; omega)
    · have ⟨hy1, hy2⟩ := d22Bounds r hr y hy hy0 hyne
      interval_cases x <;> (simp only [vidx] at hval; omega)
    · interval_cases x <;> interval_cases y <;> (simp only [vidx] at hval; omega)
    · interval_cases x <;> interval_cases y <;> first | rfl | (simp only [vidx] at hval; omega)
    · have ⟨hy1, hy2⟩ := d22Bounds r hr y hy hy0 hyne
      interval_cases x <;> (simp only [vidx] at hval; omega)
    · have ⟨hx1, hx2⟩ := d22Bounds r hr x hx hx0 hxne
      interval_cases y <;> (simp only [vidx] at hval; omega)
    · have ⟨hx1, hx2⟩ := d22Bounds r hr x hx hx0 hxne
      interval_cases y <;> (simp only [vidx] at hval; omega)
    · have ⟨hx1, hx2⟩ := d22Bounds r hr x hx hx0 hxne
      have ⟨hy1, hy2⟩ := d22Bounds r hr y hy hy0 hyne
      have : x = y := by simp only [vidx] at hval; omega
      subst this; rfl
  have hg_eq_verts : ∀ v : d22V r, g v = verts[(vidx v).1]'(by rw [hverts_len]; exact (vidx v).2) := by
    intro v
    rcases v with ⟨x, hx⟩ | ⟨⟨x, hx⟩ | ⟨⟨x, hx⟩, hx0⟩, hxne⟩
    · interval_cases x <;> simp [g, vidx, verts, D.br_head]
    · interval_cases x
      · rfl
      · rfl
      · simp only [g, vidx, verts]
        rw [List.getElem_append_right (by simp)]
        simpa using D.br_last.symm
      · rfl
      · rfl
    · simp only [g, vidx, verts]
      rw [List.getElem_append_right (by simp)]
      simp
  have hg_inj : Function.Injective g := by
    intro x y hxy
    rw [hg_eq_verts x, hg_eq_verts y] at hxy
    have hnd := D.nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    have h := hnd (a₁ := ⟨(vidx x).1, by rw [hverts_len]; exact (vidx x).2⟩)
      (a₂ := ⟨(vidx y).1, by rw [hverts_len]; exact (vidx y).2⟩) hxy
    exact hvidx_inj (Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this))
  have hg_le : ∀ v : d22V r, g v ≤ r + 8 := by
    intro v; rw [hg_eq_verts v]; exact D.mem_le _ (List.getElem_mem _)
  let wlist : List ℕ :=
    [ew D.c1 D.a1, ew D.a1 D.a2, ew D.c1 D.b1, ew D.b1 D.b2,
     ew D.c2 D.d1, ew D.d1 D.d2, ew D.c2 D.e1, ew D.e1 D.e2] ++ edgeWeights r D.br
  have hwlist_len : wlist.length = r + 8 := by simp [wlist, edgeWeights_len]
  have hweight_edgeAt : ∀ i : Fin (r + 8),
      GracefulH2Glue.edgeWeight g (d22EdgeAt r hr i) = wlist[i.1]'(by rw [hwlist_len]; exact i.2) := by
    intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
    | k + 8 =>
      have hk : k < r := by omega
      simp only [d22EdgeAt, wlist, edgeWeight_eq_ew, hg_brV]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]
      have hidx : k + 8 - 8 = k := by omega
      simp only [hidx]
      rw [edgeWeights_getElem r D.br k hk D.br_len]
      have h1 : r - (r - (k + 1)) = k + 1 := by omega
      have h2 : r - (r - k) = k := by omega
      simp only [h1, h2]
      exact ew_comm _ _
  have hG_edges := d22Edges_eq r hr
  have hedgeAt_inj : Function.Injective (d22EdgeAt r hr) := by
    intro i j hij
    have hw := congrArg (GracefulH2Glue.edgeWeight g) hij
    rw [hweight_edgeAt i, hweight_edgeAt j] at hw
    have hnd := D.weights_nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    have h := hnd (a₁ := ⟨i.1, by rw [hwlist_len]; exact i.2⟩)
      (a₂ := ⟨j.1, by rw [hwlist_len]; exact j.2⟩) hw
    exact Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)
  have hcard : (doubleSpiderGraph 2 2 r 2 2).edgeFinset.card = r + 8 := by
    rw [hG_edges, Finset.card_image_of_injective _ hedgeAt_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨g, isGraceful_of_injOn (doubleSpiderGraph 2 2 r 2 2) g hg_inj (fun v => hcard ▸ hg_le v) ?_ ?_⟩
  · intro e he; rw [hcard]; rw [hG_edges] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [hweight_edgeAt i]; exact D.weights_mem _ (List.getElem_mem _)
  · intro e₁ he₁ e₂ he₂ hw
    rw [Finset.mem_coe, hG_edges] at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
    rw [hweight_edgeAt i, hweight_edgeAt j] at hw
    have hnd := D.weights_nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    have h := hnd (a₁ := ⟨i.1, by rw [hwlist_len]; exact i.2⟩)
      (a₂ := ⟨j.1, by rw [hwlist_len]; exact j.2⟩) hw
    rw [show i = j from Fin.ext (by have := congrArg (fun t : Fin _ => t.val) h; exact this)]

/-- Swap isomorphism `doubleSpiderGraph a b r c d ≃g doubleSpiderGraph c d r a b` (`r ≥ 1`). -/
def doubleSpiderSwapIso (a b r c d : ℕ) (hr : 1 ≤ r) :
    doubleSpiderGraph a b r c d ≃g doubleSpiderGraph c d r a b := by
  have hnr : (⟨r, by omega⟩ : Fin (r + 1)) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hmk_bounds : ∀ (k : Fin (r + 1)) (hk0 : k ≠ ⟨0, by omega⟩) (c0 d0 : ℕ),
      (Sum.inr ⟨k, hk0⟩ : GlueVert (Fin (c0 + d0 + 1)) (Fin (r + 1)) ⟨0, by omega⟩) ≠
        embedRight (⟨c0, by omega⟩ : Fin (c0 + d0 + 1)) (⟨0, by omega⟩ : Fin (r + 1)) ⟨r, by omega⟩ →
      1 ≤ k.1 ∧ k.1 < r := by
    intro ⟨k, hk⟩ hk0 c0 d0 hne
    have hp : 1 ≤ k := by have : k ≠ 0 := fun h => hk0 (Fin.ext h); omega
    have hl : k < r := by
      by_contra h; apply hne
      dsimp only [embedRight]; rw [dif_neg hnr]
      apply congrArg Sum.inr; apply Subtype.ext; exact Fin.ext (by dsimp only; omega)
    exact ⟨hp, hl⟩
  have hrev_ne0 : ∀ (k : ℕ), k < r → (⟨r - k, by omega⟩ : Fin (r + 1)) ≠ ⟨0, by omega⟩ := by
    intro k hk h; have := congrArg Fin.val h; dsimp only at this; omega
  have hrev_nel : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < r) (c0 d0 : ℕ),
      (Sum.inr ⟨⟨r - k, by omega⟩, hrev_ne0 k hk2⟩ :
        GlueVert (Fin (c0 + d0 + 1)) (Fin (r + 1)) ⟨0, by omega⟩) ≠
        embedRight (⟨c0, by omega⟩ : Fin (c0 + d0 + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) := by
    intro k hk1 hk2 c0 d0 h
    dsimp only [embedRight] at h; rw [dif_neg hnr] at h
    have hv := congrArg (fun t : {y : Fin (r + 1) // y ≠ ⟨0, by omega⟩} => t.1.1) (Sum.inr.inj h)
    dsimp only at hv; omega
  let fwd : ∀ (a0 b0 c0 d0 : ℕ),
      GlueVert (Fin (a0 + b0 + 1)) (GlueVert (Fin (c0 + d0 + 1)) (Fin (r + 1)) ⟨0, by omega⟩)
        (embedRight (⟨c0, by omega⟩ : Fin (c0 + d0 + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1))) →
      GlueVert (Fin (c0 + d0 + 1)) (GlueVert (Fin (a0 + b0 + 1)) (Fin (r + 1)) ⟨0, by omega⟩)
        (embedRight (⟨a0, by omega⟩ : Fin (a0 + b0 + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1))) :=
    fun a0 b0 c0 d0 x => match x with
    | Sum.inl i => Sum.inr ⟨Sum.inl i, by dsimp only [embedRight]; rw [dif_neg hnr]; simp⟩
    | Sum.inr ⟨Sum.inl j, _⟩ => Sum.inl j
    | Sum.inr ⟨Sum.inr ⟨k, hk0⟩, hne⟩ =>
      Sum.inr ⟨Sum.inr ⟨⟨r - k.1, by have := hmk_bounds k hk0 c0 d0 hne; omega⟩,
        hrev_ne0 k.1 (hmk_bounds k hk0 c0 d0 hne).2⟩,
        hrev_nel k.1 (hmk_bounds k hk0 c0 d0 hne).1 (hmk_bounds k hk0 c0 d0 hne).2 a0 b0⟩
  have hinv : ∀ (a0 b0 c0 d0 : ℕ) (x : GlueVert (Fin (a0 + b0 + 1)) (GlueVert (Fin (c0 + d0 + 1)) (Fin (r + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1))) (embedRight (⟨c0, by omega⟩ : Fin (c0 + d0 + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)))), fwd c0 d0 a0 b0 (fwd a0 b0 c0 d0 x) = x := by
    intro a0 b0 c0 d0 x
    rcases x with i | ⟨j | ⟨⟨k, hk⟩, hk0⟩, hne⟩
    · rfl
    · rfl
    · have ⟨hk1, hk2⟩ := hmk_bounds ⟨k, hk⟩ hk0 c0 d0 hne
      dsimp only [fwd]
      apply congrArg Sum.inr; apply Subtype.ext; apply congrArg Sum.inr; apply Subtype.ext
      exact Fin.ext (by dsimp only; omega)
  exact
    { toFun := fwd a b c d
      invFun := fwd c d a b
      left_inv := hinv a b c d
      right_inv := hinv c d a b
      map_rel_iff' := by
        intro x y
        rcases x with x | ⟨x | ⟨⟨x, hx⟩, hx0⟩, hxne⟩ <;>
        rcases y with y | ⟨y | ⟨⟨y, hy⟩, hy0⟩, hyne⟩
        · exact Iff.rfl
        · simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, embedRight, dif_neg hnr, pathGraph]
          constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩)
        · have ⟨hy1, hy2⟩ := hmk_bounds ⟨y, hy⟩ hy0 c d hyne
          simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, embedRight, dif_neg hnr, pathGraph]
          constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by dsimp only at h2 ⊢; omega⟩)
        · simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, embedRight, dif_neg hnr, pathGraph]
          constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩)
        · exact Iff.rfl
        · have ⟨hy1, hy2⟩ := hmk_bounds ⟨y, hy⟩ hy0 c d hyne
          simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, embedRight, dif_neg hnr, pathGraph]
          constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by dsimp only at h2 ⊢; omega⟩)
        · have ⟨hx1, hx2⟩ := hmk_bounds ⟨x, hx⟩ hx0 c d hxne
          simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, embedRight, dif_neg hnr, pathGraph]
          constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by dsimp only at h2 ⊢; omega⟩)
        · have ⟨hx1, hx2⟩ := hmk_bounds ⟨x, hx⟩ hx0 c d hxne
          simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, embedRight, dif_neg hnr, pathGraph]
          constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by dsimp only at h2 ⊢; omega⟩)
        · have ⟨hx1, hx2⟩ := hmk_bounds ⟨x, hx⟩ hx0 c d hxne
          have ⟨hy1, hy2⟩ := hmk_bounds ⟨y, hy⟩ hy0 c d hyne
          simp only [fwd, doubleSpiderGraph, glueGraph, spider3Graph, pathGraph]
          change (r - x + 1 = r - y ∨ r - y + 1 = r - x) ↔ (x + 1 = y ∨ y + 1 = x); omega }

theorem doubleSpider_graceful (a b r c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∃ g, GracefulH2Glue.IsGraceful (doubleSpiderGraph a b r c d) g := by
  by_cases h1 : ¬ (a = 2 ∧ b = 2)
  · obtain ⟨P1⟩ := pathAlphaZeroAt_exists a b ha hb h1
    obtain ⟨hf1, hu1⟩ := pathGraph_alpha_of_zeroAt P1
    obtain ⟨f2, hf2, hu2⟩ := spider3_graceful c d r hc hd hr
    exact graceful_of_alpha_glue_zero _ _ _ _ (by rw [pathGraph_card_edges]; omega) hf1 hu1 hf2 hu2
  by_cases h2 : ¬ (c = 2 ∧ d = 2)
  · obtain ⟨P1⟩ := pathAlphaZeroAt_exists c d hc hd h2
    obtain ⟨hf1, hu1⟩ := pathGraph_alpha_of_zeroAt P1
    obtain ⟨f2, hf2, hu2⟩ := spider3_graceful a b r ha hb hr
    obtain ⟨g, hg⟩ := graceful_of_alpha_glue_zero _ _ _ _
      (by rw [pathGraph_card_edges]; omega) hf1 hu1 hf2 hu2
    let sw := doubleSpiderSwapIso a b r c d hr
    exact ⟨g ∘ sw, GracefulH2Kit.graceful_of_iso sw hg⟩
  · have ⟨ha2, hb2⟩ : a = 2 ∧ b = 2 := by tauto
    have ⟨hc2, hd2⟩ : c = 2 ∧ d = 2 := by tauto
    subst ha2; subst hb2; subst hc2; subst hd2
    exact doubleSpider_22_22_graceful r hr

end GracefulH2Main

/-
Clean Leg-Based Extraction for `H2` (3-spider, 4-spider, double-3-spider).
Given a finite tree `T : SimpleGraph V` with a branch vertex profile from
`GracefulH2Kit.tree_le_4_leaves_branch_profile`, extracts maximal degree-2 legs
and builds an explicit graph isomorphism `G ≃g T` with `spider3Graph`, `spider4Graph`,
or `doubleSpiderGraph`, proving `OMA.R_GracefulLabeling_graceful_tree_conjecture_R4.H2`.
-/

open SimpleGraph
open scoped Classical

namespace GracefulH2Extract

open GracefulH2Glue GracefulH2Kit GracefulH2Main

/-- Helper: extract a prefix element of a list equality `l₁ = l₂`. -/
private lemma getElem_of_eq {α : Type*} {l₁ l₂ : List α} (heq : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(heq ▸ hi) := by
  subst heq; rfl

/-- In a tree, a path `p : T.Walk c cur` of length `≥ 2` ending with `prev - cur` cannot contain
any other neighbor `nxt ≠ prev` of `cur` in its support (else a cycle exists). -/
lemma not_mem_support_of_adj_ne_prev {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {c cur prev nxt : V}
    (p : T.Walk c cur) (hp : p.IsPath) (hplen : 2 ≤ p.support.length)
    (hprev : p.support[p.support.length - 2]'(by omega) = prev)
    (hcur_nxt : T.Adj cur nxt) (hne : nxt ≠ prev) : nxt ∉ p.support := by
  intro hm
  let q : T.Walk nxt cur := p.dropUntil nxt hm
  have hq : q.IsPath := hp.dropUntil hm
  have hq_not_mem : s(cur, nxt) ∉ q.edges := by
    intro he
    cases hq_def : q with
    | nil => exact T.ne_of_adj hcur_nxt rfl
    | @cons _ u _ h1 q' =>
      cases q' with
      | nil =>
        have hspec := Walk.take_spec p hm
        have hsup_eq : p.support = (p.takeUntil nxt hm).support ++ [cur] := by
          have := congrArg Walk.support hspec
          simp only [Walk.support_append] at this
          have hdt : (p.dropUntil nxt hm).support.tail = [cur] := by
            change q.support.tail = [cur]; rw [hq_def]; rfl
          rw [hdt] at this
          exact this.symm
        have htl : (p.takeUntil nxt hm).support.length = p.support.length - 1 := by
          have := congrArg List.length hsup_eq
          rw [List.length_append, List.length_singleton] at this
          omega
        have hlast_t : (p.takeUntil nxt hm).support[(p.takeUntil nxt hm).support.length - 1]'(by omega) = nxt := by
          rw [← List.getLast_eq_getElem]; exact (p.takeUntil nxt hm).getLast_support
        have hprev_eq : p.support[p.support.length - 2]'(by omega) = nxt := by
          have hget := getElem_of_eq hsup_eq (p.support.length - 2) (by omega)
          rw [hget, List.getElem_append_left (by omega)]
          have hidx : p.support.length - 2 = (p.takeUntil nxt hm).support.length - 1 := by omega
          have hlt2 : (p.takeUntil nxt hm).support[p.support.length - 2]'(by omega) =
              (p.takeUntil nxt hm).support[(p.takeUntil nxt hm).support.length - 1]'(by omega) := by
            congr 1
          exact hlt2.trans hlast_t
        exact hne (hprev.symm.trans hprev_eq).symm
      | @cons _ v _ h2 q'' =>
        rw [hq_def] at he hq
        simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with h_eq | h_in
        · rw [Sym2.eq_iff] at h_eq
          rcases h_eq with ⟨hcn, _⟩ | ⟨hcu, _⟩
          · exact T.ne_of_adj hcur_nxt hcn
          · have hnd := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (hcu ▸ Walk.end_mem_support q'')
        · have hnd := hq.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.fst_mem_support_of_mem_edges (Walk.cons h2 q'')
            (show s(nxt, cur) ∈ (Walk.cons h2 q'').edges from by rw [Sym2.eq_swap, Walk.edges_cons, List.mem_cons]; exact h_in))
  exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q hcur_nxt).mpr ⟨hq, hq_not_mem⟩)

/-- Bundled maximal degree-2 leg starting at `c` along neighbor `w` and ending at `e` with `deg e ≠ 2`. -/
structure MaximalLeg {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (c w : V) where
  e : V
  rest : List V
  q : T.Walk c e
  hq_path : q.IsPath
  hq_sup : q.support = c :: rest
  rest_ne : rest ≠ []
  head_eq : rest.head rest_ne = w
  last_eq : rest.getLast rest_ne = e
  deg_e_ne2 : T.degree e ≠ 2
  deg_int : ∀ z ∈ rest.dropLast, T.degree z = 2

lemma MaximalLeg.len_pos {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    1 ≤ L.rest.length := List.length_pos_of_ne_nil L.rest_ne

lemma MaximalLeg.nodup {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    (c :: L.rest).Nodup := L.hq_sup ▸ L.hq_path.support_nodup

lemma MaximalLeg.isChain {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    (c :: L.rest).IsChain T.Adj := L.hq_sup ▸ L.q.isChain_adj_support

lemma MaximalLeg.getElem_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    L.rest[0]'(L.len_pos) = w := by
  rw [← List.head_eq_getElem_zero L.rest_ne]; exact L.head_eq

lemma MaximalLeg.getElem_last {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    L.rest[L.rest.length - 1]'(by have := L.len_pos; omega) = L.e := by
  rw [← List.getLast_eq_getElem L.rest_ne]; exact L.last_eq

lemma MaximalLeg.end_ne_start {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    L.e ≠ c := by
  intro he
  have hlen : 1 ≤ L.rest.length := L.len_pos
  have hnd := L.nodup
  rw [List.nodup_iff_injective_getElem] at hnd
  have h0 : (c :: L.rest)[0]'(by simp) = (c :: L.rest)[L.rest.length]'(by simp) := by
    have hstep : (c :: L.rest)[L.rest.length]'(by simp) =
        (c :: L.rest)[(L.rest.length - 1) + 1]'(by simp; omega) := by congr 1; omega
    rw [hstep, List.getElem_cons_succ, L.getElem_last, he]; rfl
  have h := congrArg Fin.val (hnd (a₁ := ⟨0, by simp⟩) (a₂ := ⟨L.rest.length, by simp⟩) h0)
  dsimp only at h
  omega

/-- Every strictly internal vertex of a maximal leg has exact degree 2 and only its two chain neighbors. -/
lemma MaximalLeg.adj_int_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    (i : ℕ) (hi : i + 1 < L.rest.length) (x : V) :
    T.Adj (L.rest[i]'(by omega)) x ↔
      x = (if i = 0 then c else L.rest[i - 1]'(by omega)) ∨
      x = L.rest[i + 1]'(by omega) := by
  let z := L.rest[i]'(by omega)
  let prev := if i = 0 then c else L.rest[i - 1]'(by omega)
  let next := L.rest[i + 1]'(by omega)
  have hch := L.isChain
  rw [List.isChain_iff_getElem] at hch
  have hprev_adj : T.Adj z prev := by
    by_cases i0 : i = 0
    · subst i0
      have := hch 0 (by simp; omega)
      simpa [z, prev] using this.symm
    · have := hch i (by simp; omega)
      have h1 : (c :: L.rest)[i]'(by simp; omega) = L.rest[i - 1]'(by omega) := by
        cases i with | zero => contradiction | succ i' => rfl
      have h2 : (c :: L.rest)[i + 1]'(by simp; omega) = L.rest[i]'(by omega) := rfl
      rw [h1, h2] at this
      simpa [z, prev, i0] using this.symm
  have hnext_adj : T.Adj z next := by
    have := hch (i + 1) (by simp; omega)
    simpa [z, next] using this
  have hpn_ne : prev ≠ next := by
    have hnd := L.nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    intro h
    by_cases i0 : i = 0
    · subst i0; simp only [prev, ↓reduceIte, next] at h
      have h' : (c :: L.rest)[0]'(by simp) = (c :: L.rest)[2]'(by simp; omega) := h
      have hi_eq := hnd (a₁ := ⟨0, by simp⟩) (a₂ := ⟨2, by simp; omega⟩) h'
      have hv : (0 : ℕ) = 2 := congrArg (fun t : Fin _ => t.val) hi_eq; omega
    · simp only [prev, if_neg i0, next] at h
      have h1 : (c :: L.rest)[i]'(by simp; omega) = L.rest[i - 1]'(by omega) := by
        cases i with | zero => contradiction | succ i' => rfl
      have h2 : (c :: L.rest)[i + 2]'(by simp; omega) = L.rest[i + 1]'(by omega) := rfl
      have h' : (c :: L.rest)[i]'(by simp; omega) = (c :: L.rest)[i + 2]'(by simp; omega) := by
        rw [h1, h2]; exact h
      have hi_eq := hnd (a₁ := ⟨i, by simp; omega⟩) (a₂ := ⟨i + 2, by simp; omega⟩) h'
      have hv : i = i + 2 := congrArg (fun t : Fin _ => t.val) hi_eq; omega
  have hdeg2 : T.degree z = 2 := L.deg_int z (by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_dropLast]; omega, List.getElem_dropLast (by rw [List.length_dropLast]; omega)⟩)
  have hsub : ({prev, next} : Finset V) ⊆ T.neighborFinset z := by
    intro y hy; rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have heq : ({prev, next} : Finset V) = T.neighborFinset z :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair hpn_ne, card_neighborFinset_eq_degree, hdeg2])
  have hxmem : T.Adj z x ↔ x ∈ ({prev, next} : Finset V) := by
    rw [← mem_neighborFinset, ← heq]
  simpa [prev, next] using hxmem

/-- A leaf endpoint of a maximal leg has only its chain predecessor as neighbor. -/
lemma MaximalLeg.adj_leaf_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    (hdeg1 : T.degree L.e = 1) (x : V) :
    T.Adj L.e x ↔
      x = if L.rest.length = 1 then c else L.rest[L.rest.length - 2]'(by have := L.len_pos; omega) := by
  let prev := if L.rest.length = 1 then c else L.rest[L.rest.length - 2]'(by have := L.len_pos; omega)
  have hch := L.isChain
  rw [List.isChain_iff_getElem] at hch
  have hprev_adj : T.Adj L.e prev := by
    by_cases h1 : L.rest.length = 1
    · have := hch 0 (by simp; omega)
      have he : L.rest[0]'(by omega) = L.e := by
        simpa [h1] using L.getElem_last
      simpa [prev, h1, he] using this.symm
    · have hlen := L.len_pos
      have := hch (L.rest.length - 1) (by simp; omega)
      have ha : (c :: L.rest)[L.rest.length - 1]'(by simp) =
          L.rest[L.rest.length - 2]'(by omega) := by
        have hstep : (c :: L.rest)[L.rest.length - 1]'(by simp) =
            (c :: L.rest)[(L.rest.length - 2) + 1]'(by simp; omega) := by congr 1; omega
        rw [hstep]; rfl
      have hb : (c :: L.rest)[L.rest.length - 1 + 1]'(by simp; omega) = L.e := by
        simp only [List.getElem_cons_succ]; exact L.getElem_last
      rw [ha, hb] at this
      simpa [prev, h1] using this.symm
  have heq : ({prev} : Finset V) = T.neighborFinset L.e :=
    Finset.eq_of_subset_of_card_le (by
      intro y hy; rw [Finset.mem_singleton] at hy; subst hy
      exact (mem_neighborFinset T L.e prev).mpr hprev_adj) (by
      rw [Finset.card_singleton, card_neighborFinset_eq_degree, hdeg1])
  have hxmem : T.Adj L.e x ↔ x ∈ ({prev} : Finset V) := by
    rw [← mem_neighborFinset, ← heq]
  simpa [prev] using hxmem

/-- Existence of a maximal leg starting at `c` along neighbor `w`. -/
lemma exists_maximal_leg {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (c w : V) (hcw : T.Adj c w) : Nonempty (MaximalLeg T c w) := by
  suffices h : ∀ (k : ℕ) (cur prev : V) (p : T.Walk c cur),
      p.IsPath → (hplen : 2 ≤ p.support.length) →
      p.support[p.support.length - 2]'(by omega) = prev →
      (∀ z ∈ p.support.tail.dropLast, T.degree z = 2) →
      Fintype.card V - p.support.length ≤ k →
      ∃ (e : V) (q : T.Walk c e),
        q.IsPath ∧ ∃ (hqlen : 2 ≤ q.support.length),
        q.support[1]'(by omega) = p.support[1]'(by omega) ∧
        T.degree e ≠ 2 ∧
        (∀ z ∈ q.support.tail.dropLast, T.degree z = 2) by
    let p0 : T.Walk c w := Walk.cons hcw Walk.nil
    have hp0 : p0.IsPath := by simp [p0, Walk.cons_isPath_iff, T.ne_of_adj hcw]
    obtain ⟨e, q, hq, hqlen, hq1, hdeg_e, hdeg_int⟩ :=
      h (Fintype.card V) w c p0 hp0 (by simp [p0]) (by simp [p0]) (by simp [p0]) (Nat.sub_le _ _)
    let rest := q.support.tail
    have hq_eq : q.support = c :: rest := by
      cases q with
      | nil => simp at hqlen
      | cons _ _ => rfl
    have hrest_ne : rest ≠ [] := by
      intro he; rw [he] at hq_eq; rw [hq_eq] at hqlen; simp at hqlen
    have hrest_head : rest.head hrest_ne = w := by
      have : q.support[1]'(by omega) = rest[0]'(List.length_pos_of_ne_nil hrest_ne) := by
        simp [hq_eq]
      rw [List.head_eq_getElem_zero hrest_ne, ← this, hq1]; simp [p0]
    have hrest_last : rest.getLast hrest_ne = e := by
      have hpos : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
      have hlast := q.getLast_support
      rw [List.getLast_eq_getElem] at hlast ⊢
      have h1 : q.support[q.support.length - 1]'(by omega) = rest[rest.length - 1]'(by omega) := by
        have hget := getElem_of_eq hq_eq (q.support.length - 1) (by omega)
        have hlen : q.support.length = rest.length + 1 := by rw [hq_eq]; rfl
        rw [hget]
        have hstep : (c :: rest)[q.support.length - 1]'(by rw [hlen]; simp) =
            (c :: rest)[(rest.length - 1) + 1]'(by simp; omega) := by congr 1; omega
        rw [hstep]; rfl
      rw [← h1, hlast]
    exact ⟨⟨e, rest, q, hq, hq_eq, hrest_ne, hrest_head, hrest_last, hdeg_e, hdeg_int⟩⟩
  intro k
  induction k with
  | zero =>
    intro cur prev p hp hplen hprev hdeg_int hcard
    by_cases hdeg2 : T.degree cur = 2
    · exfalso
      have hprev_adj : T.Adj cur prev := by
        have hch := p.isChain_adj_support
        rw [List.isChain_iff_getElem] at hch
        have h1 := hch (p.support.length - 2) (by omega)
        have hlast : p.support[p.support.length - 1]'(by omega) = cur := by
          rw [← List.getLast_eq_getElem]; exact p.getLast_support
        have hstep : p.support[p.support.length - 2 + 1]'(by omega) =
            p.support[p.support.length - 1]'(by omega) := by congr 1; omega
        rw [hprev, hstep, hlast] at h1
        exact h1.symm
      have hprev_nb : prev ∈ T.neighborFinset cur := (mem_neighborFinset T cur prev).mpr hprev_adj
      have hcard_er : ((T.neighborFinset cur).erase prev).card = 1 := by
        rw [Finset.card_erase_of_mem hprev_nb, card_neighborFinset_eq_degree, hdeg2]
      obtain ⟨nxt, hnxt_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hnxt_mem : nxt ∈ (T.neighborFinset cur).erase prev := by rw [hnxt_eq]; simp
      have hnxt_ne : nxt ≠ prev := (Finset.mem_erase.mp hnxt_mem).1
      have hcur_nxt : T.Adj cur nxt := (mem_neighborFinset T cur nxt).mp (Finset.mem_erase.mp hnxt_mem).2
      have hnot := not_mem_support_of_adj_ne_prev T hT p hp hplen hprev hcur_nxt hnxt_ne
      have hle_card : p.support.length ≤ Fintype.card V := by
        calc p.support.length = p.support.toFinset.card :=
              (List.toFinset_card_of_nodup hp.support_nodup).symm
          _ ≤ Fintype.card V := Finset.card_le_univ _
      have hfs : p.support.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hp.support_nodup]; omega)
      exact hnot (List.mem_toFinset.mp (hfs ▸ Finset.mem_univ nxt))
    · exact ⟨cur, p, hp, hplen, rfl, hdeg2, hdeg_int⟩
  | succ k ih =>
    intro cur prev p hp hplen hprev hdeg_int hcard
    by_cases hdeg2 : T.degree cur = 2
    · have hprev_adj : T.Adj cur prev := by
        have hch := p.isChain_adj_support
        rw [List.isChain_iff_getElem] at hch
        have h1 := hch (p.support.length - 2) (by omega)
        have hlast : p.support[p.support.length - 1]'(by omega) = cur := by
          rw [← List.getLast_eq_getElem]; exact p.getLast_support
        have hstep : p.support[p.support.length - 2 + 1]'(by omega) =
            p.support[p.support.length - 1]'(by omega) := by congr 1; omega
        rw [hprev, hstep, hlast] at h1
        exact h1.symm
      have hprev_nb : prev ∈ T.neighborFinset cur := (mem_neighborFinset T cur prev).mpr hprev_adj
      have hcard_er : ((T.neighborFinset cur).erase prev).card = 1 := by
        rw [Finset.card_erase_of_mem hprev_nb, card_neighborFinset_eq_degree, hdeg2]
      obtain ⟨nxt, hnxt_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hnxt_mem : nxt ∈ (T.neighborFinset cur).erase prev := by rw [hnxt_eq]; simp
      have hnxt_ne : nxt ≠ prev := (Finset.mem_erase.mp hnxt_mem).1
      have hcur_nxt : T.Adj cur nxt := (mem_neighborFinset T cur nxt).mp (Finset.mem_erase.mp hnxt_mem).2
      have hnot := not_mem_support_of_adj_ne_prev T hT p hp hplen hprev hcur_nxt hnxt_ne
      let p' : T.Walk c nxt := p.append (Walk.cons hcur_nxt Walk.nil)
      have hp'_sup : p'.support = p.support ++ [nxt] := by simp [p', Walk.support_append]
      have hp' : p'.IsPath := by
        rw [Walk.isPath_def, hp'_sup, List.nodup_append]
        exact ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy h => by
          rw [List.mem_singleton] at hy; subst hy; exact hnot (h ▸ hx)⟩
      have hcard' : Fintype.card V - p'.support.length ≤ k := by
        rw [hp'_sup, List.length_append, List.length_singleton]; omega
      have hprev' : p'.support[p'.support.length - 2]'(by rw [hp'_sup, List.length_append, List.length_singleton]; omega) = cur := by
        have hlen' : p'.support.length = p.support.length + 1 := by
          rw [hp'_sup, List.length_append, List.length_singleton]
        have h1 := getElem_of_eq hp'_sup (p'.support.length - 2) (by omega)
        rw [h1, List.getElem_append_left (by omega)]
        have hidx : p'.support.length - 2 = p.support.length - 1 := by omega
        have hlast := p.getLast_support
        rw [List.getLast_eq_getElem] at hlast
        exact (show p.support[p'.support.length - 2]'(by omega) = p.support[p.support.length - 1]'(by omega) by congr 1).trans hlast
      have hdeg' : ∀ z ∈ p'.support.tail.dropLast, T.degree z = 2 := by
        intro z hz
        rw [hp'_sup, List.tail_append_of_ne_nil (Walk.support_ne_nil p), List.dropLast_concat] at hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨j, hj, hzj⟩ := hz
        have hj' : j < p.support.length - 1 := by simp only [List.length_tail] at hj; exact hj
        by_cases hlast : j = p.support.length - 2
        · subst hlast
          have : z = cur := by
            rw [← hzj, List.getElem_tail]
            have hidx : p.support.length - 2 + 1 = p.support.length - 1 := by omega
            have hlt := p.getLast_support
            rw [List.getLast_eq_getElem] at hlt
            exact (show p.support[p.support.length - 2 + 1]'(by omega) = p.support[p.support.length - 1]'(by omega) by congr 1).trans hlt
          rw [this]; exact hdeg2
        · exact hdeg_int z (by
            rw [List.mem_iff_getElem]
            exact ⟨j, by rw [List.length_dropLast, List.length_tail]; omega,
              by rw [List.getElem_dropLast]; exact hzj⟩)
      obtain ⟨e, q, hq, hqlen, hq1, hdeg_e, hdeg_q⟩ :=
        ih nxt cur p' hp' (by rw [hp'_sup, List.length_append, List.length_singleton]; omega) hprev' hdeg' hcard'
      refine ⟨e, q, hq, hqlen, ?_, hdeg_e, hdeg_q⟩
      rw [hq1]
      have h1 := getElem_of_eq hp'_sup 1 (by rw [hp'_sup, List.length_append, List.length_singleton]; omega)
      rw [h1, List.getElem_append_left (by omega)]
    · exact ⟨cur, p, hp, hplen, rfl, hdeg2, hdeg_int⟩

/-- **Tree Leg Disjointness:** two maximal legs from `c` along distinct neighbors `w₁ ≠ w₂`
have completely disjoint `rest` lists. -/
lemma leg_disjoint_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {c w₁ w₂ : V} (hw : w₁ ≠ w₂) (L₁ : MaximalLeg T c w₁) (L₂ : MaximalLeg T c w₂)
    {x : V} (hx₁ : x ∈ L₁.rest) (hx₂ : x ∈ L₂.rest) : False := by
  have hm₁ : x ∈ L₁.q.support := by rw [L₁.hq_sup]; exact List.mem_cons_of_mem c hx₁
  have hm₂ : x ∈ L₂.q.support := by rw [L₂.hq_sup]; exact List.mem_cons_of_mem c hx₂
  let p₁ : T.Walk c x := L₁.q.takeUntil x hm₁
  let p₂ : T.Walk c x := L₂.q.takeUntil x hm₂
  have hp₁ : p₁.IsPath := L₁.hq_path.takeUntil hm₁
  have hp₂ : p₂.IsPath := L₂.hq_path.takeUntil hm₂
  have heq : p₁ = p₂ := (hT.existsUnique_path c x).unique hp₁ hp₂
  have hxc : x ≠ c := by intro h; exact (List.nodup_cons.mp L₁.nodup).1 (h ▸ hx₁)
  have hget : ∀ {w : V} (L : MaximalLeg T c w) (hm : x ∈ L.q.support),
      (L.q.takeUntil x hm).support[1]? = some w := by
    intro w L hm
    have hspec := Walk.take_spec L.q hm
    have h1 := congrArg (fun l : List V => l[1]?) (congrArg Walk.support hspec)
    have htl : 2 ≤ (L.q.takeUntil x hm).support.length := by
      cases htk : L.q.takeUntil x hm with
      | nil => exact absurd rfl hxc.symm
      | cons _ _ => simp
    rw [Walk.support_append, List.getElem?_append_left (by omega)] at h1
    rw [h1, L.hq_sup, List.getElem?_cons_succ, List.getElem?_eq_getElem L.len_pos, L.getElem_zero]
  have h1 := hget L₁ hm₁
  have h2 := hget L₂ hm₂
  have hs : p₁.support[1]? = p₂.support[1]? := congrArg (fun p : T.Walk c x => p.support[1]?) heq
  exact hw (Option.some.inj (h1.symm.trans (hs.trans h2)))

/-- **Zero-pain Graph Iso Builder:** if `φ : W → V` is injective, `W` is nonempty, `T` is connected,
and `T.Adj (φ x) y ↔ ∃ x', G.Adj x x' ∧ y = φ x'` for all `x, y`, then `G ≃g T`. -/
noncomputable def isoOfInjAdjIff {W V : Type*} {G : SimpleGraph W} {T : SimpleGraph V}
    (hconn : T.Connected) [Nonempty W] (φ : W → V) (hinj : Function.Injective φ)
    (hadj : ∀ x : W, ∀ y : V, T.Adj (φ x) y ↔ ∃ x' : W, G.Adj x x' ∧ y = φ x') :
    G ≃g T := by
  have hsurj : Function.Surjective φ := by
    intro v
    let x₀ : W := Classical.arbitrary W
    obtain ⟨p⟩ := hconn (φ x₀) v
    have hstep : ∀ {a b : V} (p : T.Walk a b), (∃ x : W, φ x = a) → ∃ x : W, φ x = b := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a m b ham p' ih =>
        rintro ⟨x, rfl⟩
        obtain ⟨x', _, hx'⟩ := (hadj x m).mp ham
        exact ih ⟨x', hx'.symm⟩
    exact hstep p ⟨x₀, rfl⟩
  exact
    { toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
      map_rel_iff' := by
        intro x₁ x₂
        change T.Adj (φ x₁) (φ x₂) ↔ G.Adj x₁ x₂
        rw [hadj x₁ (φ x₂)]
        exact ⟨fun ⟨_, hx', heq⟩ => hinj heq ▸ hx', fun h => ⟨x₂, h, rfl⟩⟩ }

/-- Index a vertex along a leg `L` from `c` (`0 ↦ c`, `k ≥ 1 ↦ L.rest[k - 1]`). -/
def legVert {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) (k : ℕ)
    (hk : k ≤ L.rest.length) : V :=
  if h0 : k = 0 then c else L.rest[k - 1]'(by omega)

lemma legVert_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    legVert L 0 (Nat.zero_le _) = c := rfl

lemma legVert_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    legVert L 1 L.len_pos = w := by
  simp only [legVert, dif_neg (show (1 : ℕ) ≠ 0 by omega), Nat.sub_self]
  exact L.getElem_zero

lemma legVert_last_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w) :
    legVert L L.rest.length (le_refl _) = L.e := by
  have hlen := L.len_pos
  simp only [legVert, dif_neg (show L.rest.length ≠ 0 by omega)]
  exact L.getElem_last

lemma legVert_eq_getElem {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    (k : ℕ) (hk : k ≤ L.rest.length) :
    legVert L k hk = (c :: L.rest)[k]'(by simp; omega) := by
  cases k with
  | zero => simp [legVert]
  | succ k' => simp [legVert]

lemma legVert_inj {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ L.rest.length) (hk₂ : k₂ ≤ L.rest.length)
    (heq : legVert L k₁ hk₁ = legVert L k₂ hk₂) : k₁ = k₂ := by
  have hnd := L.nodup
  rw [List.nodup_iff_injective_getElem] at hnd
  have heq' : (c :: L.rest)[k₁]'(by simp; omega) = (c :: L.rest)[k₂]'(by simp; omega) := by
    rw [← legVert_eq_getElem L k₁ hk₁, ← legVert_eq_getElem L k₂ hk₂]; exact heq
  exact congrArg Fin.val (hnd (a₁ := ⟨k₁, by simp; omega⟩) (a₂ := ⟨k₂, by simp; omega⟩) heq')

lemma legVert_mem_rest {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ L.rest.length) : legVert L k hk ∈ L.rest := by
  simp only [legVert, dif_neg (show k ≠ 0 by omega)]
  exact List.getElem_mem _

private lemma legVert_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k₁ k₂ : ℕ} {h₁ : k₁ ≤ L.rest.length} {h₂ : k₂ ≤ L.rest.length}
    (hk : k₁ = k₂) : legVert L k₁ h₁ = legVert L k₂ h₂ := by
  subst hk; rfl

private lemma legVert_eq_w_of_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} {hk : k ≤ L.rest.length} (h1 : k = 1) : legVert L k hk = w := by
  subst h1; exact legVert_one_eq L

private lemma legVert_eq_c_of_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} {hk : k ≤ L.rest.length} (h0 : k = 0) : legVert L k hk = c := by
  subst h0; exact legVert_zero_eq L

private lemma legVert_eq_legVert_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w₁ w₂ : V}
    (L₁ : MaximalLeg T c w₁) (L₂ : MaximalLeg T c w₂)
    {k₁ k₂ : ℕ} {h₁ : k₁ ≤ L₁.rest.length} {h₂ : k₂ ≤ L₂.rest.length}
    (hk₁ : k₁ = 0) (hk₂ : k₂ = 0) : legVert L₁ k₁ h₁ = legVert L₂ k₂ h₂ := by
  subst hk₁; subst hk₂; rfl

private lemma legVert_ne_start {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} {hk : k ≤ L.rest.length} (h1 : 1 ≤ k) (heq : c = legVert L k hk) : False := by
  have h := legVert_inj L (Nat.zero_le _) hk heq
  omega

private lemma legVert_not_mem_other_rest {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {c w₁ w₂ : V} (hw : w₁ ≠ w₂) (L₁ : MaximalLeg T c w₁) (L₂ : MaximalLeg T c w₂)
    {k₁ k₂ : ℕ} {hk₁ : k₁ ≤ L₁.rest.length} {hk₂ : k₂ ≤ L₂.rest.length}
    (heq : legVert L₁ k₁ hk₁ = legVert L₂ k₂ hk₂) (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) : False :=
  leg_disjoint_of_ne hT hw L₁ L₂ (legVert_mem_rest L₁ h1 hk₁) (heq ▸ legVert_mem_rest L₂ h2 hk₂)

lemma legVert_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} (hk : k ≤ L.rest.length) : legVert L k hk ∈ c :: L.rest := by
  rw [legVert_eq_getElem]; exact List.getElem_mem _

lemma legVert_adj_iff_internal {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : k < L.rest.length) (y : V) :
    T.Adj (legVert L k (by omega)) y ↔
      y = legVert L (k - 1) (by omega) ∨ y = legVert L (k + 1) (by omega) := by
  have h0 : k ≠ 0 := by omega
  have h1 : k + 1 ≠ 0 := by omega
  have hspec := L.adj_int_iff (k - 1) (by omega) y
  have hsub : k - 1 + 1 = k := by omega
  have hl : legVert L k (by omega) = L.rest[k - 1]'(by omega) := by simp [legVert, h0]
  have hr : legVert L (k + 1) (by omega) = L.rest[k]'(by omega) := by simp [legVert]
  have hp : legVert L (k - 1) (by omega) = if k - 1 = 0 then c else L.rest[k - 1 - 1]'(by omega) := by
    by_cases hk1 : k - 1 = 0
    · simp [legVert, hk1]
    · simp [legVert, hk1]
  rw [hl, hr, hp]
  simpa [hsub] using hspec

lemma legVert_adj_iff_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    (hdeg1 : T.degree L.e = 1) (y : V) :
    T.Adj (legVert L L.rest.length (le_refl _)) y ↔ y = legVert L (L.rest.length - 1) (by omega) := by
  have hlen := L.len_pos
  rw [legVert_last_eq L, L.adj_leaf_iff hdeg1 y]
  by_cases h1 : L.rest.length = 1
  · simp [h1, legVert]
  · have hne : L.rest.length - 1 ≠ 0 := by omega
    have hsub : L.rest.length - 1 - 1 = L.rest.length - 2 := by omega
    simp only [if_neg h1, legVert, dif_neg hne, hsub]

lemma legVert_adj_pred {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c w : V} (L : MaximalLeg T c w)
    {k : ℕ} (hk : k < L.rest.length) :
    T.Adj (legVert L k (by omega)) (legVert L (k + 1) (by omega)) := by
  have hch := L.isChain
  rw [List.isChain_iff_getElem] at hch
  rw [legVert_eq_getElem L k (by omega), legVert_eq_getElem L (k + 1) (by omega)]
  exact hch k (by simp; omega)

/-- If `x` is a leg endpoint not in `B`, then `T.degree x = 1`. -/
lemma deg_eq_one_of_ne_two_not_mem_B {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard2 : 2 ≤ Fintype.card V)
    {x : V} (hne2 : T.degree x ≠ 2) (hlt3 : ¬ 3 ≤ T.degree x) : T.degree x = 1 := by
  have hpos : 1 ≤ T.degree x := by
    obtain ⟨y, hy⟩ : ∃ y : V, y ≠ x := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
      omega
    obtain ⟨p⟩ := hT.connected x y
    cases p with
    | nil => exact absurd rfl hy.symm
    | @cons _ w _ hxw _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset T x w).mpr hxw⟩
  omega

/-- Helper: build `spider3Graph a b c' ≃g T` from three maximal leaf-ending legs at `c`. -/

noncomputable def isoSpider3 {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (c w₁ w₂ w₃ : V)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hdeg_c : T.degree c = 3)
    (hw1 : T.Adj c w₁) (hw2 : T.Adj c w₂) (hw3 : T.Adj c w₃)
    (L₁ : MaximalLeg T c w₁) (L₂ : MaximalLeg T c w₂) (L₃ : MaximalLeg T c w₃)
    (hd1 : T.degree L₁.e = 1) (hd2 : T.degree L₂.e = 1) (hd3 : T.degree L₃.e = 1) :
    spider3Graph L₁.rest.length L₂.rest.length L₃.rest.length ≃g T := by
  let a := L₁.rest.length
  let b := L₂.rest.length
  let c' := L₃.rest.length
  have ha : 1 ≤ a := L₁.len_pos
  have hb : 1 ≤ b := L₂.len_pos
  have hc' : 1 ≤ c' := L₃.len_pos
  let φ : GlueVert (Fin (a + b + 1)) (Fin (c' + 1)) ⟨0, by omega⟩ → V := fun
    | Sum.inl i =>
      if h : i.1 ≤ a then legVert L₁ (a - i.1) (by omega)
      else legVert L₂ (i.1 - a) (by omega)
    | Sum.inr ⟨j, _⟩ => legVert L₃ j.1 (by omega)
  have hnb_c : ∀ y : V, T.Adj c y ↔ y = w₁ ∨ y = w₂ ∨ y = w₃ := by
    have hsub : ({w₁, w₂, w₃} : Finset V) ⊆ T.neighborFinset c := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({w₁, w₂, w₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have heq : ({w₁, w₂, w₃} : Finset V) = T.neighborFinset c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_c])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  have hinj : Function.Injective φ := by
    intro x y hxy
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩, hj0⟩ <;> rcases y with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hj0'⟩
    · dsimp only [φ] at hxy
      by_cases h1 : i ≤ a <;> by_cases h2 : i' ≤ a <;> simp only [h1, h2, ↓reduceDIte] at hxy
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; have := legVert_inj L₁ _ _ hxy; omega))
      · by_cases hi_a : i = a
        · subst hi_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₂ (by omega) hxy)
        · exact False.elim (legVert_not_mem_other_rest hT h12 L₁ L₂ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · by_cases hi'_a : i' = a
        · subst hi'_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₂ (by omega) hxy.symm)
        · exact False.elim (legVert_not_mem_other_rest hT h12 L₁ L₂ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; have := legVert_inj L₂ _ _ hxy; omega))
    · have hjpos : 1 ≤ j' := by have : j' ≠ 0 := fun h => hj0' (Fin.ext h); omega
      dsimp only [φ] at hxy
      by_cases h1 : i ≤ a <;> simp only [h1, ↓reduceDIte] at hxy
      · by_cases hi_a : i = a
        · subst hi_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₃ hjpos hxy)
        · exact False.elim (legVert_not_mem_other_rest hT h13 L₁ L₃ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact False.elim (legVert_not_mem_other_rest hT h23 L₂ L₃ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
    · have hjpos : 1 ≤ j := by have : j ≠ 0 := fun h => hj0 (Fin.ext h); omega
      dsimp only [φ] at hxy
      by_cases h2 : i' ≤ a <;> simp only [h2, ↓reduceDIte] at hxy
      · by_cases hi'_a : i' = a
        · subst hi'_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₃ hjpos hxy.symm)
        · exact False.elim (legVert_not_mem_other_rest hT h13 L₁ L₃ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact False.elim (legVert_not_mem_other_rest hT h23 L₂ L₃ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
    · dsimp only [φ] at hxy
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (legVert_inj L₃ _ _ hxy)))
  have hadj : ∀ x y, T.Adj (φ x) y ↔ ∃ x', (spider3Graph a b c').Adj x x' ∧ y = φ x' := by
    intro x y
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩, hj0⟩
    · dsimp only [φ]
      by_cases hi_a : i = a
      · subst hi_a
        simp only [le_refl, ↓reduceDIte, Nat.sub_self, legVert_zero_eq, hnb_c]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Sum.inl ⟨a - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
          · exact ⟨Sum.inl ⟨a + 1, by omega⟩, Or.inl (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
          · exact ⟨Sum.inr ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, ⟨rfl, Or.inl rfl⟩,
              by dsimp only [φ]; exact (legVert_one_eq L₃).symm⟩

        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hj0'⟩
          · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · right; left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
            · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
          · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            right; right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
      · by_cases hi_lt : i < a
        · simp only [show i ≤ a by omega, ↓reduceDIte]
          by_cases hi0 : i = 0
          · subst hi0; have hsub0 : legVert L₁ (L₁.rest.length - 0) (by omega) = legVert L₁ L₁.rest.length (le_refl _) := by congr 1
            rw [hsub0, legVert_adj_iff_leaf L₁ hd1]
            constructor
            · rintro rfl
              exact ⟨Sum.inl ⟨1, by omega⟩, Or.inl rfl, by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                have : i' = 1 := by omega
                subst this; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
              · simp only [spider3Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          · rw [legVert_adj_iff_internal L₁ (by omega) (by omega)]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨Sum.inl ⟨i + 1, by omega⟩, Or.inl rfl,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
              · exact ⟨Sum.inl ⟨i - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                rcases hx' with h | h
                · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
                · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
              · simp only [spider3Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        · have hia : a < i := by omega
          simp only [show ¬ i ≤ a by omega, ↓reduceDIte]
          by_cases hil : i = a + b
          · subst hil; simp only [show a + b - a = b by omega]
            rw [legVert_adj_iff_leaf L₂ hd2]
            constructor
            · rintro rfl
              refine ⟨Sum.inl ⟨a + b - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
              by_cases hb1 : b = 1
              · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
              · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                have : i' = a + b - 1 := by omega
                subst this
                by_cases hb1 : b = 1
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
              · simp only [spider3Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          · rw [legVert_adj_iff_internal L₂ (by omega) (by omega)]
            constructor
            · rintro (rfl | rfl)
              · refine ⟨Sum.inl ⟨i - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
                by_cases hi1 : i = a + 1
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
              · exact ⟨Sum.inl ⟨i + 1, by omega⟩, Or.inl rfl,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                rcases hx' with h | h
                · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
                · left
                  by_cases hi1 : i = a + 1
                  · subst hi1; have hi'_eq : i' = a := by dsimp only [a, b, c'] at *; omega
                    subst hi'_eq; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
                  · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
              · simp only [spider3Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · have hjpos : 1 ≤ j := by have : j ≠ 0 := fun h => hj0 (Fin.ext h); omega
      dsimp only [φ]
      by_cases hjl : j = c'
      · subst hjl
        rw [legVert_adj_iff_leaf L₃ hd3]
        constructor
        · rintro rfl
          by_cases hc1 : c' = 1
          · exact ⟨Sum.inl ⟨a, by omega⟩, ⟨rfl, Or.inr (by first | rfl | (dsimp only; omega) | omega)⟩,
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
          · exact ⟨Sum.inr ⟨⟨c' - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ]⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hj0'⟩
          · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            have hc1 : c' = 1 := by omega
            have hi'a : i' = a := congrArg Fin.val hx'.1
            subst hi'a; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
          · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            have : j' = c' - 1 := by omega
            subst this; exact rfl
      · rw [legVert_adj_iff_internal L₃ hjpos (by omega)]
        constructor
        · rintro (rfl | rfl)
          · by_cases hj1 : j = 1
            · exact ⟨Sum.inl ⟨a, by omega⟩, ⟨rfl, Or.inr (by first | rfl | (dsimp only; omega) | omega)⟩,
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)⟩
            · exact ⟨Sum.inr ⟨⟨j - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
                by dsimp only [φ]⟩
          · exact ⟨Sum.inr ⟨⟨j + 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inl rfl,
              by dsimp only [φ]⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hj0'⟩
          · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            have hj1 : j = 1 := by omega
            have hi'a : i' = a := congrArg Fin.val hx'.1
            subst hi'a; left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
          · simp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
            · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c'] at *); omega)
  haveI : Nonempty (GlueVert (Fin (a + b + 1)) (Fin (c' + 1)) ⟨0, by omega⟩) :=
    ⟨Sum.inl ⟨0, by omega⟩⟩
  exact isoOfInjAdjIff hT.connected φ hinj hadj

/-- Helper: build `spider4Graph a b c' d ≃g T` from four maximal leaf-ending legs at `c`. -/
noncomputable def isoSpider4 {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (c w₁ w₂ w₃ w₄ : V)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hdeg_c : T.degree c = 4)
    (hw1 : T.Adj c w₁) (hw2 : T.Adj c w₂) (hw3 : T.Adj c w₃) (hw4 : T.Adj c w₄)
    (L₁ : MaximalLeg T c w₁) (L₂ : MaximalLeg T c w₂)
    (L₃ : MaximalLeg T c w₃) (L₄ : MaximalLeg T c w₄)
    (hd1 : T.degree L₁.e = 1) (hd2 : T.degree L₂.e = 1)
    (hd3 : T.degree L₃.e = 1) (hd4 : T.degree L₄.e = 1) :
    spider4Graph L₁.rest.length L₂.rest.length L₃.rest.length L₄.rest.length ≃g T := by
  let a := L₁.rest.length
  let b := L₂.rest.length
  let c' := L₃.rest.length
  let d := L₄.rest.length
  have ha : 1 ≤ a := L₁.len_pos
  have hb : 1 ≤ b := L₂.len_pos
  have hc' : 1 ≤ c' := L₃.len_pos
  have hd : 1 ≤ d := L₄.len_pos
  let φ : GlueVert (Fin (a + b + 1)) (Fin (c' + d + 1)) ⟨c', by omega⟩ → V := fun
    | Sum.inl i =>
      if h : i.1 ≤ a then legVert L₁ (a - i.1) (by omega)
      else legVert L₂ (i.1 - a) (by omega)
    | Sum.inr ⟨j, _⟩ =>
      if h : j.1 ≤ c' then legVert L₃ (c' - j.1) (by omega)
      else legVert L₄ (j.1 - c') (by omega)
  have hnb_c : ∀ y : V, T.Adj c y ↔ y = w₁ ∨ y = w₂ ∨ y = w₃ ∨ y = w₄ := by
    have hsub : ({w₁, w₂, w₃, w₄} : Finset V) ⊆ T.neighborFinset c := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({w₁, w₂, w₃, w₄} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    have heq : ({w₁, w₂, w₃, w₄} : Finset V) = T.neighborFinset c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_c])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  have hinj : Function.Injective φ := by
    intro x y hxy
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩, hjc⟩ <;> rcases y with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hjc'⟩
    · dsimp only [φ] at hxy
      by_cases h1 : i ≤ a <;> by_cases h2 : i' ≤ a <;> simp only [h1, h2, ↓reduceDIte] at hxy
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; have := legVert_inj L₁ _ _ hxy; omega))
      · by_cases hi_a : i = a
        · subst hi_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₂ (by omega) hxy)
        · exact False.elim (legVert_not_mem_other_rest hT h12 L₁ L₂ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · by_cases hi'_a : i' = a
        · subst hi'_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₂ (by omega) hxy.symm)
        · exact False.elim (legVert_not_mem_other_rest hT h12 L₁ L₂ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; have := legVert_inj L₂ _ _ hxy; omega))
    · have hne : j' ≠ c' := fun h => hjc' (Fin.ext h)
      dsimp only [φ] at hxy
      by_cases h1 : i ≤ a <;> by_cases h2 : j' ≤ c' <;> simp only [h1, h2, ↓reduceDIte] at hxy
      · by_cases hi_a : i = a
        · subst hi_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₃ (by dsimp only [a, b, c', d] at *; omega) hxy)
        · exact False.elim (legVert_not_mem_other_rest hT h13 L₁ L₃ hxy (by dsimp only [a, b, c', d] at *; omega) (by dsimp only [a, b, c', d] at *; omega))
      · by_cases hi_a : i = a
        · subst hi_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₄ (by omega) hxy)
        · exact False.elim (legVert_not_mem_other_rest hT h14 L₁ L₄ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact False.elim (legVert_not_mem_other_rest hT h23 L₂ L₃ hxy (by dsimp only [a, b, c', d] at *; omega) (by dsimp only [a, b, c', d] at *; omega))
      · exact False.elim (legVert_not_mem_other_rest hT h24 L₂ L₄ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
    · have hne : j ≠ c' := fun h => hjc (Fin.ext h)
      dsimp only [φ] at hxy
      by_cases h1 : j ≤ c' <;> by_cases h2 : i' ≤ a <;> simp only [h1, h2, ↓reduceDIte] at hxy
      · by_cases hi'_a : i' = a
        · subst hi'_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₃ (by dsimp only [a, b, c', d] at *; omega) hxy.symm)
        · exact False.elim (legVert_not_mem_other_rest hT h13 L₁ L₃ hxy.symm (by dsimp only [a, b, c', d] at *; omega) (by dsimp only [a, b, c', d] at *; omega))
      · exact False.elim (legVert_not_mem_other_rest hT h23 L₂ L₃ hxy.symm (by dsimp only [a, b, c', d] at *; omega) (by dsimp only [a, b, c', d] at *; omega))
      · by_cases hi'_a : i' = a
        · subst hi'_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start L₄ (by omega) hxy.symm)
        · exact False.elim (legVert_not_mem_other_rest hT h14 L₁ L₄ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact False.elim (legVert_not_mem_other_rest hT h24 L₂ L₄ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
    · have hne1 : j ≠ c' := fun h => hjc (Fin.ext h)
      have hne2 : j' ≠ c' := fun h => hjc' (Fin.ext h)
      dsimp only [φ] at hxy
      by_cases h1 : j ≤ c' <;> by_cases h2 : j' ≤ c' <;> simp only [h1, h2, ↓reduceDIte] at hxy
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; have := legVert_inj L₃ _ _ hxy; omega)))
      · exact False.elim (legVert_not_mem_other_rest hT h34 L₃ L₄ hxy (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact False.elim (legVert_not_mem_other_rest hT h34 L₃ L₄ hxy.symm (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega) (by (try dsimp only [a, b, c'] at *); (try simp only [Fin.val_mk] at *); omega))
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; have := legVert_inj L₄ _ _ hxy; omega)))
  have hadj : ∀ x y, T.Adj (φ x) y ↔ ∃ x', (spider4Graph a b c' d).Adj x x' ∧ y = φ x' := by
    intro x y
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩, hjc⟩
    · dsimp only [φ]
      by_cases hi_a : i = a
      · subst hi_a
        simp only [le_refl, ↓reduceDIte, Nat.sub_self, legVert_zero_eq, hnb_c]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨Sum.inl ⟨a - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · exact ⟨Sum.inl ⟨a + 1, by omega⟩, Or.inl (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · exact ⟨Sum.inr ⟨⟨c' - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩,
              ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, a, b, c', d]; omega⟩,
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · exact ⟨Sum.inr ⟨⟨c' + 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩,
              ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, a, b, c', d]; omega⟩,
              by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hjc'⟩
          · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · right; left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
          · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
            rcases hx'.2 with h | h
            · right; right; right
              dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · right; right; left
              dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
      · by_cases hi_lt : i < a
        · simp only [show i ≤ a by omega, ↓reduceDIte]
          by_cases hi0 : i = 0
          · subst hi0; have hsub0 : legVert L₁ (L₁.rest.length - 0) (by omega) = legVert L₁ L₁.rest.length (le_refl _) := by congr 1
            rw [hsub0, legVert_adj_iff_leaf L₁ hd1]
            constructor
            · rintro rfl; exact ⟨Sum.inl ⟨1, by omega⟩, Or.inl rfl, by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                have : i' = 1 := by omega
                subst this; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · simp only [spider4Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          · rw [legVert_adj_iff_internal L₁ (by omega) (by omega)]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨Sum.inl ⟨i + 1, by omega⟩, Or.inl rfl,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
              · exact ⟨Sum.inl ⟨i - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                rcases hx' with h | h
                · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
                · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · simp only [spider4Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        · have hia : a < i := by omega
          simp only [show ¬ i ≤ a by omega, ↓reduceDIte]
          by_cases hil : i = a + b
          · subst hil; simp only [show a + b - a = b by omega]
            rw [legVert_adj_iff_leaf L₂ hd2]
            constructor
            · rintro rfl
              refine ⟨Sum.inl ⟨a + b - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
              by_cases hb1 : b = 1
              · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                have : i' = a + b - 1 := by omega
                subst this
                by_cases hb1 : b = 1
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · simp only [spider4Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          · rw [legVert_adj_iff_internal L₂ (by omega) (by omega)]
            constructor
            · rintro (rfl | rfl)
              · refine ⟨Sum.inl ⟨i - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
                by_cases hi1 : i = a + 1
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
                · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · exact ⟨Sum.inl ⟨i + 1, by omega⟩, Or.inl rfl,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · rintro ⟨x', hx', rfl⟩
              rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
              · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
                rcases hx' with h | h
                · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
                · left
                  by_cases hi1 : i = a + 1
                  · subst hi1; have hi'_eq : i' = a := by dsimp only [a, b, c', d] at *; omega
                    subst hi'_eq; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
                  · dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · simp only [spider4Graph, glueGraph] at hx'
                exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · have hne : j ≠ c' := fun h => hjc (Fin.ext h)
      dsimp only [φ]
      by_cases hj_lt : j < c'
      · simp only [show j ≤ c' by omega, ↓reduceDIte]
        by_cases hj0 : j = 0
        · subst hj0; have hsub0 : legVert L₃ (L₃.rest.length - 0) (by omega) = legVert L₃ L₃.rest.length (le_refl _) := by congr 1
          rw [hsub0, legVert_adj_iff_leaf L₃ hd3]
          constructor
          · rintro rfl
            by_cases hc1 : c' = 1
            · exact ⟨Sum.inl ⟨a, by omega⟩, ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, a, b, c', d]; omega⟩,
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · exact ⟨Sum.inr ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inl rfl,
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · rintro ⟨x', hx', rfl⟩
            rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hjc'⟩
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              have hc1 : c' = 1 := by omega
              have hi'a : i' = a := congrArg Fin.val hx'.1
              subst hi'a; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              have : j' = 1 := by omega
              subst this; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
        · rw [legVert_adj_iff_internal L₃ (by omega) (by omega)]
          constructor
          · rintro (rfl | rfl)
            · by_cases h1 : j = c' - 1
              · exact ⟨Sum.inl ⟨a, by omega⟩, ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, a, b, c', d]; omega⟩,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
              · exact ⟨Sum.inr ⟨⟨j + 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inl rfl,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · exact ⟨Sum.inr ⟨⟨j - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · rintro ⟨x', hx', rfl⟩
            rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hjc'⟩
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              have h1 : j = c' - 1 := by omega
              have hi'a : i' = a := congrArg Fin.val hx'.1
              subst hi'a; left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              rcases hx' with h | h
              · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
      · have hjgt : c' < j := by omega
        simp only [show ¬ j ≤ c' by omega, ↓reduceDIte]
        by_cases hjl : j = c' + d
        · subst hjl; simp only [show c' + d - c' = d by omega]
          rw [legVert_adj_iff_leaf L₄ hd4]
          constructor
          · rintro rfl
            by_cases hd1' : d = 1
            · exact ⟨Sum.inl ⟨a, by omega⟩, ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, a, b, c', d]; omega⟩,
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · exact ⟨Sum.inr ⟨⟨c' + d - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · rintro ⟨x', hx', rfl⟩
            rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hjc'⟩
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              have hd1' : d = 1 := by omega
              have hi'a : i' = a := congrArg Fin.val hx'.1
              subst hi'a; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              have : j' = c' + d - 1 := by omega
              subst this; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
        · rw [legVert_adj_iff_internal L₄ (by omega) (by omega)]
          constructor
          · rintro (rfl | rfl)
            · by_cases h1 : j = c' + 1
              · exact ⟨Sum.inl ⟨a, by omega⟩, ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, a, b, c', d]; omega⟩,
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
              · exact ⟨Sum.inr ⟨⟨j - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
                  by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
            · exact ⟨Sum.inr ⟨⟨j + 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩, Or.inl rfl,
                by dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)⟩
          · rintro ⟨x', hx', rfl⟩
            rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩, hjc'⟩
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              have h1 : j = c' + 1 := by omega
              have hi'a : i' = a := congrArg Fin.val hx'.1
              subst hi'a; left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
            · simp only [spider4Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
              rcases hx' with h | h
              · right; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
              · left; dsimp only [φ]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d] at *); omega)
  haveI : Nonempty (GlueVert (Fin (a + b + 1)) (Fin (c' + d + 1)) ⟨c', by omega⟩) :=
    ⟨Sum.inl ⟨0, by omega⟩⟩
  exact isoOfInjAdjIff hT.connected φ hinj hadj

/-- Helper: extract `[1]?` of a `takeUntil` walk from a vertex `x ≠ a` in `p.support`. -/
private lemma takeUntil_support_getElem_one {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {a b x : V} (p : T.Walk a b) (hm : x ∈ p.support) (hxa : x ≠ a) :
    (p.takeUntil x hm).support[1]? = p.support[1]? := by
  have hspec := Walk.take_spec p hm
  have h1 := congrArg (fun l : List V => l[1]?) (congrArg Walk.support hspec)
  have htl : 2 ≤ (p.takeUntil x hm).support.length := by
    cases htk : p.takeUntil x hm with
    | nil => exact absurd rfl hxa.symm
    | cons _ _ => simp
  rw [Walk.support_append, List.getElem?_append_left (by omega)] at h1
  exact h1

/-- Helper: build `doubleSpiderGraph a b r c' d ≃g T` from two branch vertices `u ≠ v`
with bridge leg `Lbr` from `u` to `v`, leaf legs `La, Lb` at `u`, and leaf legs `Lc, Ld` at `v`. -/
private abbrev dsLeaf (c' d r : ℕ) (hc' : 1 ≤ c') (hr : 1 ≤ r) :
    GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, Nat.zero_lt_succ r⟩ :=
  embedRight (⟨c', by omega⟩ : Fin (c' + d + 1)) (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1))

private noncomputable def dsPhi {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {u v wa wb wbr wc wd : V}
    (La : MaximalLeg T u wa) (Lb : MaximalLeg T u wb) (Lbr : MaximalLeg T u wbr)
    (Lc : MaximalLeg T v wc) (Ld : MaximalLeg T v wd) :
    GlueVert (Fin (La.rest.length + Lb.rest.length + 1))
      (GlueVert (Fin (Lc.rest.length + Ld.rest.length + 1)) (Fin (Lbr.rest.length + 1)) ⟨0, Nat.zero_lt_succ _⟩)
      (dsLeaf Lc.rest.length Ld.rest.length Lbr.rest.length Lc.len_pos Lbr.len_pos) → V
  | Sum.inl i =>
    if h : i.1 ≤ La.rest.length then legVert La (La.rest.length - i.1) (by omega)
    else legVert Lb (i.1 - La.rest.length) (by omega)
  | Sum.inr ⟨Sum.inl j, _⟩ =>
    if h : j.1 ≤ Lc.rest.length then legVert Lc (Lc.rest.length - j.1) (by omega)
    else legVert Ld (j.1 - Lc.rest.length) (by omega)
  | Sum.inr ⟨Sum.inr ⟨k, _⟩, _⟩ => legVert Lbr (Lbr.rest.length - k.1) (by omega)

private lemma ds_hadj_u {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u v : V) (huv : u ≠ v)
    (wa wb wbr wc wd : V)
    (hdeg_u : T.degree u = 3) (hdeg_v : T.degree v = 3)
    (hab : wa ≠ wb) (habr : wa ≠ wbr) (hbbr : wb ≠ wbr)
    (hcd : wc ≠ wd)
    (hwa : T.Adj u wa) (hwb : T.Adj u wb) (hwbr : T.Adj u wbr)
    (hwc : T.Adj v wc) (hwd : T.Adj v wd)
    (La : MaximalLeg T u wa) (Lb : MaximalLeg T u wb) (Lbr : MaximalLeg T u wbr)
    (Lc : MaximalLeg T v wc) (Ld : MaximalLeg T v wd)
    (hbr_end : Lbr.e = v)
    (hprev_ne_c : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wc)
    (hprev_ne_d : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wd)
    (hda : T.degree La.e = 1) (hdb : T.degree Lb.e = 1)
    (hdc : T.degree Lc.e = 1) (hdd : T.degree Ld.e = 1)
    (i : ℕ) (hi : i < La.rest.length + Lb.rest.length + 1) (y : V) :
    T.Adj (dsPhi La Lb Lbr Lc Ld (Sum.inl ⟨i, hi⟩)) y ↔
      ∃ x', (doubleSpiderGraph La.rest.length Lb.rest.length Lbr.rest.length Lc.rest.length Ld.rest.length).Adj (Sum.inl ⟨i, hi⟩) x' ∧ y = dsPhi La Lb Lbr Lc Ld x' := by
  let a := La.rest.length
  let b := Lb.rest.length
  let r := Lbr.rest.length
  let c' := Lc.rest.length
  let d := Ld.rest.length
  have ha : 1 ≤ a := La.len_pos
  have hb : 1 ≤ b := Lb.len_pos
  have hr : 1 ≤ r := Lbr.len_pos
  have hc' : 1 ≤ c' := Lc.len_pos
  have hd : 1 ≤ d := Ld.len_pos
  let vprev := legVert Lbr (r - 1) (by omega)
  have hprev_adj_v : T.Adj v vprev := by
    have := legVert_adj_pred Lbr (show r - 1 < r by omega)
    have heq : legVert Lbr (r - 1 + 1) (by omega) = v :=
      (show legVert Lbr (r - 1 + 1) (by omega) = legVert Lbr r (le_refl _) by congr 1; omega).trans
        ((legVert_last_eq Lbr).trans hbr_end)
    rw [heq] at this
    exact this.symm
  have hnb_u : ∀ y : V, T.Adj u y ↔ y = wa ∨ y = wb ∨ y = wbr := by
    have hsub : ({wa, wb, wbr} : Finset V) ⊆ T.neighborFinset u := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wa, wb, wbr} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, habr]), Finset.card_pair hbbr]
    have heq : ({wa, wb, wbr} : Finset V) = T.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_u])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  have hnb_v : ∀ y : V, T.Adj v y ↔ y = wc ∨ y = wd ∨ y = vprev := by
    have hsub : ({wc, wd, vprev} : Finset V) ⊆ T.neighborFinset v := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wc, wd, vprev} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, show wc ≠ vprev from hprev_ne_c.symm]),
          Finset.card_pair hprev_ne_d.symm]
    have heq : ({wc, wd, vprev} : Finset V) = T.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_v])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  let leaf_r : GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩ :=
    dsLeaf c' d r hc' hr
  have hleaf_eq : leaf_r = Sum.inr ⟨⟨r, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩ := by
    dsimp only [leaf_r, dsLeaf, embedRight]; exact dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  let Vd := GlueVert (Fin (a + b + 1)) (GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩) leaf_r
  let φ : Vd → V := dsPhi La Lb Lbr Lc Ld
  dsimp only [φ, dsPhi]
  by_cases hi_a : i = a
  · subst hi_a
    dsimp only [a]; simp only [le_refl, ↓reduceDIte, Nat.sub_self, legVert_zero_eq, hnb_u]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Sum.inl ⟨a - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
      · exact ⟨Sum.inl ⟨a + 1, by omega⟩, Or.inl (by first | rfl | (dsimp only; omega) | omega),
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
      · by_cases hr1 : r = 1
        · refine ⟨Sum.inr ⟨Sum.inl ⟨c', by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩,
            ⟨rfl, by
              change (spider3Graph c' d r).Adj (embedRight (⟨c', by omega⟩ : Fin (c' + d + 1)) (⟨0, by omega⟩ : Fin (r + 1)) (⟨r, by omega⟩ : Fin (r + 1))) (Sum.inl ⟨c', by omega⟩)
              dsimp only [spider3Graph, glueGraph, embedRight]
              rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
              exact ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, c', d, r]; omega⟩⟩, ?_⟩
          dsimp only [φ, dsPhi, c']; rw [dif_pos (le_refl Lc.rest.length)]; simp only [Nat.sub_self, legVert_zero_eq]
          have hk_eq : (1 : ℕ) = Lbr.rest.length := by dsimp only [r] at *; omega
          exact (legVert_one_eq Lbr).symm.trans ((legVert_eq_of_eq Lbr hk_eq).trans ((legVert_last_eq Lbr).trans hbr_end))
        · refine ⟨Sum.inr ⟨Sum.inr ⟨⟨r - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩,
            by change _ ≠ leaf_r; rw [hleaf_eq]; intro h; have hv := congrArg (fun t : {y : Fin (r + 1) // y ≠ _} => t.1.1) (Sum.inr.inj h); dsimp only at hv; omega⟩,
            ⟨rfl, by
              change (spider3Graph c' d r).Adj (embedRight (⟨c', by omega⟩ : Fin (c' + d + 1)) (⟨0, by omega⟩ : Fin (r + 1)) (⟨r, by omega⟩ : Fin (r + 1))) (Sum.inr ⟨⟨r - 1, by omega⟩, _⟩)
              dsimp only [spider3Graph, glueGraph, embedRight, GracefulH2Main.pathGraph]
              rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
              dsimp only [c', d, r] at *; omega⟩, ?_⟩
          dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
    · rintro ⟨x', hx', rfl⟩
      rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩ | ⟨⟨k', hk'⟩, hk0'⟩, hxne'⟩
      · simp only [doubleSpiderGraph, glueGraph, GracefulH2Main.pathGraph] at hx'
        rcases hx' with h | h
        · right; left; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
        · left; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
      · change (glueGraph (GracefulH2Main.pathGraph (a + b)) (spider3Graph c' d r) ⟨a, _⟩ leaf_r).Adj _ _ at hx'
        dsimp only [glueGraph] at hx'; rw [hleaf_eq] at hx'; dsimp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
        have hjc' : j' = c' := congrArg Fin.val hx'.2.1
        have hr1 : r = 1 := by omega
        right; right; subst hjc'
        dsimp only [φ, dsPhi, c']; rw [dif_pos (le_refl Lc.rest.length)]; simp only [Nat.sub_self, legVert_zero_eq]
        have : wbr = v :=
          (legVert_one_eq Lbr).symm.trans ((legVert_eq_of_eq Lbr (by dsimp only [r] at *; omega)).trans ((legVert_last_eq Lbr).trans hbr_end))
        exact this.symm
      · change (glueGraph (GracefulH2Main.pathGraph (a + b)) (spider3Graph c' d r) ⟨a, _⟩ leaf_r).Adj _ _ at hx'
        dsimp only [glueGraph] at hx'; rw [hleaf_eq] at hx'; dsimp only [spider3Graph, glueGraph, GracefulH2Main.pathGraph] at hx'
        have hne0 : k' ≠ 0 := fun h => hk0' (Fin.ext h)
        have hner : k' ≠ r := fun h => hxne' (by change Sum.inr _ = leaf_r; rw [hleaf_eq]; exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; exact h))))
        have hkval : k' = r - 1 := by omega
        right; right; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
  · by_cases hi_lt : i < a
    · simp only [show i ≤ La.rest.length by dsimp only [a] at *; omega, ↓reduceDIte]
      by_cases hi0 : i = 0
      · subst hi0; have hsub0 : legVert La (La.rest.length - 0) (by omega) = legVert La La.rest.length (le_refl _) := by congr 1
        rw [hsub0, legVert_adj_iff_leaf La hda]
        constructor
        · rintro rfl; exact ⟨Sum.inl ⟨1, by omega⟩, Or.inl rfl, by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
          · simp only [doubleSpiderGraph, glueGraph, GracefulH2Main.pathGraph] at hx'
            have : i' = 1 := by omega
            subst this; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [legVert_adj_iff_internal La (by omega) (by omega)]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Sum.inl ⟨i + 1, by omega⟩, Or.inl rfl,
              by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
          · exact ⟨Sum.inl ⟨i - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
          · simp only [doubleSpiderGraph, glueGraph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · left; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · right; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · have hia : a < i := by omega
      simp only [show ¬ i ≤ La.rest.length by dsimp only [a] at *; omega, ↓reduceDIte]
      by_cases hil : i = a + b
      · subst hil; simp only [show a + b - La.rest.length = b by dsimp only [a]; omega]
        rw [legVert_adj_iff_leaf Lb hdb]
        constructor
        · rintro rfl
          refine ⟨Sum.inl ⟨a + b - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
          by_cases hb1 : b = 1
          · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
          · simp only [doubleSpiderGraph, glueGraph, GracefulH2Main.pathGraph] at hx'
            have : i' = a + b - 1 := by omega
            subst this
            by_cases hb1 : b = 1
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [legVert_adj_iff_internal Lb (by omega) (by omega)]
        constructor
        · rintro (rfl | rfl)
          · refine ⟨Sum.inl ⟨i - 1, by omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
            by_cases hi1 : i = a + 1
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · exact ⟨Sum.inl ⟨i + 1, by omega⟩, Or.inl rfl,
              by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨i', hi'⟩ | ⟨_, _⟩
          · simp only [doubleSpiderGraph, glueGraph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · right; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · left
              by_cases hi1 : i = a + 1
              · subst hi1; have hi'_eq : i' = a := by dsimp only [a, b, c', d, r] at *; omega
                subst hi'_eq; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
              · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)


private lemma ds_hadj_v {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u v : V) (huv : u ≠ v)
    (wa wb wbr wc wd : V)
    (hdeg_u : T.degree u = 3) (hdeg_v : T.degree v = 3)
    (hab : wa ≠ wb) (habr : wa ≠ wbr) (hbbr : wb ≠ wbr)
    (hcd : wc ≠ wd)
    (hwa : T.Adj u wa) (hwb : T.Adj u wb) (hwbr : T.Adj u wbr)
    (hwc : T.Adj v wc) (hwd : T.Adj v wd)
    (La : MaximalLeg T u wa) (Lb : MaximalLeg T u wb) (Lbr : MaximalLeg T u wbr)
    (Lc : MaximalLeg T v wc) (Ld : MaximalLeg T v wd)
    (hbr_end : Lbr.e = v)
    (hprev_ne_c : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wc)
    (hprev_ne_d : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wd)
    (hda : T.degree La.e = 1) (hdb : T.degree Lb.e = 1)
    (hdc : T.degree Lc.e = 1) (hdd : T.degree Ld.e = 1)
    (j : ℕ) (hj : j < Lc.rest.length + Ld.rest.length + 1)
    (hxne : Sum.inl ⟨j, hj⟩ ≠ dsLeaf Lc.rest.length Ld.rest.length Lbr.rest.length Lc.len_pos Lbr.len_pos) (y : V) :
    T.Adj (dsPhi La Lb Lbr Lc Ld (Sum.inr ⟨Sum.inl ⟨j, hj⟩, hxne⟩)) y ↔
      ∃ x', (doubleSpiderGraph La.rest.length Lb.rest.length Lbr.rest.length Lc.rest.length Ld.rest.length).Adj (Sum.inr ⟨Sum.inl ⟨j, hj⟩, hxne⟩) x' ∧ y = dsPhi La Lb Lbr Lc Ld x' := by
  let a := La.rest.length
  let b := Lb.rest.length
  let r := Lbr.rest.length
  let c' := Lc.rest.length
  let d := Ld.rest.length
  have ha : 1 ≤ a := La.len_pos
  have hb : 1 ≤ b := Lb.len_pos
  have hr : 1 ≤ r := Lbr.len_pos
  have hc' : 1 ≤ c' := Lc.len_pos
  have hd : 1 ≤ d := Ld.len_pos
  let vprev := legVert Lbr (r - 1) (by omega)
  have hprev_adj_v : T.Adj v vprev := by
    have := legVert_adj_pred Lbr (show r - 1 < r by omega)
    have heq : legVert Lbr (r - 1 + 1) (by omega) = v :=
      (show legVert Lbr (r - 1 + 1) (by omega) = legVert Lbr r (le_refl _) by congr 1; omega).trans
        ((legVert_last_eq Lbr).trans hbr_end)
    rw [heq] at this
    exact this.symm
  have hnb_u : ∀ y : V, T.Adj u y ↔ y = wa ∨ y = wb ∨ y = wbr := by
    have hsub : ({wa, wb, wbr} : Finset V) ⊆ T.neighborFinset u := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wa, wb, wbr} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, habr]), Finset.card_pair hbbr]
    have heq : ({wa, wb, wbr} : Finset V) = T.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_u])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  have hnb_v : ∀ y : V, T.Adj v y ↔ y = wc ∨ y = wd ∨ y = vprev := by
    have hsub : ({wc, wd, vprev} : Finset V) ⊆ T.neighborFinset v := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wc, wd, vprev} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, show wc ≠ vprev from hprev_ne_c.symm]),
          Finset.card_pair hprev_ne_d.symm]
    have heq : ({wc, wd, vprev} : Finset V) = T.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_v])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  let leaf_r : GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩ :=
    dsLeaf c' d r hc' hr
  have hleaf_eq : leaf_r = Sum.inr ⟨⟨r, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩ := by
    dsimp only [leaf_r, dsLeaf, embedRight]; exact dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  let Vd := GlueVert (Fin (a + b + 1)) (GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩) leaf_r
  let φ : Vd → V := dsPhi La Lb Lbr Lc Ld
  -- on v, Lc, or Ld
  dsimp only [φ, dsPhi]
  by_cases hj_c : j = c'
  · subst hj_c
    dsimp only [c']; simp only [le_refl, ↓reduceDIte, Nat.sub_self, legVert_zero_eq, hnb_v]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Sum.inr ⟨Sum.inl ⟨c' - 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
      · exact ⟨Sum.inr ⟨Sum.inl ⟨c' + 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inl (by first | rfl | (dsimp only; omega) | omega),
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
      · by_cases hr1 : r = 1
        · refine ⟨Sum.inl ⟨a, by omega⟩,
            ⟨rfl, by
              change (spider3Graph c' d r).Adj (Sum.inl ⟨c', by omega⟩) (embedRight (⟨c', by omega⟩ : Fin (c' + d + 1)) (⟨0, by omega⟩ : Fin (r + 1)) (⟨r, by omega⟩ : Fin (r + 1)))
              dsimp only [spider3Graph, glueGraph, embedRight, GracefulH2Main.pathGraph]
              rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
              exact ⟨rfl, by dsimp only [GracefulH2Main.pathGraph, c', d, r]; omega⟩⟩, ?_⟩
          dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
        · refine ⟨Sum.inr ⟨Sum.inr ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩,
            by change _ ≠ leaf_r; rw [hleaf_eq]; intro h; have hv := congrArg (fun t : {y : Fin (r + 1) // y ≠ _} => t.1.1) (Sum.inr.inj h); dsimp only at hv; omega⟩,
            ⟨rfl, Or.inl (by first | rfl | (dsimp only; omega) | omega)⟩, ?_⟩
          rfl
    · rintro ⟨x', hx', rfl⟩
      rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩ | ⟨⟨k', hk'⟩, hk0'⟩, hxne'⟩
      · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, embedRight, GracefulH2Main.pathGraph] at hx'
        rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hx'
        have hi'a : i' = a := congrArg Fin.val hx'.1
        have hr1 : r = 1 := by dsimp only [a, b, c', d, r] at *; omega
        right; right; subst hi'a
        dsimp only [φ, dsPhi, a]; rw [dif_pos (le_refl La.rest.length)]; simp only [Nat.sub_self, legVert_zero_eq]
        exact (legVert_eq_c_of_eq_zero Lbr (by dsimp only [r] at *; omega)).symm
      · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
        rcases hx' with h | h
        · right; left; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
        · left; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
      · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
        have hk1 : k' = 1 := by omega
        right; right; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
  · by_cases hj_lt : j < c'
    · simp only [show j ≤ Lc.rest.length by dsimp only [c'] at *; omega, ↓reduceDIte]
      by_cases hj0 : j = 0
      · subst hj0; have hsub0 : legVert Lc (Lc.rest.length - 0) (by omega) = legVert Lc Lc.rest.length (le_refl _) := by congr 1
        rw [hsub0, legVert_adj_iff_leaf Lc hdc]
        constructor
        · rintro rfl; exact ⟨Sum.inr ⟨Sum.inl ⟨1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inl rfl,
            by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨_, _⟩ | ⟨⟨j', hj'⟩ | ⟨_, _⟩, _⟩
          · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, embedRight] at hx'
            rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hx'
            have h_eq : 0 = c' := congrArg Fin.val hx'.2.1
            dsimp only [a, b, c', d, r] at *; omega
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
            have : j' = 1 := by omega
            subst this; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [legVert_adj_iff_internal Lc (by omega) (by omega)]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Sum.inr ⟨Sum.inl ⟨j + 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inl rfl,
              by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
          · exact ⟨Sum.inr ⟨Sum.inl ⟨j - 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
              by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨_, _⟩ | ⟨⟨j', hj'⟩ | ⟨_, _⟩, _⟩
          · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, embedRight] at hx'
            rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hx'
            have h_eq : j = c' := congrArg Fin.val hx'.2.1
            dsimp only [a, b, c', d, r] at *; omega
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · left; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · right; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · have hjgt : c' < j := by omega
      simp only [show ¬ j ≤ Lc.rest.length by dsimp only [c'] at *; omega, ↓reduceDIte]
      by_cases hjl : j = c' + d
      · subst hjl; simp only [show c' + d - Lc.rest.length = d by dsimp only [c']; omega]
        rw [legVert_adj_iff_leaf Ld hdd]
        constructor
        · rintro rfl
          refine ⟨Sum.inr ⟨Sum.inl ⟨c' + d - 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
          by_cases hd1' : d = 1
          · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨_, _⟩ | ⟨⟨j', hj'⟩ | ⟨_, _⟩, _⟩
          · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, embedRight] at hx'
            rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hx'
            have h_eq : c' + d = c' := congrArg Fin.val hx'.2.1
            dsimp only [a, b, c', d, r] at *; omega
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
            have : j' = c' + d - 1 := by omega
            subst this
            by_cases hd1' : d = 1
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [legVert_adj_iff_internal Ld (by omega) (by omega)]
        constructor
        · rintro (rfl | rfl)
          · refine ⟨Sum.inr ⟨Sum.inl ⟨j - 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega), ?_⟩
            by_cases h1 : j = c' + 1
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · exact ⟨Sum.inr ⟨Sum.inl ⟨j + 1, by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩, Or.inl rfl,
              by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
        · rintro ⟨x', hx', rfl⟩
          rcases x' with ⟨_, _⟩ | ⟨⟨j', hj'⟩ | ⟨_, _⟩, _⟩
          · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, embedRight] at hx'
            rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hx'
            have h_eq : j = c' := congrArg Fin.val hx'.2.1
            dsimp only [a, b, c', d, r] at *; omega
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
            rcases hx' with h | h
            · right; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
            · left
              by_cases h1 : j = c' + 1
              · subst h1; have hj'_eq : j' = c' := by dsimp only [a, b, c', d, r] at *; omega
                subst hj'_eq; dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
              · dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)
          · simp only [doubleSpiderGraph, glueGraph, spider3Graph] at hx'
            exact absurd hx'.1 (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)


private lemma ds_hadj_br {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u v : V) (huv : u ≠ v)
    (wa wb wbr wc wd : V)
    (hdeg_u : T.degree u = 3) (hdeg_v : T.degree v = 3)
    (hab : wa ≠ wb) (habr : wa ≠ wbr) (hbbr : wb ≠ wbr)
    (hcd : wc ≠ wd)
    (hwa : T.Adj u wa) (hwb : T.Adj u wb) (hwbr : T.Adj u wbr)
    (hwc : T.Adj v wc) (hwd : T.Adj v wd)
    (La : MaximalLeg T u wa) (Lb : MaximalLeg T u wb) (Lbr : MaximalLeg T u wbr)
    (Lc : MaximalLeg T v wc) (Ld : MaximalLeg T v wd)
    (hbr_end : Lbr.e = v)
    (hprev_ne_c : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wc)
    (hprev_ne_d : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wd)
    (hda : T.degree La.e = 1) (hdb : T.degree Lb.e = 1)
    (hdc : T.degree Lc.e = 1) (hdd : T.degree Ld.e = 1)
    (k : ℕ) (hk : k < Lbr.rest.length + 1) (hk0 : (⟨k, hk⟩ : Fin (Lbr.rest.length + 1)) ≠ ⟨0, Nat.zero_lt_succ _⟩)
    (hxne : Sum.inr ⟨⟨k, hk⟩, hk0⟩ ≠ dsLeaf Lc.rest.length Ld.rest.length Lbr.rest.length Lc.len_pos Lbr.len_pos) (y : V) :
    T.Adj (dsPhi La Lb Lbr Lc Ld (Sum.inr ⟨Sum.inr ⟨⟨k, hk⟩, hk0⟩, hxne⟩)) y ↔
      ∃ x', (doubleSpiderGraph La.rest.length Lb.rest.length Lbr.rest.length Lc.rest.length Ld.rest.length).Adj (Sum.inr ⟨Sum.inr ⟨⟨k, hk⟩, hk0⟩, hxne⟩) x' ∧ y = dsPhi La Lb Lbr Lc Ld x' := by
  let a := La.rest.length
  let b := Lb.rest.length
  let r := Lbr.rest.length
  let c' := Lc.rest.length
  let d := Ld.rest.length
  have ha : 1 ≤ a := La.len_pos
  have hb : 1 ≤ b := Lb.len_pos
  have hr : 1 ≤ r := Lbr.len_pos
  have hc' : 1 ≤ c' := Lc.len_pos
  have hd : 1 ≤ d := Ld.len_pos
  let vprev := legVert Lbr (r - 1) (by omega)
  have hprev_adj_v : T.Adj v vprev := by
    have := legVert_adj_pred Lbr (show r - 1 < r by omega)
    have heq : legVert Lbr (r - 1 + 1) (by omega) = v :=
      (show legVert Lbr (r - 1 + 1) (by omega) = legVert Lbr r (le_refl _) by congr 1; omega).trans
        ((legVert_last_eq Lbr).trans hbr_end)
    rw [heq] at this
    exact this.symm
  have hnb_u : ∀ y : V, T.Adj u y ↔ y = wa ∨ y = wb ∨ y = wbr := by
    have hsub : ({wa, wb, wbr} : Finset V) ⊆ T.neighborFinset u := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wa, wb, wbr} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, habr]), Finset.card_pair hbbr]
    have heq : ({wa, wb, wbr} : Finset V) = T.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_u])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  have hnb_v : ∀ y : V, T.Adj v y ↔ y = wc ∨ y = wd ∨ y = vprev := by
    have hsub : ({wc, wd, vprev} : Finset V) ⊆ T.neighborFinset v := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wc, wd, vprev} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, show wc ≠ vprev from hprev_ne_c.symm]),
          Finset.card_pair hprev_ne_d.symm]
    have heq : ({wc, wd, vprev} : Finset V) = T.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_v])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  let leaf_r : GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩ :=
    dsLeaf c' d r hc' hr
  have hleaf_eq : leaf_r = Sum.inr ⟨⟨r, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩ := by
    dsimp only [leaf_r, dsLeaf, embedRight]; exact dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  let Vd := GlueVert (Fin (a + b + 1)) (GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩) leaf_r
  let φ : Vd → V := dsPhi La Lb Lbr Lc Ld
  -- on strictly internal bridge vertex (1 ≤ k < r)
  have hkpos : 1 ≤ k := by have : k ≠ 0 := fun h => hk0 (Fin.ext h); omega
  have hklt : k < r := by by_contra h; apply hxne; change Sum.inr _ = leaf_r; rw [hleaf_eq]; exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only [r] at *; omega)))
  dsimp only [φ, dsPhi]
  rw [legVert_adj_iff_internal Lbr (by omega) (by omega)]
  constructor
  · rintro (rfl | rfl)
    · by_cases hk_top : k = r - 1
      · exact ⟨Sum.inl ⟨a, by omega⟩,
          ⟨rfl, by
            change (spider3Graph c' d r).Adj (Sum.inr ⟨⟨k, hk⟩, hk0⟩) (embedRight (⟨c', by omega⟩ : Fin (c' + d + 1)) (⟨0, by omega⟩ : Fin (r + 1)) (⟨r, by omega⟩ : Fin (r + 1)))
            dsimp only [spider3Graph, glueGraph, embedRight, GracefulH2Main.pathGraph]
            rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
            exact Or.inl (by dsimp only [a, b, c', d, r] at *; omega)⟩,
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
      · exact ⟨Sum.inr ⟨Sum.inr ⟨⟨k + 1, by omega⟩, by simp [Fin.ext_iff]⟩,
          by change _ ≠ leaf_r; rw [hleaf_eq]; intro h; have hv := congrArg (fun t : {y : Fin (r + 1) // y ≠ _} => t.1.1) (Sum.inr.inj h); dsimp only at hv; omega⟩, Or.inl rfl,
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
    · by_cases hk1 : k = 1
      · exact ⟨Sum.inr ⟨Sum.inl ⟨c', by omega⟩, by change Sum.inl _ ≠ leaf_r; rw [hleaf_eq]; intro h; cases h⟩,
          ⟨rfl, by
            dsimp only [GracefulH2Main.pathGraph]
            dsimp only [a, b, c', d, r] at *; omega⟩,
          by
            dsimp only [φ, dsPhi, c']; rw [dif_pos (le_refl Lc.rest.length)]; simp only [Nat.sub_self, legVert_zero_eq]
            have hk_eq : r - k + 1 = Lbr.rest.length := by dsimp only [r] at *; omega
            exact (legVert_eq_of_eq Lbr hk_eq).trans ((legVert_last_eq Lbr).trans hbr_end)⟩
      · exact ⟨Sum.inr ⟨Sum.inr ⟨⟨k - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩,
          by change _ ≠ leaf_r; rw [hleaf_eq]; intro h; have hv := congrArg (fun t : {y : Fin (r + 1) // y ≠ _} => t.1.1) (Sum.inr.inj h); dsimp only at hv; omega⟩, Or.inr (by first | rfl | (dsimp only; omega) | omega),
          by dsimp only [φ, dsPhi]; (try split_ifs) <;> first | rfl | (exact legVert_eq_of_eq _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_legVert_of_zero _ _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega) (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_w_of_eq_one _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exact legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)) | (exact (legVert_eq_c_of_eq_zero _ (by (try dsimp only [a, b, c', d, r] at *); (try simp only [Fin.val_mk] at *); first | rfl | omega)).symm) | (exfalso; (try dsimp only [a, b, c', d, r] at *); omega)⟩
  · rintro ⟨x', hx', rfl⟩
    rcases x' with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩ | ⟨⟨k', hk'⟩, hk0'⟩, hxne'⟩
    · dsimp only [doubleSpiderGraph, glueGraph, spider3Graph, embedRight, GracefulH2Main.pathGraph] at hx'
      rw [dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] at hx'
      have hi'a : i' = a := congrArg Fin.val hx'.1
      have hkt : k = r - 1 := by dsimp only [a, b, c', d, r] at *; omega
      left; subst hi'a
      dsimp only [φ, dsPhi, a]; rw [dif_pos (le_refl La.rest.length)]; simp only [Nat.sub_self, legVert_zero_eq]
      have hk_eq : r - k - 1 = 0 := by dsimp only [r] at *; omega
      exact ((legVert_eq_of_eq Lbr hk_eq).trans (legVert_zero_eq Lbr)).symm
    · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
      have hj'c : j' = c' := congrArg Fin.val hx'.1
      have hk1 : k = 1 := by dsimp only [a, b, c', d, r] at *; omega
      right; subst hj'c
      dsimp only [φ, dsPhi, c']; rw [dif_pos (le_refl Lc.rest.length)]; simp only [Nat.sub_self, legVert_zero_eq]
      have hk_eq : r - k + 1 = Lbr.rest.length := by dsimp only [r] at *; omega
      exact ((legVert_eq_of_eq Lbr hk_eq).trans ((legVert_last_eq Lbr).trans hbr_end)).symm
    · simp only [doubleSpiderGraph, glueGraph, spider3Graph, GracefulH2Main.pathGraph] at hx'
      rcases hx' with h | h
      · left; dsimp only [φ, dsPhi]
        have hk_eq : r - k' = r - k - 1 := by dsimp only [r] at *; omega
        exact legVert_eq_of_eq Lbr hk_eq
      · right; dsimp only [φ, dsPhi]
        have hk_eq : r - k' = r - k + 1 := by dsimp only [r] at *; omega
        exact legVert_eq_of_eq Lbr hk_eq


noncomputable def isoDoubleSpider {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u v : V) (huv : u ≠ v)
    (wa wb wbr wc wd : V)
    (hdeg_u : T.degree u = 3) (hdeg_v : T.degree v = 3)
    (hab : wa ≠ wb) (habr : wa ≠ wbr) (hbbr : wb ≠ wbr)
    (hcd : wc ≠ wd)
    (hwa : T.Adj u wa) (hwb : T.Adj u wb) (hwbr : T.Adj u wbr)
    (hwc : T.Adj v wc) (hwd : T.Adj v wd)
    (La : MaximalLeg T u wa) (Lb : MaximalLeg T u wb) (Lbr : MaximalLeg T u wbr)
    (Lc : MaximalLeg T v wc) (Ld : MaximalLeg T v wd)
    (hbr_end : Lbr.e = v)
    (hprev_ne_c : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wc)
    (hprev_ne_d : legVert Lbr (Lbr.rest.length - 1) (by omega) ≠ wd)
    (hda : T.degree La.e = 1) (hdb : T.degree Lb.e = 1)
    (hdc : T.degree Lc.e = 1) (hdd : T.degree Ld.e = 1) :
    doubleSpiderGraph La.rest.length Lb.rest.length Lbr.rest.length Lc.rest.length Ld.rest.length ≃g T := by
  let a := La.rest.length
  let b := Lb.rest.length
  let r := Lbr.rest.length
  let c' := Lc.rest.length
  let d := Ld.rest.length
  have ha : 1 ≤ a := La.len_pos
  have hb : 1 ≤ b := Lb.len_pos
  have hr : 1 ≤ r := Lbr.len_pos
  have hc' : 1 ≤ c' := Lc.len_pos
  have hd : 1 ≤ d := Ld.len_pos
  let vprev := legVert Lbr (r - 1) (by omega)
  have hprev_adj_v : T.Adj v vprev := by
    have := legVert_adj_pred Lbr (show r - 1 < r by omega)
    have heq : legVert Lbr (r - 1 + 1) (by omega) = v :=
      (show legVert Lbr (r - 1 + 1) (by omega) = legVert Lbr r (le_refl _) by congr 1; omega).trans
        ((legVert_last_eq Lbr).trans hbr_end)
    rw [heq] at this
    exact this.symm
  have hnb_u : ∀ y : V, T.Adj u y ↔ y = wa ∨ y = wb ∨ y = wbr := by
    have hsub : ({wa, wb, wbr} : Finset V) ⊆ T.neighborFinset u := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wa, wb, wbr} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, habr]), Finset.card_pair hbbr]
    have heq : ({wa, wb, wbr} : Finset V) = T.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_u])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  have hnb_v : ∀ y : V, T.Adj v y ↔ y = wc ∨ y = wd ∨ y = vprev := by
    have hsub : ({wc, wd, vprev} : Finset V) ⊆ T.neighborFinset v := by
      intro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard : ({wc, wd, vprev} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, show wc ≠ vprev from hprev_ne_c.symm]),
          Finset.card_pair hprev_ne_d.symm]
    have heq : ({wc, wd, vprev} : Finset V) = T.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hdeg_v])
    intro y; rw [← mem_neighborFinset, ← heq]; simp
  -- Reversed bridge walk `pbr : T.Walk v u`
  let pbr : T.Walk v u := (Lbr.q.copy rfl hbr_end).reverse
  have hpbr_sup : pbr.support = (u :: Lbr.rest).reverse := by
    simp [pbr, Lbr.hq_sup]
  have hpbr_path : pbr.IsPath := by
    rw [Walk.isPath_def, hpbr_sup, List.nodup_reverse]; exact Lbr.nodup
  have hpbr_one : pbr.support[1]? = some vprev := by
    have hlen_rev : (u :: Lbr.rest).reverse.length = r + 1 := by simp [r]
    rw [hpbr_sup, List.getElem?_eq_getElem (by omega), List.getElem_reverse]
    congr 1
    have hidx : (u :: Lbr.rest).length - 1 - 1 = r - 1 := by simp [r]
    rw [show vprev = (u :: Lbr.rest)[r - 1]'(by simp [r]) from legVert_eq_getElem Lbr (r - 1) (by omega)]
    congr 1
  -- Disjointness 1: legs at v (along w ≠ vprev) are disjoint from `u :: Lbr.rest`
  have hleg_v_not_br : ∀ {w : V} (Lw : MaximalLeg T v w), w ≠ vprev →
      ∀ x ∈ Lw.rest, x ∉ (u :: Lbr.rest) := by
    intro w Lw hwn x hx hxu
    have hxv : x ≠ v := fun h => (List.nodup_cons.mp Lw.nodup).1 (h ▸ hx)
    have hm1 : x ∈ Lw.q.support := by rw [Lw.hq_sup]; exact List.mem_cons_of_mem v hx
    have hm2 : x ∈ pbr.support := by rw [hpbr_sup, List.mem_reverse]; exact hxu
    have heq := (hT.existsUnique_path v x).unique (Lw.hq_path.takeUntil hm1) (hpbr_path.takeUntil hm2)
    have h1 := takeUntil_support_getElem_one Lw.q hm1 hxv
    have h2 := takeUntil_support_getElem_one pbr hm2 hxv
    have hl : Lw.q.support[1]? = some w := by
      rw [Lw.hq_sup, List.getElem?_cons_succ, List.getElem?_eq_getElem Lw.len_pos, Lw.getElem_zero]
    have hs : (Lw.q.takeUntil x hm1).support[1]? = (pbr.takeUntil x hm2).support[1]? :=
      congrArg (fun p : T.Walk v x => p.support[1]?) heq
    exact hwn (Option.some.inj (hl.symm.trans (h1.symm.trans (hs.trans (h2.trans hpbr_one)))))
  -- Disjointness 2: legs at u (along w₁ ≠ wbr) are disjoint from legs at v (along w₂ ≠ vprev)
  have hleg_u_v_disj : ∀ {w₁ w₂ : V} (L₁ : MaximalLeg T u w₁) (L₂ : MaximalLeg T v w₂),
      w₁ ≠ wbr → w₂ ≠ vprev → ∀ x ∈ L₁.rest, x ∈ L₂.rest → False := by
    intro w₁ w₂ L₁ L₂ h1n h2n x hx₁ hx₂
    have hxv : x ≠ v := fun h => (List.nodup_cons.mp L₂.nodup).1 (h ▸ hx₂)
    have hm₁ : x ∈ L₁.q.support := by rw [L₁.hq_sup]; exact List.mem_cons_of_mem u hx₁
    have hm₂ : x ∈ L₂.q.support := by rw [L₂.hq_sup]; exact List.mem_cons_of_mem v hx₂
    let p_cat : T.Walk v x := pbr.append (L₁.q.takeUntil x hm₁)
    have hcat_sup : p_cat.support = pbr.support ++ (L₁.q.takeUntil x hm₁).support.tail := by
      simp [p_cat, Walk.support_append]
    have htail_sub : ∀ z ∈ (L₁.q.takeUntil x hm₁).support.tail, z ∈ L₁.rest := by
      intro z hz
      have hspec := Walk.take_spec L₁.q hm₁
      have hsup : L₁.q.support = (L₁.q.takeUntil x hm₁).support ++ (L₁.q.dropUntil x hm₁).support.tail := by
        rw [← Walk.support_append]; exact (congrArg Walk.support hspec).symm
      have hmem_t : z ∈ (L₁.q.takeUntil x hm₁).support.tail := hz
      have hhead : (L₁.q.takeUntil x hm₁).support = u :: (L₁.q.takeUntil x hm₁).support.tail := by
        cases htk : L₁.q.takeUntil x hm₁ with | nil => rfl | cons _ _ => rfl
      have h' : u :: L₁.rest = u :: ((L₁.q.takeUntil x hm₁).support.tail ++ (L₁.q.dropUntil x hm₁).support.tail) := by
        rw [← L₁.hq_sup, hsup, hhead]; rfl
      rw [(List.cons.inj h').2]; exact List.mem_append_left _ hz
    have hcat_path : p_cat.IsPath := by
      rw [Walk.isPath_def, hcat_sup, List.nodup_append]
      refine ⟨hpbr_path.support_nodup, ((L₁.hq_path.takeUntil hm₁).support_nodup).tail, ?_⟩
      intro z hz1 z2 hz2 heq
      subst heq
      rw [hpbr_sup, List.mem_reverse] at hz1
      have hz_l1 : z ∈ L₁.rest := htail_sub z hz2
      rcases List.mem_cons.mp hz1 with rfl | hz_br
      · exact (List.nodup_cons.mp L₁.nodup).1 hz_l1
      · exact leg_disjoint_of_ne hT h1n L₁ Lbr hz_l1 hz_br
    have heq := (hT.existsUnique_path v x).unique hcat_path (L₂.hq_path.takeUntil hm₂)
    have hcat_one : p_cat.support[1]? = some vprev := by
      rw [hcat_sup, List.getElem?_append_left (by
        have hlen : pbr.support.length = r + 1 := by rw [hpbr_sup]; simp [r]
        omega), hpbr_one]
    have h2 := takeUntil_support_getElem_one L₂.q hm₂ hxv
    have h2_l : L₂.q.support[1]? = some w₂ := by
      rw [L₂.hq_sup, List.getElem?_cons_succ, List.getElem?_eq_getElem L₂.len_pos, L₂.getElem_zero]
    have hs : p_cat.support[1]? = (L₂.q.takeUntil x hm₂).support[1]? :=
      congrArg (fun p : T.Walk v x => p.support[1]?) heq
    exact h2n (Option.some.inj (h2_l.symm.trans (h2.symm.trans (hs.symm.trans hcat_one))))
  let leaf_r : GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩ :=
    dsLeaf c' d r hc' hr
  have hleaf_eq : leaf_r = Sum.inr ⟨⟨r, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩ := by
    dsimp only [leaf_r, dsLeaf, embedRight]; exact dif_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  let Vd := GlueVert (Fin (a + b + 1)) (GlueVert (Fin (c' + d + 1)) (Fin (r + 1)) ⟨0, by omega⟩) leaf_r
  let φ : Vd → V := dsPhi La Lb Lbr Lc Ld
  have hφ_in_u : ∀ (i : Fin (a + b + 1)),
      φ (Sum.inl i) = u ∧ i.1 = a ∨
      φ (Sum.inl i) ∈ La.rest ∧ i.1 < a ∨
      φ (Sum.inl i) ∈ Lb.rest ∧ a < i.1 := by
    intro ⟨i, hi⟩
    by_cases h1 : i = a
    · left; subst h1; exact ⟨by dsimp only [φ, dsPhi, a, c']; simp only [le_refl, ↓reduceDIte, Nat.sub_self, legVert_zero_eq], rfl⟩
    · by_cases h2 : i < a
      · right; left; exact ⟨(by dsimp only [φ, dsPhi]; rw [dif_pos (by omega)]; exact legVert_mem_rest La (by omega) (by omega)), h2⟩
      · right; right; exact ⟨(by dsimp only [φ, dsPhi]; rw [dif_neg (by omega)]; exact legVert_mem_rest Lb (by dsimp only [a, b] at *; omega) (by dsimp only [a, b] at *; omega)), by dsimp only [a, b] at *; omega⟩
  have hφ_in_v : ∀ (j : Fin (c' + d + 1)) (hj : Sum.inl j ≠ leaf_r),
      φ (Sum.inr ⟨Sum.inl j, hj⟩) = v ∧ j.1 = c' ∨
      φ (Sum.inr ⟨Sum.inl j, hj⟩) ∈ Lc.rest ∧ j.1 < c' ∨
      φ (Sum.inr ⟨Sum.inl j, hj⟩) ∈ Ld.rest ∧ c' < j.1 := by
    intro ⟨j, hj⟩ hjne
    by_cases h1 : j = c'
    · left; subst h1; exact ⟨by dsimp only [φ, dsPhi, a, c']; simp only [le_refl, ↓reduceDIte, Nat.sub_self, legVert_zero_eq], rfl⟩
    · by_cases h2 : j < c'
      · right; left; exact ⟨(by dsimp only [φ, dsPhi]; rw [dif_pos (by omega)]; exact legVert_mem_rest Lc (by omega) (by omega)), h2⟩
      · right; right; exact ⟨(by dsimp only [φ, dsPhi]; rw [dif_neg (by omega)]; exact legVert_mem_rest Ld (by dsimp only [c', d] at *; omega) (by dsimp only [c', d] at *; omega)), by dsimp only [c', d] at *; omega⟩
  have hφ_in_br : ∀ (k : Fin (r + 1)) (hk0 : k ≠ ⟨0, by omega⟩) (hkr : Sum.inr ⟨k, hk0⟩ ≠ leaf_r),
      1 ≤ k.1 ∧ k.1 < r ∧ φ (Sum.inr ⟨Sum.inr ⟨k, hk0⟩, hkr⟩) ∈ Lbr.rest ∧
      φ (Sum.inr ⟨Sum.inr ⟨k, hk0⟩, hkr⟩) ≠ v := by
    intro ⟨k, hk⟩ hk0 hkr
    have hkpos : 1 ≤ k := by have : k ≠ 0 := fun h => hk0 (Fin.ext h); omega
    have hklt : k < r := by
      by_contra h; apply hkr; rw [hleaf_eq]; exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only; omega)))
    refine ⟨hkpos, hklt, legVert_mem_rest Lbr (by dsimp only [r] at *; omega) (by dsimp only [r] at *; omega), ?_⟩
    intro hv
    have := legVert_inj Lbr (show r - k ≤ r by omega) (le_refl r) (hv.trans (hbr_end.symm.trans (legVert_last_eq Lbr).symm))
    omega
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hdisj_v_u : ∀ (i : Fin (a + b + 1)) (j : Fin (c' + d + 1)) (hjne : Sum.inl j ≠ leaf_r),
        φ (Sum.inl i) = φ (Sum.inr ⟨Sum.inl j, hjne⟩) → False := by
      intro i j hjne he
      rcases hφ_in_u i with ⟨hu1, _⟩ | ⟨ha1, _⟩ | ⟨hb1, _⟩ <;>
      rcases hφ_in_v j hjne with ⟨hv2, _⟩ | ⟨hc2, _⟩ | ⟨hd2, _⟩
      · exact huv (hu1.symm.trans (he.trans hv2))
      · exact hleg_v_not_br Lc hprev_ne_c.symm _ (by rwa [← hu1, he]) (List.mem_cons_self ..)
      · exact hleg_v_not_br Ld hprev_ne_d.symm _ (by rwa [← hu1, he]) (List.mem_cons_self ..)
      · exact leg_disjoint_of_ne hT habr La Lbr (by rw [← hv2, ← he]; exact ha1) (hbr_end ▸ Lbr.last_eq ▸ List.getLast_mem Lbr.rest_ne)
      · exact hleg_u_v_disj La Lc habr hprev_ne_c.symm _ ha1 (he ▸ hc2)
      · exact hleg_u_v_disj La Ld habr hprev_ne_d.symm _ ha1 (he ▸ hd2)
      · exact leg_disjoint_of_ne hT hbbr Lb Lbr (by rw [← hv2, ← he]; exact hb1) (hbr_end ▸ Lbr.last_eq ▸ List.getLast_mem Lbr.rest_ne)
      · exact hleg_u_v_disj Lb Lc hbbr hprev_ne_c.symm _ hb1 (he ▸ hc2)
      · exact hleg_u_v_disj Lb Ld hbbr hprev_ne_d.symm _ hb1 (he ▸ hd2)
    have hdisj_u_br : ∀ (i : Fin (a + b + 1)) (k : Fin (r + 1)) (hk0 : k ≠ ⟨0, by omega⟩) (hkr : Sum.inr ⟨k, hk0⟩ ≠ leaf_r),
        φ (Sum.inl i) = φ (Sum.inr ⟨Sum.inr ⟨k, hk0⟩, hkr⟩) → False := by
      intro i k hk0 hkr he
      obtain ⟨_, _, hbr, _⟩ := hφ_in_br k hk0 hkr
      rcases hφ_in_u i with ⟨hu1, _⟩ | ⟨ha1, _⟩ | ⟨hb1, _⟩
      · have hmem_eq : φ (Sum.inr ⟨Sum.inr ⟨k, hk0⟩, hkr⟩) = u := he.symm.trans hu1
        rw [hmem_eq] at hbr
        exact (List.nodup_cons.mp Lbr.nodup).1 hbr
      · exact leg_disjoint_of_ne hT habr La Lbr ha1 (he ▸ hbr)
      · exact leg_disjoint_of_ne hT hbbr Lb Lbr hb1 (he ▸ hbr)
    have hdisj_v_br : ∀ (j : Fin (c' + d + 1)) (hjne : Sum.inl j ≠ leaf_r) (k : Fin (r + 1)) (hk0 : k ≠ ⟨0, by omega⟩) (hkr : Sum.inr ⟨k, hk0⟩ ≠ leaf_r),
        φ (Sum.inr ⟨Sum.inl j, hjne⟩) = φ (Sum.inr ⟨Sum.inr ⟨k, hk0⟩, hkr⟩) → False := by
      intro j hjne k hk0 hkr he
      obtain ⟨_, _, hbr, hne_v⟩ := hφ_in_br k hk0 hkr
      rcases hφ_in_v j hjne with ⟨hv1, _⟩ | ⟨hc1, _⟩ | ⟨hd1, _⟩
      · exact hne_v (he.symm.trans hv1)
      · exact hleg_v_not_br Lc hprev_ne_c.symm _ hc1 (List.mem_cons_of_mem u (he ▸ hbr))
      · exact hleg_v_not_br Ld hprev_ne_d.symm _ hd1 (List.mem_cons_of_mem u (he ▸ hbr))
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩ | ⟨k, hk0⟩, hxne⟩ <;>
    rcases y with ⟨i', hi'⟩ | ⟨⟨j', hj'⟩ | ⟨k', hk0'⟩, hyne⟩
    · dsimp only [φ, dsPhi] at hxy
      by_cases h1 : i ≤ a <;> by_cases h2 : i' ≤ a <;> simp only [show i ≤ La.rest.length ↔ i ≤ a from Iff.rfl, show i' ≤ La.rest.length ↔ i' ≤ a from Iff.rfl, h1, h2, ↓reduceDIte] at hxy
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; have := legVert_inj La _ _ hxy; omega))
      · by_cases hi_a : i = a
        · subst hi_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start Lb (by omega) hxy)
        · exact absurd hxy (fun h => leg_disjoint_of_ne hT hab La Lb
            (legVert_mem_rest La (k := a - i) (by dsimp only [a, b] at *; omega) (by dsimp only [a, b] at *; omega)) (by rw [h]; exact legVert_mem_rest Lb (k := i' - a) (by dsimp only [a, b] at *; omega) (by dsimp only [a, b] at *; omega)))
      · by_cases hi'_a : i' = a
        · subst hi'_a; dsimp only [a] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start Lb (by omega) hxy.symm)
        · exact absurd hxy.symm (fun h => leg_disjoint_of_ne hT hab La Lb
            (legVert_mem_rest La (k := a - i') (by dsimp only [a, b] at *; omega) (by dsimp only [a, b] at *; omega)) (by rw [h]; exact legVert_mem_rest Lb (k := i - a) (by dsimp only [a, b] at *; omega) (by dsimp only [a, b] at *; omega)))
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; have := legVert_inj Lb _ _ hxy; omega))
    · exact absurd hxy (hdisj_v_u _ _ hyne)
    · exact absurd hxy (hdisj_u_br _ _ hk0' hyne)
    · exact absurd hxy.symm (hdisj_v_u _ _ hxne)
    · dsimp only [φ, dsPhi] at hxy
      by_cases h1 : j ≤ c' <;> by_cases h2 : j' ≤ c' <;> simp only [show j ≤ Lc.rest.length ↔ j ≤ c' from Iff.rfl, show j' ≤ Lc.rest.length ↔ j' ≤ c' from Iff.rfl, h1, h2, ↓reduceDIte] at hxy
      · exact congrArg Sum.inr (Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp only [c', d] at *; have := legVert_inj Lc _ _ hxy; omega))))
      · by_cases hj_c : j = c'
        · subst hj_c; dsimp only [c'] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start Ld (by omega) hxy)
        · exact absurd hxy (fun h => leg_disjoint_of_ne hT hcd Lc Ld
            (legVert_mem_rest Lc (k := c' - j) (by dsimp only [c', d] at *; omega) (by dsimp only [c', d] at *; omega)) (by rw [h]; exact legVert_mem_rest Ld (k := j' - c') (by dsimp only [c', d] at *; omega) (by dsimp only [c', d] at *; omega)))
      · by_cases hj'_c : j' = c'
        · subst hj'_c; dsimp only [c'] at hxy; simp only [Nat.sub_self, legVert_zero_eq] at hxy
          exact False.elim (legVert_ne_start Ld (by omega) hxy.symm)
        · exact absurd hxy.symm (fun h => leg_disjoint_of_ne hT hcd Lc Ld
            (legVert_mem_rest Lc (k := c' - j') (by dsimp only [c', d] at *; omega) (by dsimp only [c', d] at *; omega)) (by rw [h]; exact legVert_mem_rest Ld (k := j - c') (by dsimp only [c', d] at *; omega) (by dsimp only [c', d] at *; omega)))
      · exact congrArg Sum.inr (Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp only [c', d] at *; have := legVert_inj Ld _ _ hxy; omega))))
    · exact absurd hxy (hdisj_v_br _ hxne _ hk0' hyne)
    · exact absurd hxy.symm (hdisj_u_br _ _ hk0 hxne)
    · exact absurd hxy.symm (hdisj_v_br _ hyne _ hk0 hxne)
    · dsimp only [φ, dsPhi] at hxy
      have := legVert_inj Lbr _ _ hxy
      exact congrArg Sum.inr (Subtype.ext (congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp only [r] at *; omega)))))
  -- Adjacency iff for every vertex `x : Vd`
  have hadj : ∀ x y, T.Adj (φ x) y ↔ ∃ x', (doubleSpiderGraph a b r c' d).Adj x x' ∧ y = φ x' := by
    intro x y
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩ | ⟨⟨k, hk⟩, hk0⟩, hxne⟩
    · exact ds_hadj_u T hT u v huv wa wb wbr wc wd hdeg_u hdeg_v hab habr hbbr hcd hwa hwb hwbr hwc hwd La Lb Lbr Lc Ld hbr_end hprev_ne_c hprev_ne_d hda hdb hdc hdd i hi y
    · exact ds_hadj_v T hT u v huv wa wb wbr wc wd hdeg_u hdeg_v hab habr hbbr hcd hwa hwb hwbr hwc hwd La Lb Lbr Lc Ld hbr_end hprev_ne_c hprev_ne_d hda hdb hdc hdd j hj hxne y
    · exact ds_hadj_br T hT u v huv wa wb wbr wc wd hdeg_u hdeg_v hab habr hbbr hcd hwa hwb hwbr hwc hwd La Lb Lbr Lc Ld hbr_end hprev_ne_c hprev_ne_d hda hdb hdc hdd k hk hk0 hxne y
  haveI : Nonempty Vd := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact isoOfInjAdjIff hT.connected φ hinj hadj

/-- **Main Theorem: `OMA.R_GracefulLabeling_graceful_tree_conjecture_R4.H2`!** -/
theorem H2_proof :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree →
      (∃ c a₁ a₂ a₃ : V, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
        T.Adj c a₁ ∧ T.Adj c a₂ ∧ T.Adj c a₃ ∧
        2 ≤ T.degree a₁ ∧ 2 ≤ T.degree a₂ ∧ 2 ≤ T.degree a₃) →
      (∃ u v : V, 6 ≤ T.dist u v) →
      (Finset.univ.filter (fun v : V => T.degree v = 1)).card ≤ 4 →
      let m := T.edgeFinset.card
      ∃ f : V → ℕ,
        Function.Injective f ∧
        (∀ v, f v ≤ m) ∧
        T.edgeFinset.image (fun e =>
          e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                  fun u v => by
                    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                    rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m := by
  intro V _ _ T _ hT hnoncat _ hleaves
  obtain ⟨c0, a1, a2, a3, h12, h13, h23, hc1, hc2, hc3, _, _, _⟩ := hnoncat
  have hbranch : ∃ c : V, 3 ≤ T.degree c := by
    refine ⟨c0, ?_⟩
    rw [← card_neighborFinset_eq_degree]
    calc 3 = ({a1, a2, a3} : Finset V).card := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      _ ≤ (T.neighborFinset c0).card := Finset.card_le_card fun z hz => by
            rw [mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
  have hcard2 : 2 ≤ Fintype.card V := by
    have : ({a1, a2} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair h12] at this; exact this
  rcases GracefulH2Kit.tree_le_4_leaves_branch_profile T hT hbranch hleaves with
    ⟨_, c, hB, hdeg_c⟩ | ⟨_, c, hB, hdeg_c⟩ | ⟨_, u, v, huv, hB, hdeg_u, hdeg_v⟩
  · -- Case 1: 3-spider
    have hnb_card : (T.neighborFinset c).card = 3 := by
      rw [card_neighborFinset_eq_degree, hdeg_c]
    obtain ⟨w₁, w₂, w₃, h12', h13', h23', hnb_eq⟩ := Finset.card_eq_three.mp hnb_card
    have hw1 : T.Adj c w₁ := (mem_neighborFinset T c w₁).mp (by rw [hnb_eq]; simp)
    have hw2 : T.Adj c w₂ := (mem_neighborFinset T c w₂).mp (by rw [hnb_eq]; simp)
    have hw3 : T.Adj c w₃ := (mem_neighborFinset T c w₃).mp (by rw [hnb_eq]; simp)
    obtain ⟨L₁⟩ := exists_maximal_leg T hT c w₁ hw1
    obtain ⟨L₂⟩ := exists_maximal_leg T hT c w₂ hw2
    obtain ⟨L₃⟩ := exists_maximal_leg T hT c w₃ hw3
    have hleaf_of : ∀ {w : V} (L : MaximalLeg T c w), T.degree L.e = 1 := fun L =>
      deg_eq_one_of_ne_two_not_mem_B hT hcard2 L.deg_e_ne2 fun hge3 => by
        have hm : L.e ∈ Finset.univ.filter (fun v : V => 3 ≤ T.degree v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩
        rw [hB, Finset.mem_singleton] at hm
        exact L.end_ne_start hm
    let iso := isoSpider3 T hT c w₁ w₂ w₃ h12' h13' h23' hdeg_c hw1 hw2 hw3 L₁ L₂ L₃
      (hleaf_of L₁) (hleaf_of L₂) (hleaf_of L₃)
    obtain ⟨g, hg, _⟩ := spider3_graceful L₁.rest.length L₂.rest.length L₃.rest.length
      L₁.len_pos L₂.len_pos L₃.len_pos
    exact ⟨g ∘ iso.symm, GracefulH2Kit.graceful_of_iso iso.symm hg⟩
  · -- Case 2: 4-spider
    have hnb_card : (T.neighborFinset c).card = 4 := by
      rw [card_neighborFinset_eq_degree, hdeg_c]
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (show 0 < (T.neighborFinset c).card by omega)
    let s := (T.neighborFinset c).erase w₁
    have h1_not : w₁ ∉ s := Finset.notMem_erase _ _
    have hcard_s : s.card = 3 := by rw [Finset.card_erase_of_mem hw₁, hnb_card]
    have hnb_eq : T.neighborFinset c = insert w₁ s := (Finset.insert_erase hw₁).symm
    obtain ⟨w₂, w₃, w₄, h23', h24', h34', hs_eq⟩ := Finset.card_eq_three.mp hcard_s
    have h12' : w₁ ≠ w₂ := fun h => h1_not (by rw [hs_eq, h]; simp)
    have h13' : w₁ ≠ w₃ := fun h => h1_not (by rw [hs_eq, h]; simp)
    have h14' : w₁ ≠ w₄ := fun h => h1_not (by rw [hs_eq, h]; simp)
    have hw1 : T.Adj c w₁ := (mem_neighborFinset T c w₁).mp hw₁
    have hw2 : T.Adj c w₂ := (mem_neighborFinset T c w₂).mp (by rw [hnb_eq, hs_eq]; simp)
    have hw3 : T.Adj c w₃ := (mem_neighborFinset T c w₃).mp (by rw [hnb_eq, hs_eq]; simp)
    have hw4 : T.Adj c w₄ := (mem_neighborFinset T c w₄).mp (by rw [hnb_eq, hs_eq]; simp)
    obtain ⟨L₁⟩ := exists_maximal_leg T hT c w₁ hw1
    obtain ⟨L₂⟩ := exists_maximal_leg T hT c w₂ hw2
    obtain ⟨L₃⟩ := exists_maximal_leg T hT c w₃ hw3
    obtain ⟨L₄⟩ := exists_maximal_leg T hT c w₄ hw4
    have hleaf_of : ∀ {w : V} (L : MaximalLeg T c w), T.degree L.e = 1 := fun L =>
      deg_eq_one_of_ne_two_not_mem_B hT hcard2 L.deg_e_ne2 fun hge3 => by
        have hm : L.e ∈ Finset.univ.filter (fun v : V => 3 ≤ T.degree v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩
        rw [hB, Finset.mem_singleton] at hm
        exact L.end_ne_start hm
    let iso := isoSpider4 T hT c w₁ w₂ w₃ w₄ h12' h13' h14' h23' h24' h34' hdeg_c
      hw1 hw2 hw3 hw4 L₁ L₂ L₃ L₄ (hleaf_of L₁) (hleaf_of L₂) (hleaf_of L₃) (hleaf_of L₄)
    obtain ⟨g, hg⟩ := spider4_graceful L₁.rest.length L₂.rest.length L₃.rest.length L₄.rest.length
      L₁.len_pos L₂.len_pos L₃.len_pos L₄.len_pos
    exact ⟨g ∘ iso.symm, GracefulH2Kit.graceful_of_iso iso.symm hg⟩
  · -- Case 3: double-3-spider
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
    have hplen : 2 ≤ p.support.length := by
      cases p with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    let wbr := p.support[1]'(by omega)
    have hwbr : T.Adj u wbr := by
      have hch := p.isChain_adj_support
      rw [List.isChain_iff_getElem] at hch
      have := hch 0 (by omega)
      simpa [wbr, p.start_mem_support] using this
    obtain ⟨Lbr⟩ := exists_maximal_leg T hT u wbr hwbr
    -- Show by induction that `p.support[j] = legVert Lbr j` for all `j ≤ k ≤ Lbr.rest.length`
    have hmatch : ∀ k (hk : k ≤ Lbr.rest.length),
        ∀ j (hj : j ≤ k), ∃ (hjp : j < p.support.length), p.support[j]'hjp = legVert Lbr j (by omega) := by
      intro k
      induction k with
      | zero =>
        intro hk j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨by omega, by cases p with | nil => exact absurd rfl huv | cons _ _ => rfl⟩
      | succ k ih =>
        intro hk j hj
        by_cases hjk : j ≤ k
        · exact ih (by omega) j hjk
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq
          obtain ⟨hkp, heq_k⟩ := ih (by omega) k (le_refl k)
          cases k with
          | zero => exact ⟨by omega, by simp [wbr, legVert_one_eq]⟩
          | succ k' =>
            obtain ⟨_, heq_prev⟩ := ih (by omega) k' (by omega)
            have hdeg_k : T.degree (legVert Lbr (k' + 1) (by omega)) = 2 :=
              Lbr.deg_int _ (by
                rw [List.mem_iff_getElem]
                exact ⟨k', by rw [List.length_dropLast]; omega,
                  by rw [List.getElem_dropLast]; simp [legVert]⟩)
            have hk_lt_last : k' + 1 < p.support.length - 1 := by
              by_contra h
              have hlast_eq : k' + 1 = p.support.length - 1 := by omega
              have hv_eq : legVert Lbr (k' + 1) (by omega) = v := by
                rw [← heq_k]
                have := p.getLast_support; rw [List.getLast_eq_getElem] at this
                simpa [hlast_eq] using this
              rw [hv_eq, hdeg_v] at hdeg_k; omega
            have hch := p.isChain_adj_support
            rw [List.isChain_iff_getElem] at hch
            have hadj_next : T.Adj (legVert Lbr (k' + 1) (by omega)) (p.support[k' + 2]'(by omega)) := by
              rw [← heq_k]; exact hch (k' + 1) (by omega)
            rcases (legVert_adj_iff_internal Lbr (by omega) (by omega) _).mp hadj_next with hprev | hnxt
            · exfalso
              have hnd := hp.support_nodup
              rw [List.nodup_iff_injective_getElem] at hnd
              have hsame : p.support[k' + 2]'(by omega) = p.support[k']'(by omega) :=
                hprev.trans heq_prev.symm
              have := congrArg Fin.val (hnd (a₁ := ⟨k' + 2, by omega⟩) (a₂ := ⟨k', by omega⟩) hsame)
              dsimp only at this; omega
            · exact ⟨by omega, hnxt⟩
    have hbr_end : Lbr.e = v := by
      obtain ⟨hrp, hre⟩ := hmatch Lbr.rest.length (le_refl _) Lbr.rest.length (le_refl _)
      rw [legVert_last_eq] at hre
      by_cases hlast : Lbr.rest.length = p.support.length - 1
      · rw [← hre]
        have := p.getLast_support; rw [List.getLast_eq_getElem] at this
        simpa [hlast] using this
      · exfalso
        have hlt : Lbr.rest.length < p.support.length - 1 := by omega
        have hch := p.isChain_adj_support
        rw [List.isChain_iff_getElem] at hch
        have ha1 : T.Adj Lbr.e (p.support[Lbr.rest.length - 1]'(by omega)) := by
          have hstep := (hch (Lbr.rest.length - 1) (by omega)).symm
          have hlr := Lbr.len_pos
          have heq_g : p.support[Lbr.rest.length - 1 + 1]'(by omega) = p.support[Lbr.rest.length]'(by omega) := by congr 1; omega
          rw [heq_g, hre] at hstep; exact hstep
        have ha2 : T.Adj Lbr.e (p.support[Lbr.rest.length + 1]'(by omega)) := by
          rw [← hre]; exact hch Lbr.rest.length (by omega)
        have hne_nb : p.support[Lbr.rest.length - 1]'(by omega) ≠ p.support[Lbr.rest.length + 1]'(by omega) := by
          have hnd := hp.support_nodup; rw [List.nodup_iff_injective_getElem] at hnd
          intro heq
          have := congrArg Fin.val (hnd (a₁ := ⟨Lbr.rest.length - 1, by omega⟩) (a₂ := ⟨Lbr.rest.length + 1, by omega⟩) heq)
          dsimp only at this; have := Lbr.len_pos; omega
        have hdeg2_le : 2 ≤ T.degree Lbr.e := by
          rw [← card_neighborFinset_eq_degree]
          calc 2 = ({p.support[Lbr.rest.length - 1]'(by omega), p.support[Lbr.rest.length + 1]'(by omega)} : Finset V).card :=
                (Finset.card_pair hne_nb).symm
            _ ≤ (T.neighborFinset Lbr.e).card := Finset.card_le_card fun z hz => by
                rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
        have hdeg3 : 3 ≤ T.degree Lbr.e := by have := Lbr.deg_e_ne2; omega
        have hm : Lbr.e ∈ Finset.univ.filter (fun z : V => 3 ≤ T.degree z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg3⟩
        rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h_u | h_v
        · exact Lbr.end_ne_start h_u
        · have hnd := hp.support_nodup; rw [List.nodup_iff_injective_getElem] at hnd
          have hv_last : p.support[p.support.length - 1]'(by omega) = v := by
            rw [← List.getLast_eq_getElem]; exact p.getLast_support
          have hsame : p.support[Lbr.rest.length]'(by omega) = p.support[p.support.length - 1]'(by omega) :=
            hre.trans (h_v.trans hv_last.symm)
          have := congrArg Fin.val (hnd (a₁ := ⟨Lbr.rest.length, by omega⟩) (a₂ := ⟨p.support.length - 1, by omega⟩) hsame)
          dsimp only at this; omega
    -- Pick the other 2 neighbors wa, wb of u
    have hwbr_mem : wbr ∈ T.neighborFinset u := (mem_neighborFinset T u wbr).mpr hwbr
    have hcard_u : ((T.neighborFinset u).erase wbr).card = 2 := by
      rw [Finset.card_erase_of_mem hwbr_mem, card_neighborFinset_eq_degree, hdeg_u]
    obtain ⟨wa, wb, hab, hset_u⟩ := Finset.card_eq_two.mp hcard_u
    have hwa_m : wa ∈ (T.neighborFinset u).erase wbr := by rw [hset_u]; simp
    have hwb_m : wb ∈ (T.neighborFinset u).erase wbr := by rw [hset_u]; simp
    have habr : wa ≠ wbr := (Finset.mem_erase.mp hwa_m).1
    have hbbr : wb ≠ wbr := (Finset.mem_erase.mp hwb_m).1
    have hwa : T.Adj u wa := (mem_neighborFinset T u wa).mp (Finset.mem_erase.mp hwa_m).2
    have hwb : T.Adj u wb := (mem_neighborFinset T u wb).mp (Finset.mem_erase.mp hwb_m).2
    obtain ⟨La⟩ := exists_maximal_leg T hT u wa hwa
    obtain ⟨Lb⟩ := exists_maximal_leg T hT u wb hwb
    have hleaf_u : ∀ {w : V} (L : MaximalLeg T u w), w ≠ wbr → T.degree L.e = 1 := fun L hwn =>
      deg_eq_one_of_ne_two_not_mem_B hT hcard2 L.deg_e_ne2 fun hge3 => by
        have hm : L.e ∈ Finset.univ.filter (fun z : V => 3 ≤ T.degree z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩
        rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h_u | h_v
        · exact L.end_ne_start h_u
        · exact leg_disjoint_of_ne hT hwn L Lbr (L.last_eq ▸ List.getLast_mem L.rest_ne)
            (h_v ▸ hbr_end ▸ Lbr.last_eq ▸ List.getLast_mem Lbr.rest_ne)
    -- Pick the other 2 neighbors wc, wd of v (distinct from vprev)
    let vprev := legVert Lbr (Lbr.rest.length - 1) (by omega)
    have hprev_adj_v : T.Adj v vprev := by
      have := legVert_adj_pred Lbr (show Lbr.rest.length - 1 < Lbr.rest.length by have := Lbr.len_pos; omega)
      have heq : legVert Lbr (Lbr.rest.length - 1 + 1) (by have := Lbr.len_pos; omega) = v :=
        (show legVert Lbr (Lbr.rest.length - 1 + 1) (by have := Lbr.len_pos; omega) =
          legVert Lbr Lbr.rest.length (le_refl _) by congr 1; have := Lbr.len_pos; omega).trans
          ((legVert_last_eq Lbr).trans hbr_end)
      rw [heq] at this
      exact this.symm
    have hprev_mem : vprev ∈ T.neighborFinset v := (mem_neighborFinset T v vprev).mpr hprev_adj_v
    have hcard_v : ((T.neighborFinset v).erase vprev).card = 2 := by
      rw [Finset.card_erase_of_mem hprev_mem, card_neighborFinset_eq_degree, hdeg_v]
    obtain ⟨wc, wd, hcd, hset_v⟩ := Finset.card_eq_two.mp hcard_v
    have hwc_m : wc ∈ (T.neighborFinset v).erase vprev := by rw [hset_v]; simp
    have hwd_m : wd ∈ (T.neighborFinset v).erase vprev := by rw [hset_v]; simp
    have hprev_ne_c : vprev ≠ wc := (Finset.mem_erase.mp hwc_m).1.symm
    have hprev_ne_d : vprev ≠ wd := (Finset.mem_erase.mp hwd_m).1.symm
    have hwc : T.Adj v wc := (mem_neighborFinset T v wc).mp (Finset.mem_erase.mp hwc_m).2
    have hwd : T.Adj v wd := (mem_neighborFinset T v wd).mp (Finset.mem_erase.mp hwd_m).2
    obtain ⟨Lc⟩ := exists_maximal_leg T hT v wc hwc
    obtain ⟨Ld⟩ := exists_maximal_leg T hT v wd hwd
    -- Reversed bridge walk to rule out Lc.e = u and Ld.e = u
    let pbr : T.Walk v u := (Lbr.q.copy rfl hbr_end).reverse
    have hpbr_sup : pbr.support = (u :: Lbr.rest).reverse := by simp [pbr, Lbr.hq_sup]
    have hpbr_path : pbr.IsPath := by rw [Walk.isPath_def, hpbr_sup, List.nodup_reverse]; exact Lbr.nodup
    have hpbr_one : pbr.support[1]? = some vprev := by
      have hr : 1 ≤ Lbr.rest.length := Lbr.len_pos
      rw [hpbr_sup, List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
      congr 1; rw [show vprev = (u :: Lbr.rest)[Lbr.rest.length - 1]'(by simp) from legVert_eq_getElem Lbr (Lbr.rest.length - 1) (by omega)]; congr 1
    have hleaf_v : ∀ {w : V} (L : MaximalLeg T v w), w ≠ vprev → T.degree L.e = 1 := fun {w} L hwn =>
      deg_eq_one_of_ne_two_not_mem_B hT hcard2 L.deg_e_ne2 fun hge3 => by
        have hm : L.e ∈ Finset.univ.filter (fun z : V => 3 ≤ T.degree z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩
        rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h_u | h_v
        · have hm1 : u ∈ L.q.support := by
            rw [L.hq_sup]; exact List.mem_cons_of_mem v (h_u ▸ L.last_eq ▸ List.getLast_mem L.rest_ne)
          have hm2 : u ∈ pbr.support := by rw [hpbr_sup, List.mem_reverse]; exact List.mem_cons_self ..
          have heq := (hT.existsUnique_path v u).unique (L.hq_path.takeUntil hm1) (hpbr_path.takeUntil hm2)
          have h1 := takeUntil_support_getElem_one L.q hm1 huv
          have h2 := takeUntil_support_getElem_one pbr hm2 huv
          have hl : L.q.support[1]? = some w := by
            rw [L.hq_sup]; change L.rest[0]? = some w; rw [List.getElem?_eq_getElem L.len_pos, L.getElem_zero]
          have hs : (L.q.takeUntil u hm1).support[1]? = (pbr.takeUntil u hm2).support[1]? :=
            congrArg (fun p : T.Walk v u => p.support[1]?) heq
          exact hwn (Option.some.inj (hl.symm.trans (h1.symm.trans (hs.trans (h2.trans hpbr_one)))))
        · exact L.end_ne_start h_v
    let iso := isoDoubleSpider T hT u v huv wa wb wbr wc wd hdeg_u hdeg_v
      hab habr hbbr hcd hwa hwb hwbr hwc hwd La Lb Lbr Lc Ld hbr_end hprev_ne_c hprev_ne_d
      (hleaf_u La habr) (hleaf_u Lb hbbr) (hleaf_v Lc hprev_ne_c.symm) (hleaf_v Ld hprev_ne_d.symm)
    obtain ⟨g, hg⟩ := doubleSpider_graceful La.rest.length Lb.rest.length Lbr.rest.length
      Lc.rest.length Ld.rest.length La.len_pos Lb.len_pos Lbr.len_pos Lc.len_pos Ld.len_pos
    exact ⟨g ∘ iso.symm, GracefulH2Kit.graceful_of_iso iso.symm hg⟩

end GracefulH2Extract

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R4.H2 :=
  GracefulH2Extract.H2_proof
