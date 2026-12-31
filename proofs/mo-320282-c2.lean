import OMAStatements.S_mo_320282_c2
import Mathlib

/-!
Proof of mo-320282-c2.

Part 1. Finite Vizing (namespace `SimpleGraph`) is adapted from google-deepmind/formal-papers,
PaperLib/Combinatorics/EdgeColoring/Vizing.lean (Apache 2.0), with its lower bounds and small
witnesses dropped; lane 1 then extends it, and greedy vertex colouring, to graphs of bounded degree
of any size by compactness (namespace `MO320282`, `edge_col` and `vtx_col`).

Part 2 (namespace `MO320282B`). `box_lemma` is the colouring of Zmazek and Žerovnik: an edge
colouring `e` of `G` with `d + 1` colours, a proper colouring `p` of `G`, a total colouring `t` of
`H` into `Fin (m + 1)`, and on the copy of `H` at `g` the residues `t + p g`, where residue 0 is
replaced by an edge colour missing at `g` (`F`). The rest: degrees in `G □ H` add (`nbr_box`), so
TCC for the factor of larger degree gives it for the product (`part2`); the Cayley graph of
`A × B` for `S ×ˢ {0} ∪ {0} ×ˢ T` is the box product (`part3eq`); induction over `Fin r` with
`Fin.consEquiv` (`part4`); and `C₃ □ C₃` (`part6`), whose vertex `(0, 0)` and its four edges need
five colours.
-/

/-!
# Lane 1's half of mo-320282-c2: edge and vertex colourings of graphs of bounded degree

Finite Vizing below (sections `ProperEdgeColoring` and `VizingProof`, namespace `SimpleGraph`)
is adapted from google-deepmind/formal-papers, file
PaperLib/Combinatorics/EdgeColoring/Vizing.lean (Apache 2.0). Changes: module headers removed,
the degree lower bounds and the small witnesses dropped; the proof text is otherwise theirs.
The compactness steps in namespace `MO320282` are new.
-/

section LaneOne
open Finset


namespace SimpleGraph

/-! ### Proper edge colorings and line-graph colorings -/

section ProperEdgeColoring

variable {V W α β : Type*}

/-- An edge labeling `c : G.EdgeLabeling α` is a *proper edge coloring* of `G` if every pair of
distinct incident edges (equivalently, adjacent vertices of `G.lineGraph`) receives distinct
colors. -/
def IsProperEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional expansion of `SimpleGraph.IsProperEdgeColoring`. -/
lemma isProperEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsProperEdgeColoring` via line-graph adjacency. -/
@[simp]
theorem isProperEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- A labeling `c : G.EdgeLabeling α` is a proper edge coloring if and only if distinct edges
incident to any common vertex receive distinct colors. -/
theorem isProperEdgeColoring_iff_forall_adj {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsProperEdgeColoring c ↔
      ∀ v w₁ w₂ (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂),
        c ⟨s(v, w₁), h₁⟩ = c ⟨s(v, w₂), h₂⟩ → w₁ = w₂ := by
  constructor
  · intro hc v w₁ w₂ h₁ h₂ hcol
    by_contra hne
    have hedge : (⟨s(v, w₁), h₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), h₂⟩ := by
      intro heq
      have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hne hw
      · exact G.loopless.irrefl v (hw ▸ h₁)
    exact hc (lineGraph_adj_iff_exists.2 ⟨hedge, v, Sym2.mem_mk_left v w₁, Sym2.mem_mk_left v w₂⟩)
      hcol
  · intro hc e₁ e₂ hadj hcol
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 hadj
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.1 hv₂
    subst hw₁; subst hw₂
    have hw : w₁ = w₂ := hc v w₁ w₂ he₁ he₂ hcol
    subst hw
    exact hne rfl

/-- On the edgeless graph `⊥`, every edge labeling is vacuously a proper edge coloring. -/
theorem isProperEdgeColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    (⊥ : SimpleGraph V).IsProperEdgeColoring c := by
  intro e₁ _ _
  exact False.elim (by simpa using e₁.property)

/-- Post-composing a proper edge coloring with an injective map on colors yields a proper edge
coloring. -/
theorem IsProperEdgeColoring.compRight_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsProperEdgeColoring (c.compRight f) :=
  fun _ _ hadj hcol ↦ hc hadj (hf hcol)

/-- Pulling back a proper edge coloring along an injective graph homomorphism yields a proper edge
coloring. -/
theorem IsProperEdgeColoring.pullback_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (f : G' →g G)
    (hf : Function.Injective f) : G'.IsProperEdgeColoring (c.pullback f) := by
  rw [isProperEdgeColoring_iff_forall_adj] at hc ⊢
  intro v w₁ w₂ h₁ h₂ hcol
  exact hf (hc (f v) (f w₁) (f w₂) (f.map_rel h₁) (f.map_rel h₂) hcol)

/-- Restricting a proper edge coloring of `G` to a subgraph `H ≤ G` yields a proper edge coloring
of `H`. -/
theorem IsProperEdgeColoring.mono {G H : SimpleGraph V} (h : H ≤ G) {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) : H.IsProperEdgeColoring (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- The canonical equivalence between proper edge colorings of `G` with palette `α` and vertex
colorings of the line graph `G.lineGraph` with palette `α`. -/
def equivLineGraphColoring (G : SimpleGraph V) (α : Type*) :
    {c : G.EdgeLabeling α // G.IsProperEdgeColoring c} ≃ G.lineGraph.Coloring α where
  toFun c := Coloring.mk c.val fun h ↦ c.property h
  invFun C := ⟨(fun e ↦ C e : G.EdgeLabeling α), fun _ _ h ↦ C.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivLineGraphColoring_apply (G : SimpleGraph V) (α : Type*)
    (c : {c : G.EdgeLabeling α // G.IsProperEdgeColoring c}) (e : G.edgeSet) :
    G.equivLineGraphColoring α c e = c.val e :=
  rfl

@[simp]
theorem equivLineGraphColoring_symm_apply (G : SimpleGraph V) (α : Type*)
    (C : G.lineGraph.Coloring α) (e : G.edgeSet) :
    ((G.equivLineGraphColoring α).symm C).val e = C e :=
  rfl

/-- The line graph `G.lineGraph` is `k`-colorable if and only if `G` admits a proper edge coloring
with palette `Fin k`. -/
theorem colorable_lineGraph_iff_exists_isProperEdgeColoring {G : SimpleGraph V} {k : ℕ} :
    G.lineGraph.Colorable k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c := by
  constructor
  · rintro ⟨C⟩
    exact ⟨((G.equivLineGraphColoring (Fin k)).symm C).val,
      ((G.equivLineGraphColoring (Fin k)).symm C).property⟩
  · rintro ⟨c, hc⟩
    exact ⟨G.equivLineGraphColoring (Fin k) ⟨c, hc⟩⟩

end ProperEdgeColoring

/-! ### Degree lower bounds on the chromatic index -/


/-! ### Vizing fans, Kempe alternating paths, and Vizing's theorem -/

section VizingProof

section Helpers

variable {V κ : Type*}

/-- A partial edge coloring `c : Sym2 V → Option κ` of `G`: every colored pair is an edge of `G`,
and incident colored edges receive distinct colors. -/
def IsValidPartial (G : SimpleGraph V) (c : Sym2 V → Option κ) : Prop :=
  (∀ e, (c e).isSome → e ∈ G.edgeSet) ∧
  ∀ v w₁ w₂ a, c s(v, w₁) = some a → c s(v, w₂) = some a → w₁ = w₂

/-- A color `a` is *free* (missing) at vertex `v` under the partial edge coloring `c`. -/
def IsFree (c : Sym2 V → Option κ) (v : V) (a : κ) : Prop :=
  ∀ w, c s(v, w) ≠ some a

lemma isValidPartial_adj {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {u v : V} {a : κ} (h : c s(u, v) = some a) : G.Adj u v :=
  hc.1 s(u, v) (by simp [h])

lemma isValidPartial_ne {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {u v : V} {a : κ} (h : c s(u, v) = some a) : u ≠ v :=
  G.ne_of_adj (isValidPartial_adj hc h)

lemma isValidPartial_none (G : SimpleGraph V) :
    IsValidPartial G (fun _ : Sym2 V ↦ (none : Option κ)) :=
  ⟨fun _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h⟩

lemma isValidPartial_update_none [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) (e₀ : Sym2 V) :
    IsValidPartial G (Function.update c e₀ none) := by
  refine ⟨fun e he ↦ ?_, fun v w₁ w₂ a h₁ h₂ ↦ ?_⟩
  · by_cases h : e = e₀
    · simp [h] at he
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : s(v, w₁) = e₀
    · simp [h₁'] at h₁
    · by_cases h₂' : s(v, w₂) = e₀
      · simp [h₂'] at h₂
      · exact hc.2 v w₁ w₂ a (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

lemma isValidPartial_update_some [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {x y : V} {a : κ}
    (hxy : G.Adj x y) (hx : IsFree c x a) (hy : IsFree c y a) :
    IsValidPartial G (Function.update c s(x, y) (some a)) := by
  have hfree_end : ∀ v w, s(v, w) = s(x, y) → ∀ w', c s(v, w') ≠ some a := by
    intro v w hvw w'
    have hv : v = x ∨ v = y := by
      have : v ∈ s(x, y) := hvw ▸ Sym2.mem_mk_left v w
      simpa [Sym2.mem_iff] using this
    exact hv.elim (fun h ↦ h ▸ hx w') (fun h ↦ h ▸ hy w')
  refine ⟨fun e he ↦ ?_, fun v w₁ w₂ b h₁ h₂ ↦ ?_⟩
  · by_cases h : e = s(x, y)
    · simpa [h] using hxy
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : s(v, w₁) = s(x, y) <;> by_cases h₂' : s(v, w₂) = s(x, y)
    · have hsym : s(v, w₁) = s(v, w₂) := h₁'.trans h₂'.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hw
      · exfalso
        have hdiag : s(x, y).IsDiag := by rw [← h₁', hw]; exact Sym2.mk_isDiag_iff.2 rfl
        exact G.not_isDiag_of_mem_edgeSet hxy hdiag
    · rw [h₁', Function.update_self] at h₁
      rw [Function.update_of_ne h₂'] at h₂
      exact False.elim (hfree_end v w₁ h₁' w₂ ((Option.some.inj h₁).symm ▸ h₂))
    · rw [Function.update_of_ne h₁'] at h₁
      rw [h₂', Function.update_self] at h₂
      exact False.elim (hfree_end v w₂ h₂' w₁ ((Option.some.inj h₂).symm ▸ h₁))
    · exact hc.2 v w₁ w₂ b (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

/-- Every vertex of degree at most `M` has a free color in `Fin (M + 1)`. -/
lemma exists_isFree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) {c : Sym2 V → Option (Fin (M + 1))}
    (hc : IsValidPartial G c) (v : V) : ∃ a : Fin (M + 1), IsFree c v a := by
  classical
  let used : Finset (Fin (M + 1)) := Finset.univ.filter fun a ↦ ∃ w, c s(v, w) = some a
  have hle : used.card ≤ (G.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if h : ∃ w, c s(v, w) = some a then h.choose else v) ?_ ?_
    · intro a ha
      have h : ∃ w, c s(v, w) = some a := (Finset.mem_filter.1 ha).2
      simp only [h, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
      exact isValidPartial_adj hc h.choose_spec
    · intro a₁ ha₁ a₂ ha₂ heq
      have h₁ : ∃ w, c s(v, w) = some a₁ := (Finset.mem_filter.1 ha₁).2
      have h₂ : ∃ w, c s(v, w) = some a₂ := (Finset.mem_filter.1 ha₂).2
      simp only [h₁, h₂, ↓reduceDIte] at heq
      exact Option.some.inj (by rw [← h₁.choose_spec, heq, h₂.choose_spec])
  have hlt : used.card < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : used.card ≤ M := hle.trans (by simpa using hdeg v)
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, fun w hw ↦ ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, w, hw⟩)⟩

/-- A *Vizing fan* at vertex `x` is a duplicate-free nonempty list `F` of neighbors of `x` such that
`s(x, F[0])` is uncolored and for each `i + 1 < F.length`, the color of `s(x, F[i + 1])` is defined
and is free at `F[i]`. -/
def IsFan (G : SimpleGraph V) (c : Sym2 V → Option κ) (x : V) (F : List V) : Prop :=
  F.Nodup ∧
  (∀ y ∈ F, G.Adj x y) ∧
  F ≠ [] ∧
  (∀ h0 : F ≠ [], c s(x, F[0]'(List.length_pos_of_ne_nil h0)) = none) ∧
  ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ a : κ, c s(x, F[i + 1]) = some a ∧ IsFree c (F[i]'(Nat.lt_of_succ_lt hi)) a

/-- Shifting a Vizing fan `F = y₀ :: rest` when a color `β` is free at both `x` and the last
vertex of `F` produces a valid partial coloring whose colored edge set gains precisely `s(x, y₀)`.
-/
lemma shiftFan_and_color {G : SimpleGraph V} (x : V) (β : κ) :
    ∀ (F : List V) (c : Sym2 V → Option κ) (hF : F ≠ []),
      IsValidPartial G c →
      IsFan G c x F →
      IsFree c x β →
      IsFree c (F.getLast hF) β →
      ∃ c' : Sym2 V → Option κ, IsValidPartial G c' ∧
        ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF)) ∨ (c e).isSome
  | [], _, hF, _, _, _, _ => False.elim (hF rfl)
  | [y₀], c, _, hc, hfan, hxβ, hyβ => by
    classical
    refine ⟨Function.update c s(x, y₀) (some β),
      isValidPartial_update_some hc (hfan.2.1 y₀ (by simp)) hxβ hyβ, fun e ↦ ?_⟩
    by_cases he : e = s(x, y₀) <;> simp [he]
  | y₀ :: y₁ :: rest, c, _, hc, hfan, hxβ, hyβ => by
    classical
    obtain ⟨hnodup, hadj, _, _, hstep⟩ := hfan
    obtain ⟨a₁, ha₁_col, ha₁_free⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha₁_col ha₁_free
    have hy₀_notMem : y₀ ∉ y₁ :: rest := (List.nodup_cons.1 hnodup).1
    have hpair_ne : ∀ y ∈ y₁ :: rest, s(x, y) ≠ s(x, y₀) := by
      intro y hy heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hy₀_notMem hy
      · exact G.loopless.irrefl x (hadj x (by simp))
    let c₀ := Function.update c s(x, y₁) none
    have hc₀ : IsValidPartial G c₀ := isValidPartial_update_none hc s(x, y₁)
    have hc₀_x : IsFree c₀ x a₁ := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact h (by rw [hc.2 x w y₁ a₁ (by simpa [c₀, h] using hw) ha₁_col])
    have hc₀_y₀ : IsFree c₀ y₀ a₁ := fun w hw ↦ by
      by_cases h : s(y₀, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact ha₁_free w (by simpa [c₀, h] using hw)
    let c₁ := Function.update c₀ s(x, y₀) (some a₁)
    have hc₁ : IsValidPartial G c₁ :=
      isValidPartial_update_some hc₀ (hadj y₀ (by simp)) hc₀_x hc₀_y₀
    have hc₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ γ, IsFree c v γ → IsFree c₁ v γ := by
      intro v hvx hvy₀ γ hfree w hw
      have hne0 : s(v, w) ≠ s(x, y₀) := fun heq ↦
        (Sym2.mem_iff.1 (heq ▸ Sym2.mem_mk_left v w)).elim hvx hvy₀
      have hw0 : c₀ s(v, w) = some γ := by simpa [c₁, hne0] using hw
      by_cases hne1 : s(v, w) = s(x, y₁)
      · simp [c₀, hne1] at hw0
      · exact hfree w (by simpa [c₀, hne1] using hw0)
    have hxβ₁ : IsFree c₁ x β := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₀)
      · exact hxβ y₁ ((Option.some.inj (by simpa [c₁, h] using hw)) ▸ ha₁_col)
      · have hw0 : c₀ s(x, w) = some β := by simpa [c₁, h] using hw
        by_cases h1 : s(x, w) = s(x, y₁)
        · simp [c₀, h1] at hw0
        · exact hxβ w (by simpa [c₀, h1] using hw0)
    have hfan₁ : IsFan G c₁ x (y₁ :: rest) := by
      refine ⟨(List.nodup_cons.1 hnodup).2, fun y hy ↦ hadj y (by simp [hy]),
        List.cons_ne_nil _ _, fun _ ↦ by simp [c₁, c₀, hpair_ne y₁ (by simp)], fun i hi ↦ ?_⟩
      obtain ⟨a, ha_col, ha_free⟩ := hstep (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at ha_col ha_free
      have hy_mem : rest[i]'(by simpa using hi) ∈ rest := List.getElem_mem _
      have he0 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₀) :=
        hpair_ne _ (List.mem_cons_of_mem y₁ hy_mem)
      have he1 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₁) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).1 (h ▸ hy_mem)
        · exact G.loopless.irrefl x (hadj x (by simp))
      have hmem : (y₁ :: rest)[i]'(Nat.lt_of_succ_lt hi) ∈ y₁ :: rest := List.getElem_mem _
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [c₁, c₀, he0, he1] using ha_col,
        hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hmem]))).symm
          (fun h ↦ hy₀_notMem (h ▸ hmem)) a ha_free⟩
    have hlast_mem : (y₁ :: rest).getLast (List.cons_ne_nil _ _) ∈ y₁ :: rest := List.getLast_mem _
    have hyβ₁ : IsFree c₁ ((y₁ :: rest).getLast (List.cons_ne_nil _ _)) β :=
      hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hlast_mem]))).symm
        (fun h ↦ hy₀_notMem (h ▸ hlast_mem)) β
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hyβ)
    obtain ⟨c', hc', hsupp⟩ :=
      shiftFan_and_color x β (y₁ :: rest) c₁ (List.cons_ne_nil _ _) hc₁ hfan₁ hxβ₁ hyβ₁
    refine ⟨c', hc', fun e ↦ ?_⟩
    rw [hsupp e]
    simp only [List.getElem_cons_zero]
    by_cases he0 : e = s(x, y₀)
    · simp [he0, c₁]
    · by_cases he1 : e = s(x, y₁)
      · simp [he1, ha₁_col]
      · simp [c₁, c₀, he0, he1]

/-- The `{α, β}`-Kempe subgraph determined by a partial edge coloring `c`. -/
def kempeGraph (c : Sym2 V → Option κ) (α β : κ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c s(u, v) = some α ∨ c s(u, v) = some β)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma kempeGraph_deg_le_two {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) (α β : κ) (z w₁ w₂ w₃ : V)
    (h₁ : (kempeGraph c α β).Adj z w₁) (h₂ : (kempeGraph c α β).Adj z w₂)
    (h₃ : (kempeGraph c α β).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂ <;> rcases h₃.2 with h₃ | h₃
  · exact Or.inl (hc.2 z w₁ w₂ α h₁ h₂)
  · exact Or.inl (hc.2 z w₁ w₂ α h₁ h₂)
  · exact Or.inr (Or.inl (hc.2 z w₁ w₃ α h₁ h₃))
  · exact Or.inr (Or.inr (hc.2 z w₂ w₃ β h₂ h₃))
  · exact Or.inr (Or.inr (hc.2 z w₂ w₃ α h₂ h₃))
  · exact Or.inr (Or.inl (hc.2 z w₁ w₃ β h₁ h₃))
  · exact Or.inl (hc.2 z w₁ w₂ β h₁ h₂)
  · exact Or.inl (hc.2 z w₁ w₂ β h₁ h₂)

lemma kempeGraph_deg_le_one_of_free_left {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {α β : κ} {v : V} (hv : IsFree c v α) {w₁ w₂ : V}
    (h₁ : (kempeGraph c α β).Adj v w₁) (h₂ : (kempeGraph c α β).Adj v w₂) : w₁ = w₂ :=
  hc.2 v w₁ w₂ β (h₁.2.resolve_left (hv w₁)) (h₂.2.resolve_left (hv w₂))

lemma kempeGraph_deg_le_one_of_free_right {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {α β : κ} {v : V} (hv : IsFree c v β) {w₁ w₂ : V}
    (h₁ : (kempeGraph c α β).Adj v w₁) (h₂ : (kempeGraph c α β).Adj v w₂) : w₁ = w₂ :=
  hc.2 v w₁ w₂ α (h₁.2.resolve_right (hv w₁)) (h₂.2.resolve_right (hv w₂))

/-- In a graph of maximum degree at most `2`, two paths starting at `u` and avoiding a common
neighbor `r` of `u` that end at degree-at-most-`1` vertices must share their endpoint. -/
lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : V}
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : V} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | u, r, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq => by
    have hvr : v = r := ha v r h₂ hr
    refine False.elim (hrq ?_)
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ q'.start_mem_support)
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ => by
    have hvr : v = r := hb v r h₁ hr
    refine False.elim (hrp ?_)
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ p'.start_mem_support)
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := by
      intro h
      apply hrp
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support)
    have hv₂r : r ≠ v₂ := by
      intro h
      apply hrq
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support)
    have hv : v₁ = v₂ := by
      rcases hdeg2 u r v₁ v₂ hr h₁ h₂ with h | h | h
      · exact False.elim (hv₁r h)
      · exact False.elim (hv₂r h)
      · exact h
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1

/-- In a graph of maximum degree at most `2`, a connected component cannot contain three pairwise
distinct vertices of degree at most `1`. -/
lemma not_reachable_both_of_deg_le_two {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, H.Adj x w₁ → H.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ¬ H.Reachable x a ∨ ¬ H.Reachable x b := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath
  obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv : _ = _ := hx _ _ h₁ h₂
      subst hv
      exact hab (eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1)

/-- Swap the colors `α` and `β` on the connected component of `x` in `kempeGraph c α β`. -/
noncomputable def swapKempe [DecidableEq κ] (c : Sym2 V → Option κ) (α β : κ) (x : V)
    (e : Sym2 V) : Option κ := by
  classical
  exact if ∃ u ∈ e, (kempeGraph c α β).Reachable x u then (c e).map (Equiv.swap α β) else c e

lemma swapKempe_apply_mk [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) (α β : κ) (x v w : V) :
    swapKempe c α β x s(v, w) =
      (c s(v, w)).map (by classical exact if (kempeGraph c α β).Reachable x v then
        (Equiv.swap α β : κ → κ) else id) := by
  classical
  unfold swapKempe
  by_cases hrv : (kempeGraph c α β).Reachable x v
  · simp [hrv]
  · simp only [hrv, ↓reduceIte, Option.map_id]
    split_ifs with hex
    · cases hcvw : c s(v, w) with
      | none => rfl
      | some γ =>
        by_cases hγ : γ = α ∨ γ = β
        · exfalso
          have hadj : (kempeGraph c α β).Adj v w :=
            ⟨isValidPartial_ne hc hcvw,
              hγ.elim (fun h ↦ Or.inl (h ▸ hcvw)) (fun h ↦ Or.inr (h ▸ hcvw))⟩
          obtain ⟨u, hu, hru⟩ := hex
          exact (Sym2.mem_iff.1 hu).elim (fun h ↦ hrv (h ▸ hru))
            (fun h ↦ hrv ((h ▸ hru).trans hadj.symm.reachable))
        · push Not at hγ
          simp [Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2]
    · rfl

lemma swapKempe_isSome [DecidableEq κ] (c : Sym2 V → Option κ) (α β : κ) (x : V)
    (e : Sym2 V) : (swapKempe c α β x e).isSome ↔ (c e).isSome := by
  unfold swapKempe
  split_ifs <;> simp

lemma isValidPartial_swapKempe [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) (α β : κ) (x : V) :
    IsValidPartial G (swapKempe c α β x) := by
  refine ⟨fun e he ↦ hc.1 e ((swapKempe_isSome c α β x e).1 he), fun v w₁ w₂ γ h₁ h₂ ↦ ?_⟩
  rw [swapKempe_apply_mk hc] at h₁ h₂
  cases hc₁ : c s(v, w₁) with
  | none => simp [hc₁] at h₁
  | some γ₁ =>
    cases hc₂ : c s(v, w₂) with
    | none => simp [hc₂] at h₂
    | some γ₂ =>
      simp only [hc₁, hc₂, Option.map_some, Option.some.injEq] at h₁ h₂
      have hinj : Function.Injective (by classical exact if (kempeGraph c α β).Reachable x v then
          (Equiv.swap α β : κ → κ) else id) := by
        split_ifs
        · exact (Equiv.swap α β).injective
        · exact Function.injective_id
      exact hc.2 v w₁ w₂ γ₁ hc₁ ((hinj (h₁.trans h₂.symm)) ▸ hc₂)

lemma isFree_swapKempe_of_ne [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {α β γ : κ} (hγα : γ ≠ α) (hγβ : γ ≠ β) (x v : V)
    (hfree : IsFree c v γ) : IsFree (swapKempe c α β x) v γ := by
  intro w hw
  rw [swapKempe_apply_mk hc] at hw
  cases hcvw : c s(v, w) with
  | none => simp [hcvw] at hw
  | some δ =>
    simp only [hcvw, Option.map_some, Option.some.injEq] at hw
    split_ifs at hw
    · have hδ : δ = γ := by
        calc δ = Equiv.swap α β (Equiv.swap α β δ) := (Equiv.swap_apply_self α β δ).symm
          _ = Equiv.swap α β γ := by rw [hw]
          _ = γ := Equiv.swap_apply_of_ne_of_ne hγα hγβ
      exact hfree w (hδ ▸ hcvw)
    · exact hfree w (hw ▸ hcvw)

lemma isFree_swapKempe_of_not_reachable [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {α β : κ} {x v : V}
    (hnot : ¬ (kempeGraph c α β).Reachable x v) {γ : κ} (hfree : IsFree c v γ) :
    IsFree (swapKempe c α β x) v γ := by
  intro w hw
  rw [swapKempe_apply_mk hc] at hw
  simp only [hnot, ↓reduceIte, Option.map_id] at hw
  exact hfree w hw

lemma isFree_swapKempe_swap_of_reachable [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {α β : κ} {x v : V}
    (hreach : (kempeGraph c α β).Reachable x v) {γ : κ} (hfree : IsFree c v γ) :
    IsFree (swapKempe c α β x) v (Equiv.swap α β γ) := by
  intro w hw
  rw [swapKempe_apply_mk hc] at hw
  simp only [hreach, ↓reduceIte] at hw
  cases hcvw : c s(v, w) with
  | none => simp [hcvw] at hw
  | some δ =>
    simp only [hcvw, Option.map_some, Option.some.injEq] at hw
    exact hfree w ((Equiv.swap α β).injective hw ▸ hcvw)

/-- Any prefix `F.take (m + 1)` of a Vizing fan `F` with `m < F.length` is a Vizing fan. -/
lemma isFan_take {G : SimpleGraph V} {c : Sym2 V → Option κ} {x : V} {F : List V}
    (hF : IsFan G c x F) {m : ℕ} (hm : m < F.length) :
    IsFan G c x (F.take (m + 1)) := by
  obtain ⟨hnodup, hadj, hne, h0, hstep⟩ := hF
  have hlen : (F.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  have hne' : F.take (m + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨hnodup.take, fun y hy ↦ hadj y (List.mem_of_mem_take hy), hne', ?_, ?_⟩
  · intro _
    simpa [List.getElem_take] using h0 hne
  · intro i hi
    have hi' : i + 1 < F.length := lt_of_lt_of_le (by omega) hm
    simpa [List.getElem_take] using hstep i hi'

/-- Given an uncolored edge `s(x, y₀)`, there exists a maximum-length Vizing fan at `x` starting
with `y₀`. -/
lemma exists_max_isFan [Finite V] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none) :
    ∃ F : List V, ∃ hF : IsFan G c x F,
      F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀ ∧
      ∀ F' : List V, ∀ hF' : IsFan G c x F',
        F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = y₀ → F'.length ≤ F.length := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦
    ∃ F : List V, ∃ hF : IsFan G c x F,
      F.length = n ∧ F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀
  have hP1 : P 1 :=
    ⟨[y₀], ⟨List.nodup_singleton y₀, fun y hy ↦ by simpa [List.mem_singleton.1 hy] using hxy₀,
      List.cons_ne_nil _ _, fun _ ↦ hnone, fun i hi ↦ by simp at hi⟩, rfl, rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have h1_lt : 1 < Fintype.card V + 1 := Nat.succ_lt_succ (Fintype.card_pos_iff.2 ⟨x⟩)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1_lt, hP1⟩⟩
  obtain ⟨F, hF, hFlen, hF0⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
  refine ⟨F, hF, hF0, fun F' hF' hF'0 ↦ ?_⟩
  rw [hFlen]
  exact Finset.le_max' S F'.length (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hF'.1.length_le_card), F', hF', rfl, hF'0⟩)

/-- Kempe-chain recoloring step for a Vizing fan `F` when `α` is free at `x`, `β` is free at the
last vertex `yk` of `F`, and `s(x, F[j' + 1])` has color `β`. -/
lemma recolor_via_kempe {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {x : V} {F : List V} (hF : IsFan G c x F)
    {α β : κ} (hα : IsFree c x α) (hβ : IsFree c (F.getLast hF.2.2.1) β)
    {j' : ℕ} (hj : j' + 1 < F.length) (hz_col : c s(x, F[j' + 1]) = some β) :
    ∃ c' : Sym2 V → Option κ, IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF.2.2.1)) ∨ (c e).isSome := by
  classical
  have hFne : F ≠ [] := hF.2.2.1
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  have hj'_lt : j' < F.length := Nat.lt_of_succ_lt hj
  let yj := F[j']'hj'_lt
  let yk := F.getLast hFne
  have hyj_free_β : IsFree c yj β := by
    obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 j' hj
    exact (Option.some.inj (ha_col.symm.trans hz_col)) ▸ ha_free
  let c' := swapKempe c α β x
  have hc' : IsValidPartial G c' := isValidPartial_swapKempe hc α β x
  have hc'_supp : ∀ e, (c' e).isSome ↔ (c e).isSome := swapKempe_isSome c α β x
  have hxβ' : IsFree c' x β := by
    simpa [c'] using isFree_swapKempe_swap_of_reachable hc
      (SimpleGraph.Reachable.refl (G := kempeGraph c α β) (u := x)) hα
  have hc'_at_x_ne : ∀ i (hi : i < F.length), i ≠ j' + 1 → ∀ a, c s(x, F[i]) = some a →
      a ≠ α ∧ a ≠ β ∧ c' s(x, F[i]) = some a := by
    intro i hi hne a ha
    have haα : a ≠ α := fun h ↦ hα F[i] (h ▸ ha)
    have haβ : a ≠ β := fun h ↦
      hne ((List.Nodup.getElem_inj_iff hF.1).1 (hc.2 x F[i] F[j' + 1] β (h ▸ ha) hz_col))
    refine ⟨haα, haβ, ?_⟩
    rw [show c' s(x, F[i]) = _ from swapKempe_apply_mk hc α β x x F[i]]
    simp [ha, Equiv.swap_apply_of_ne_of_ne haα haβ]
  by_cases hreach : (kempeGraph c α β).Reachable x yj
  · have hyj_ne_yk : yj ≠ yk := by
      have hyk_eq : yk = F[F.length - 1]'(Nat.sub_lt hFpos Nat.one_pos) :=
        List.getLast_eq_getElem hFne
      rw [hyk_eq]
      intro heq
      have := (List.Nodup.getElem_inj_iff hF.1).1 heq
      omega
    have hnot_reach_yk : ¬ (kempeGraph c α β).Reachable x yk :=
      (not_reachable_both_of_deg_le_two (kempeGraph_deg_le_two hc α β)
        (G.ne_of_adj (hF.2.1 yj (List.getElem_mem _)))
        (G.ne_of_adj (hF.2.1 yk (List.getLast_mem _))) hyj_ne_yk
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_left hc hα)
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_right hc hyj_free_β)
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_right hc hβ)).resolve_left (not_not.2 hreach)
    have hF' : IsFan G c' x F := by
      refine ⟨hF.1, hF.2.1, hFne, ?_, ?_⟩
      · intro _
        rw [show c' s(x, F[0]'hFpos) = _ from swapKempe_apply_mk hc α β x x (F[0]'hFpos)]
        simp [hF.2.2.2.1 hFne]
      · intro i hi
        by_cases hij : i + 1 = j' + 1
        · have hi_eq : i = j' := Nat.succ.inj hij
          refine ⟨α, ?_, ?_⟩
          · rw [show c' s(x, F[i + 1]) = _ from swapKempe_apply_mk hc α β x x F[i + 1]]
            have hcol : c s(x, F[i + 1]) = some β := by
              simpa [hi_eq] using hz_col
            simp [hcol]
          · have hfi : F[i]'(Nat.lt_of_succ_lt hi) = yj := by congr 1
            simpa [c', hfi] using isFree_swapKempe_swap_of_reachable hc hreach hyj_free_β
        · obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 i hi
          obtain ⟨haα, haβ, ha_col'⟩ := hc'_at_x_ne (i + 1) hi hij a ha_col
          exact ⟨a, ha_col', isFree_swapKempe_of_ne hc haα haβ x _ ha_free⟩
    obtain ⟨c'', hc'', hsupp''⟩ := shiftFan_and_color x β F c' hFne hc' hF' hxβ'
      (isFree_swapKempe_of_not_reachable hc hnot_reach_yk hβ)
    exact ⟨c'', hc'', fun e ↦ by simpa [hc'_supp e] using hsupp'' e⟩
  · let F₁ := F.take (j' + 1)
    have hF₁_len : F₁.length = j' + 1 := List.length_take_of_le (Nat.le_of_lt hj)
    have hF₁_ne : F₁ ≠ [] := by intro h; rw [h] at hF₁_len; simp at hF₁_len
    have hF₁_0 : F₁[0]'(List.length_pos_of_ne_nil hF₁_ne) = F[0]'hFpos := by
      simp [F₁, List.getElem_take]
    have hF₁_last : F₁.getLast hF₁_ne = yj := by
      rw [List.getLast_eq_getElem]
      simp only [F₁, List.getElem_take]
      congr 1
      have hsub : (F.take (j' + 1)).length = j' + 1 := hF₁_len
      omega
    have hF₁_fan : IsFan G c' x F₁ := by
      have hF₁_orig := isFan_take hF hj'_lt
      refine ⟨hF₁_orig.1, hF₁_orig.2.1, hF₁_ne, ?_, ?_⟩
      · intro _
        have hnone₁ : c s(x, F₁[0]'(List.length_pos_of_ne_nil hF₁_ne)) = none :=
          hF₁_orig.2.2.2.1 hF₁_ne
        rw [show c' s(x, F₁[0]'(List.length_pos_of_ne_nil hF₁_ne)) = _ from
          swapKempe_apply_mk hc α β x x _]
        simp [hnone₁]
      · intro i hi
        have hi_lt : i + 1 < j' + 1 := by omega
        obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 i (lt_trans hi_lt hj)
        obtain ⟨haα, haβ, ha_col'⟩ := hc'_at_x_ne (i + 1) (lt_trans hi_lt hj) (ne_of_lt hi_lt) a
          ha_col
        exact ⟨a, by simpa [F₁, List.getElem_take] using ha_col',
          by simpa [F₁, List.getElem_take] using isFree_swapKempe_of_ne hc haα haβ x _ ha_free⟩
    have hyjβ' : IsFree c' (F₁.getLast hF₁_ne) β :=
      hF₁_last ▸ isFree_swapKempe_of_not_reachable hc hreach hyj_free_β
    obtain ⟨c'', hc'', hsupp''⟩ := shiftFan_and_color x β F₁ c' hF₁_ne hc' hF₁_fan hxβ' hyjβ'
    exact ⟨c'', hc'', fun e ↦ by simpa [hF₁_0, hc'_supp e] using hsupp'' e⟩

/-- Key Vizing extension lemma: any valid partial `(M + 1)`-edge-coloring of a finite graph with
all degrees at most `M` can be recolored to cover one additional uncolored edge `s(x, y₀)`. -/
lemma extend_partial_coloring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M)
    {c : Sym2 V → Option (Fin (M + 1))} (hc : IsValidPartial G c)
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none) :
    ∃ c' : Sym2 V → Option (Fin (M + 1)), IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = s(x, y₀) ∨ (c e).isSome := by
  obtain ⟨F, hF, hF0, hFmax⟩ := exists_max_isFan hxy₀ hnone
  have hFne : F ≠ [] := hF.2.2.1
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  obtain ⟨α, hα⟩ := exists_isFree hdeg hc x
  obtain ⟨β, hβ⟩ := exists_isFree hdeg hc (F.getLast hFne)
  by_cases hxβ : IsFree c x β
  · obtain ⟨c', hc', hsupp⟩ := shiftFan_and_color x β F c hFne hc hF hxβ hβ
    exact ⟨c', hc', fun e ↦ by simpa [hF0] using hsupp e⟩
  · simp only [IsFree, not_forall, Classical.not_not] at hxβ
    obtain ⟨z, hz_col⟩ := hxβ
    have hz_mem : z ∈ F := by
      by_contra hz_not
      have hF' : IsFan G c x (F ++ [z]) := by
        refine ⟨List.nodup_append.2 ⟨hF.1, List.nodup_singleton z,
          fun v hv w hw ↦ by rw [List.mem_singleton.1 hw]; exact fun h ↦ hz_not (h ▸ hv)⟩,
          fun y hy ↦ ?_, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact hF.2.1 y hy
          · exact (List.mem_singleton.1 hy) ▸ isValidPartial_adj hc hz_col
        · intro _
          simpa [List.getElem_append_left hFpos] using hF.2.2.2.1 hFne
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < F.length
          · simp only [List.getElem_append_left hil,
              List.getElem_append_left (Nat.lt_of_succ_lt hil)]
            exact hF.2.2.2.2 i hil
          · have hieq : i + 1 = F.length := by omega
            have hi_lt : i < F.length := by omega
            have hlast : F[i]'hi_lt = F.getLast hFne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            refine ⟨β, ?_, ?_⟩
            · simp [hieq, hz_col]
            · simpa [List.getElem_append_left hi_lt, hlast] using hβ
      have hle := hFmax (F ++ [z]) hF' (by simpa [List.getElem_append_left hFpos] using hF0)
      simp at hle
    obtain ⟨j, hj, hFj⟩ := List.getElem_of_mem hz_mem
    have hj_ne : j ≠ 0 := by
      intro h0
      subst h0
      have hnone_z : c s(x, z) = none := hFj ▸ hF.2.2.2.1 hFne
      simp [hz_col] at hnone_z
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
    obtain ⟨c', hc', hsupp⟩ := recolor_via_kempe hc hF hα hβ hj (hFj.symm ▸ hz_col)
    exact ⟨c', hc', fun e ↦ by simpa [hF0] using hsupp e⟩

lemma exists_total_partial_coloring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    ∀ n : ℕ, ∀ c : Sym2 V → Option (Fin (M + 1)),
      IsValidPartial G c →
      (G.edgeFinset.filter fun e ↦ (c e).isNone).card = n →
      ∃ c' : Sym2 V → Option (Fin (M + 1)), IsValidPartial G c' ∧ ∀ e ∈ G.edgeSet, (c' e).isSome
  | 0, c, hc, hcard => by
    refine ⟨c, hc, fun e he ↦ ?_⟩
    by_contra hnot
    have hnone : (c e).isNone := by cases hce : c e <;> simp_all
    have hpos : 0 < (G.edgeFinset.filter fun e ↦ (c e).isNone).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 he, hnone⟩⟩
    omega
  | n + 1, c, hc, hcard => by
    classical
    have hpos : 0 < (G.edgeFinset.filter fun e ↦ (c e).isNone).card := by omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hpos
    obtain ⟨he₀_edge, he₀_none⟩ := Finset.mem_filter.1 he₀
    have he₀_eq_none : c e₀ = none := Option.isNone_iff_eq_none.1 he₀_none
    rcases e₀ with ⟨x, y₀⟩
    obtain ⟨c₁, hc₁, hsupp₁⟩ :=
      extend_partial_coloring hdeg hc (G.mem_edgeFinset.1 he₀_edge) he₀_eq_none
    have hfilt : (G.edgeFinset.filter fun e ↦ (c₁ e).isNone) =
        (G.edgeFinset.filter fun e ↦ (c e).isNone).erase s(x, y₀) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨he, hnone₁⟩
        have hnot_some : ¬ (c₁ e).isSome := by cases hc1e : c₁ e <;> simp_all
        rw [hsupp₁ e, not_or] at hnot_some
        exact ⟨hnot_some.1, he, by cases hce : c e <;> simp_all⟩
      · rintro ⟨hne', he, hnone⟩
        refine ⟨he, ?_⟩
        have hnot_some : ¬ (c e).isSome := by cases hce : c e <;> simp_all
        have hnot_some₁ : ¬ (c₁ e).isSome := by rw [hsupp₁ e]; tauto
        cases hc1e : c₁ e <;> simp_all
    have hcard₁ : (G.edgeFinset.filter fun e ↦ (c₁ e).isNone).card = n := by
      rw [hfilt, Finset.card_erase_of_mem he₀, hcard]; omega
    exact exists_total_partial_coloring hdeg n c₁ hc₁ hcard₁

end Helpers

variable {V : Type*}

/-- **Vizing's edge-coloring theorem (bounded-degree form).** If `G` is a finite simple graph in
which every vertex has degree at most `M`, then its line graph `G.lineGraph` is `(M + 1)`-colorable
(equivalently, `G` admits a proper `(M + 1)`-edge-coloring). -/
theorem colorable_lineGraph_add_one_of_forall_degree_le [Finite V] (G : SimpleGraph V)
    [instLF : G.LocallyFinite] (M : ℕ) (hdeg : ∀ v, G.degree v ≤ M) :
    G.lineGraph.Colorable (M + 1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hdeg' : ∀ v, @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) ≤ M := by
    intro v
    have hcard : @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) =
        @SimpleGraph.degree V G v (instLF v) := by
      rw [← @card_neighborSet_eq_degree V G v (Subtype.fintype (· ∈ G.neighborSet v)),
        ← @card_neighborSet_eq_degree V G v (instLF v)]
      exact @Fintype.card_congr _ _ (Subtype.fintype (· ∈ G.neighborSet v)) (instLF v)
        (Equiv.refl _)
    rw [hcard]
    exact hdeg v
  obtain ⟨c, hc, htot⟩ := exists_total_partial_coloring hdeg'
    (G.edgeFinset.filter fun _ ↦ (none : Option (Fin (M + 1))).isNone).card
    (fun _ ↦ none) (isValidPartial_none G) rfl
  let lab : G.EdgeLabeling (Fin (M + 1)) := fun e ↦ (c e.val).get (htot e.val e.property)
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  refine ⟨lab, ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hc₁ : c s(v, w₁) = some (lab ⟨s(v, w₁), h₁⟩) := (Option.some_get _).symm
  have hc₂ : c s(v, w₂) = some (lab ⟨s(v, w₂), h₂⟩) := (Option.some_get _).symm
  exact hc.2 v w₁ w₂ _ hc₁ (hcol ▸ hc₂)

end VizingProof

end SimpleGraph

namespace MO320282

open SimpleGraph

lemma card_filter_adj_le {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) (a : V) (s : Finset V)
    [DecidablePred (G.Adj a)] : (s.filter (G.Adj a)).card ≤ d := by
  have h1 : ((s.filter (G.Adj a) : Finset V) : Set V) ⊆ G.neighborSet a := by
    intro x hx
    have hx' : x ∈ s ∧ G.Adj a x := by simpa using hx
    exact hx'.2
  have h2 := (Set.encard_le_encard h1).trans (hd a)
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

/-- Greedy colouring of the vertices of a finite set. -/
lemma greedy_finset {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) (s : Finset V) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    have hcard : ((s.filter (G.Adj a)).image c).card <
        (Finset.univ : Finset (Fin (d + 1))).card := by
      calc ((s.filter (G.Adj a)).image c).card ≤ (s.filter (G.Adj a)).card :=
            Finset.card_image_le
        _ ≤ d := card_filter_adj_le G d hd a s
        _ < (Finset.univ : Finset (Fin (d + 1))).card := by simp
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have key : ∀ v ∈ s, G.Adj a v → k ≠ c v := by
      intro v hv hav h
      exact hk (Finset.mem_image.2 ⟨v, by simp [hv, hav], h.symm⟩)
    refine ⟨Function.update c a k, ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd huv (G.loopless.irrefl _)
    · have hva : v ≠ u := fun h => ha (h ▸ hv)
      rw [Function.update_self, Function.update_of_ne hva]
      exact key v hv huv
    · have hua : u ≠ v := fun h => ha (h ▸ hu)
      rw [Function.update_self, Function.update_of_ne hua]
      exact (key u hu huv.symm).symm
    · have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [Function.update_of_ne hua, Function.update_of_ne hva]
      exact hc u hu v hv huv

/-- Greedy colouring with compactness: such a graph has a proper vertex colouring with
`d + 1` colours. -/
theorem vtx_col {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) :
    ∃ p : V → Fin (d + 1), ∀ u v, G.Adj u v → p u ≠ p v := by
  classical
  have hhom : Nonempty (G →g (⊤ : SimpleGraph (Fin (d + 1)))) := by
    apply nonempty_hom_of_forall_finite_subgraph_hom
    intro G' hfin
    have hex := greedy_finset G d hd hfin.toFinset
    let c := hex.choose
    have hc := hex.choose_spec
    exact ⟨fun v => c v.1, fun {x y} h => by
      rw [top_adj]
      exact hc x.1 ((Set.Finite.mem_toFinset hfin).2 x.2) y.1
        ((Set.Finite.mem_toFinset hfin).2 y.2) (G'.adj_sub h)⟩
  obtain ⟨f⟩ := hhom
  exact ⟨f, fun u v h => by simpa using f.map_adj h⟩

/-- Vizing's theorem on the graph induced by a finite set, read back on `Sym2 V`. -/
lemma edge_finite_set {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) (S : Set V) (hS : S.Finite) :
    ∃ g : Sym2 V → Fin (d + 1), ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj u w → v ≠ w →
      g s(u, v) ≠ g s(u, w) := by
  classical
  have : Fintype S := hS.fintype
  let H : SimpleGraph S := G.induce S
  have hdeg : ∀ v, H.degree v ≤ d := by
    intro v
    have h1 : (Subtype.val '' H.neighborSet v) ⊆ G.neighborSet v.1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have h2 : (H.neighborSet v).encard ≤ d := by
      rw [← Subtype.val_injective.encard_image]
      exact (Set.encard_le_encard h1).trans (hd v.1)
    rw [← coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard,
      card_neighborFinset_eq_degree] at h2
    exact_mod_cast h2
  obtain ⟨lab, hlab⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.1
    (H.colorable_lineGraph_add_one_of_forall_degree_le d hdeg)
  rw [isProperEdgeColoring_iff_forall_adj] at hlab
  let g : Sym2 V → Fin (d + 1) := fun z =>
    if h : ∃ e : H.edgeSet, Sym2.map Subtype.val e.1 = z then lab h.choose else 0
  have hg : ∀ (u v : S) (h : H.Adj u v), g s(u.1, v.1) = lab ⟨s(u, v), h⟩ := by
    intro u v h
    have hex : ∃ e : H.edgeSet, Sym2.map Subtype.val e.1 = s(u.1, v.1) :=
      ⟨⟨s(u, v), h⟩, by simp⟩
    simp only [g, dif_pos hex]
    congr 1
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    rw [hex.choose_spec]
    simp
  refine ⟨g, ?_⟩
  intro u hu v hv w hw huv huw hvw heq
  have h1 : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
  have h2 : H.Adj ⟨u, hu⟩ ⟨w, hw⟩ := huw
  rw [hg ⟨u, hu⟩ ⟨v, hv⟩ h1, hg ⟨u, hu⟩ ⟨w, hw⟩ h2] at heq
  have := hlab ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ h1 h2 heq
  exact hvw (congrArg Subtype.val this)

lemma finite_setOf_mem_sym2 {V : Type*} (z : Sym2 V) : {x | x ∈ z}.Finite := by
  induction z using Sym2.ind with
  | h a b =>
    have : {x | x ∈ s(a, b)} = ({a, b} : Set V) := by
      ext x
      simp
    rw [this]
    exact Set.toFinite _

/-- Vizing with compactness: a graph whose vertices all have at most `d` neighbours has a
proper edge colouring with `d + 1` colours. -/
theorem edge_col {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) :
    ∃ e : Sym2 V → Fin (d + 1),
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e s(u, v) ≠ e s(u, w) := by
  classical
  have hhom : Nonempty (G.lineGraph →g (⊤ : SimpleGraph (Fin (d + 1)))) := by
    apply nonempty_hom_of_forall_finite_subgraph_hom
    intro L hL
    let S : Set V := ⋃ e ∈ L.verts, {x | x ∈ (e : Sym2 V)}
    have hS : S.Finite := hL.biUnion (fun e _ => finite_setOf_mem_sym2 (e : Sym2 V))
    have memS : ∀ (e : G.edgeSet), e ∈ L.verts → ∀ x, x ∈ (e : Sym2 V) → x ∈ S := by
      intro e he x hx
      exact Set.mem_biUnion he hx
    have hex := edge_finite_set G d hd S hS
    let g := hex.choose
    have hg := hex.choose_spec
    refine ⟨fun e => g e.1.1, fun {x y} hxy => ?_⟩
    rw [top_adj]
    obtain ⟨hne, v, hv1, hv2⟩ := lineGraph_adj_iff_exists.1 (L.adj_sub hxy)
    rcases x with ⟨⟨z1, hz1⟩, hx⟩
    rcases y with ⟨⟨z2, hz2⟩, hy⟩
    obtain ⟨w1, rfl⟩ := Sym2.mem_iff_exists.1 hv1
    obtain ⟨w2, rfl⟩ := Sym2.mem_iff_exists.1 hv2
    have hvw : w1 ≠ w2 := by
      rintro rfl
      exact hne rfl
    exact hg v (memS _ hx v (Sym2.mem_mk_left _ _)) w1 (memS _ hx w1 (Sym2.mem_mk_right _ _))
      w2 (memS _ hy w2 (Sym2.mem_mk_right _ _)) hz1 hz2 hvw
  obtain ⟨f⟩ := hhom
  refine ⟨fun z => if h : z ∈ G.edgeSet then f ⟨z, h⟩ else 0, ?_⟩
  intro u v w huv huw hvw
  have h1 : s(u, v) ∈ G.edgeSet := huv
  have h2 : s(u, w) ∈ G.edgeSet := huw
  simp only [dif_pos h1, dif_pos h2]
  have hne : (⟨s(u, v), h1⟩ : G.edgeSet) ≠ ⟨s(u, w), h2⟩ := by
    intro h
    have h' := congrArg Subtype.val h
    simp only [Sym2.eq_iff] at h'
    rcases h' with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact hvw h3
    · exact G.loopless.irrefl u (h3 ▸ huv)
  have := f.map_adj (lineGraph_adj_iff_exists.2
    ⟨hne, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
  simpa using this

end MO320282

end LaneOne

namespace MO320282B

open SimpleGraph OMA.S_mo_320282_c2

lemma tc_of_card {V α : Type} [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (c : V → α) (e : Sym2 V → α) (h : IsTotalColoring G c e) (hk : Fintype.card α ≤ k) :
    TotalColorable G k := by
  let f : α ↪ Fin k := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb hk)
  refine ⟨fun v => f (c v), fun z => f (e z), ?_, ?_, ?_⟩
  · intro u v huv hc; exact h.1 u v huv (f.injective hc)
  · intro u v w h1 h2 hvw hc; exact h.2.1 u v w h1 h2 hvw (f.injective hc)
  · intro u v huv hc; exact h.2.2 u v huv (f.injective hc)

lemma tc_mono {V : Type} {G : SimpleGraph V} {k l : ℕ} (h : TotalColorable G k)
    (hkl : k ≤ l) : TotalColorable G l := by
  obtain ⟨c, e, hc⟩ := h
  exact tc_of_card c e hc (by simpa using hkl)

lemma tc_of_iso {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'} {k : ℕ}
    (f : G ≃g G') (h : TotalColorable G k) : TotalColorable G' k := by
  obtain ⟨c, e, h1, h2, h3⟩ := h
  have hadj : ∀ u v, G'.Adj u v → G.Adj (f.symm u) (f.symm v) := fun u v huv =>
    (f.symm.map_adj_iff).2 huv
  refine ⟨fun v => c (f.symm v), fun z => e (Sym2.map f.symm z), ?_, ?_, ?_⟩
  · intro u v huv; exact h1 _ _ (hadj u v huv)
  · intro u v w hv hw hvw
    simp only [Sym2.map_mk]
    exact h2 _ _ _ (hadj u v hv) (hadj u w hw) (fun h => hvw (f.symm.injective h))
  · intro u v huv
    simp only [Sym2.map_mk]
    exact h3 _ _ (hadj u v huv)

/-- The colour of residue `s` in a copy whose missing edge colour is `x`. -/
def F {d m : ℕ} (x : Fin (d + 1)) (s : Fin (m + 1)) : Fin (d + 1) ⊕ {s : Fin (m + 1) // s ≠ 0} :=
  if h : s = 0 then Sum.inl x else Sum.inr ⟨s, h⟩

lemma F_sep {d m : ℕ} (x y : Fin (d + 1)) {a b : Fin (m + 1)} (hab : a ≠ b) : F x a ≠ F y b := by
  unfold F
  split_ifs with ha hb hb
  · exact absurd (ha.trans hb.symm) hab
  · simp
  · simp
  · intro h; simp at h; exact hab h

lemma F_ne_inl {d m : ℕ} {x y : Fin (d + 1)} (hxy : x ≠ y) (a : Fin (m + 1)) :
    F x a ≠ Sum.inl y := by
  unfold F
  split_ifs
  · simpa using hxy
  · simp

lemma missing {V : Type} (G : SimpleGraph V) (d : ℕ) (e : Sym2 V → Fin (d + 1))
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) (g : V) :
    ∃ x : Fin (d + 1), ∀ v, G.Adj g v → e s(g, v) ≠ x := by
  by_contra hc
  push Not at hc
  have hsub : (Set.univ : Set (Fin (d + 1))) ⊆ (fun v => e s(g, v)) '' G.neighborSet g := by
    intro x _
    obtain ⟨v, hv, hx⟩ := hc x
    exact ⟨v, hv, hx⟩
  have h1 := (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans (hd g))
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  norm_cast at h1
  omega

/-- The colouring of Zmazek and Žerovnik. -/
theorem box_lemma {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (d m : ℕ) (hdm : d ≤ m)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d)
    (e : Sym2 V → Fin (d + 1)) (he : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e s(u, v) ≠ e s(u, w))
    (p : V → Fin (d + 1)) (hp : ∀ u v, G.Adj u v → p u ≠ p v)
    (t : W → Fin (m + 1)) (tE : Sym2 W → Fin (m + 1)) (ht : IsTotalColoring H t tE) :
    TotalColorable (G.boxProd H) (d + (m + 1)) := by
  classical
  choose mg hmg using missing G d e hd
  let P : V → Fin (m + 1) := fun g => Fin.castLE (by omega) (p g)
  have hP : ∀ u v, G.Adj u v → P u ≠ P v := fun u v huv h =>
    hp u v huv (Fin.castLE_injective _ h)
  let C : V × W → Fin (d + 1) ⊕ {s : Fin (m + 1) // s ≠ 0} := fun x => F (mg x.1) (t x.2 + P x.1)
  let f : V × W → V × W → Fin (d + 1) ⊕ {s : Fin (m + 1) // s ≠ 0} := fun a b =>
    if a.1 = b.1 then F (mg a.1) (tE s(a.2, b.2) + P a.1) else Sum.inl (e s(a.1, b.1))
  have hf : ∀ a b, f a b = f b a := by
    intro a b
    simp only [f]
    by_cases hab : a.1 = b.1
    · rw [if_pos hab, if_pos hab.symm, hab, Sym2.eq_swap]
    · rw [if_neg hab, if_neg (Ne.symm hab), Sym2.eq_swap]
  let E : Sym2 (V × W) → Fin (d + 1) ⊕ {s : Fin (m + 1) // s ≠ 0} := Sym2.lift ⟨f, hf⟩
  have hE : ∀ a b, E s(a, b) = f a b := fun a b => rfl
  obtain ⟨ht1, ht2, ht3⟩ := ht
  refine tc_of_card C E ⟨?_, ?_, ?_⟩ (by simp; omega)
  · rintro ⟨g, h⟩ ⟨g', h'⟩ huv
    rcases boxProd_adj.1 huv with ⟨hg, rfl⟩ | ⟨hh, rfl⟩
    · apply F_sep
      intro hc
      exact hP g g' hg (add_left_cancel hc)
    · apply F_sep
      intro hc
      exact ht1 h h' hh (add_right_cancel hc)
  · rintro ⟨g, h⟩ ⟨g1, h1⟩ ⟨g2, h2⟩ hv hw hvw
    rw [hE, hE]
    rcases boxProd_adj.1 hv with ⟨hg1, rfl⟩ | ⟨hh1, rfl⟩ <;>
      rcases boxProd_adj.1 hw with ⟨hg2, rfl⟩ | ⟨hh2, rfl⟩
    · simp only [f, if_neg hg1.ne, if_neg hg2.ne]
      intro hc
      have : g1 ≠ g2 := fun h' => hvw (by rw [h'])
      exact he g g1 g2 hg1 hg2 this (Sum.inl_injective hc)
    · simp only [f, if_neg hg1.ne, if_pos rfl]
      intro hc
      exact F_ne_inl (hmg g g1 hg1).symm _ hc.symm
    · simp only [f, if_neg hg2.ne, if_pos rfl]
      exact F_ne_inl (hmg g g2 hg2).symm _
    · simp only [f, if_pos rfl]
      apply F_sep
      intro hc
      have : h1 ≠ h2 := fun h' => hvw (by rw [h'])
      exact ht2 h h1 h2 hh1 hh2 this (add_right_cancel hc)
  · rintro ⟨g, h⟩ ⟨g', h'⟩ huv
    rw [hE]
    rcases boxProd_adj.1 huv with ⟨hg, rfl⟩ | ⟨hh, rfl⟩
    · simp only [f, if_neg hg.ne, C]
      intro hc
      exact F_ne_inl (hmg g g' hg).symm _ hc.symm
    · simp only [f, if_pos rfl, C]
      apply F_sep
      intro hc
      exact ht3 h h' hh (add_right_cancel hc)

theorem part1 (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (d k : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ d) (hk : d + 1 ≤ k) (hH : TotalColorable H k) :
    TotalColorable (G.boxProd H) (d + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, tE, ht⟩ := hH
  obtain ⟨e, he⟩ := MO320282.edge_col G d hd
  obtain ⟨p, hp⟩ := MO320282.vtx_col G d hd
  exact box_lemma G H d m (by omega) hd e he p hp t tE ht

lemma nbr_box {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (g : V) (h : W) :
    ((G.boxProd H).neighborSet (g, h)).encard =
      (G.neighborSet g).encard + (H.neighborSet h).encard := by
  have hs : (G.boxProd H).neighborSet (g, h) =
      (fun v => (v, h)) '' G.neighborSet g ∪ (fun w => (g, w)) '' H.neighborSet h := by
    ext ⟨v, w⟩
    simp only [mem_neighborSet, boxProd_adj, Set.mem_union, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨hv, rfl⟩ | ⟨hw, rfl⟩)
      · exact Or.inl ⟨v, hv, rfl, rfl⟩
      · exact Or.inr ⟨w, hw, rfl, rfl⟩
    · rintro (⟨v', hv, rfl, rfl⟩ | ⟨w', hw, rfl, rfl⟩)
      · exact Or.inl ⟨hv, rfl⟩
      · exact Or.inr ⟨hw, rfl⟩
  rw [hs, Set.encard_union_eq, (Prod.mk_left_injective h).encard_image,
    (Prod.mk_right_injective g).encard_image]
  rw [Set.disjoint_left]
  rintro ⟨v, w⟩ ⟨v', hv, hvv⟩ ⟨w', hw, hww⟩
  simp only [Prod.mk.injEq] at hvv hww
  obtain ⟨rfl, rfl⟩ := hvv
  exact G.irrefl (hww.1 ▸ hv)

lemma max_deg {V : Type} [Nonempty V] (f : V → ℕ∞) (hb : ∃ m : ℕ, ∀ v, f v ≤ m) :
    ∃ m : ℕ, (∀ v, f v ≤ m) ∧ ∃ v, (m : ℕ∞) ≤ f v := by
  classical
  refine ⟨Nat.find hb, Nat.find_spec hb, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hb) with h0 | hpos
  · exact ⟨Classical.arbitrary V, by rw [h0]; simp⟩
  · have := Nat.find_min hb (show Nat.find hb - 1 < Nat.find hb by omega)
    push Not at this
    obtain ⟨v, hv⟩ := this
    refine ⟨v, ?_⟩
    have h1 := Order.add_one_le_of_lt hv
    have h2 : ((Nat.find hb - 1 : ℕ) : ℕ∞) + 1 = (Nat.find hb : ℕ∞) := by
      norm_cast; omega
    rwa [h2] at h1

theorem part2 (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (hG : TCC G) (hH : TCC H) :
    TCC (G.boxProd H) := by
  intro d hd
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun x => isEmptyElim x.1, fun _ => 0, fun u => isEmptyElim u.1,
      fun u => isEmptyElim u.1, fun u => isEmptyElim u.1⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨fun x => isEmptyElim x.2, fun _ => 0, fun u => isEmptyElim u.2,
      fun u => isEmptyElim u.2, fun u => isEmptyElim u.2⟩
  obtain ⟨g0⟩ := id hV
  obtain ⟨h0⟩ := id hW
  have bG : ∀ g, (G.neighborSet g).encard ≤ d := fun g =>
    (le_self_add).trans ((nbr_box G H g h0).symm ▸ hd (g, h0))
  have bH : ∀ h, (H.neighborSet h).encard ≤ d := fun h =>
    (le_add_self).trans ((nbr_box G H g0 h).symm ▸ hd (g0, h))
  obtain ⟨dG, hdG, g1, hg1⟩ := max_deg (fun g => (G.neighborSet g).encard) ⟨d, bG⟩
  obtain ⟨dH, hdH, h1, hh1⟩ := max_deg (fun h => (H.neighborSet h).encard) ⟨d, bH⟩
  have hsum : dG + dH ≤ d := by
    have := (add_le_add hg1 hh1).trans ((nbr_box G H g1 h1).symm ▸ hd (g1, h1))
    exact_mod_cast this
  rcases le_total dG dH with hle | hle
  · exact tc_mono (part1 V W G H dG (dH + 2) hdG (by omega) (hH dH hdH)) (by omega)
  · have := part1 W V H G dH (dG + 2) hdH (by omega) (hG dG hdG)
    exact tc_mono (tc_of_iso (boxProdComm H G) this) (by omega)

theorem part3eq (A B : Type) [AddGroup A] [AddGroup B] (S : Set A) (T : Set B) :
    addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T) = (addCayley S).boxProd (addCayley T) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [addCayley_adj, boxProd_adj, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, ne_eq, Prod.mk.injEq, neg_add_eq_zero]
  constructor
  · rintro ⟨hne, (⟨h1, rfl⟩ | ⟨rfl, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact Or.inl ⟨⟨fun h => hne ⟨h, rfl⟩, Or.inl h1⟩, rfl⟩
    · exact Or.inr ⟨⟨fun h => hne ⟨rfl, h⟩, Or.inl h2⟩, rfl⟩
    · subst h2; exact Or.inl ⟨⟨fun h => hne ⟨h, rfl⟩, Or.inr h1⟩, rfl⟩
    · subst h1; exact Or.inr ⟨⟨fun h => hne ⟨rfl, h⟩, Or.inr h2⟩, rfl⟩
  · rintro (⟨⟨hne, h1 | h1⟩, rfl⟩ | ⟨⟨hne, h2 | h2⟩, rfl⟩)
    · exact ⟨fun h => hne h.1, Or.inl (Or.inl ⟨h1, rfl⟩)⟩
    · exact ⟨fun h => hne h.1, Or.inr (Or.inl ⟨h1, rfl⟩)⟩
    · exact ⟨fun h => hne h.2, Or.inl (Or.inr ⟨rfl, h2⟩)⟩
    · exact ⟨fun h => hne h.2, Or.inr (Or.inr ⟨rfl, h2⟩)⟩

lemma tcc_of_iso {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G ≃g G')
    (h : TCC G) : TCC G' := by
  intro d hd
  refine tc_of_iso f (h d fun v => ?_)
  have : G.neighborSet v = f.symm '' G'.neighborSet (f v) := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro hw; exact ⟨f w, f.map_adj_iff.2 hw, f.symm_apply_apply w⟩
    · rintro ⟨u, hu, rfl⟩
      have := (f.symm.map_adj_iff).2 hu
      rwa [f.symm_apply_apply] at this
  rw [this, f.symm.injective.encard_image]
  exact hd (f v)

theorem part3 (A B : Type) [AddGroup A] [AddGroup B] (S : Set A) (T : Set B) :
    addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T) = (addCayley S).boxProd (addCayley T) ∧
      (TCC (addCayley S) → TCC (addCayley T) →
        TCC (addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T))) := by
  refine ⟨part3eq A B S T, fun hS hT => ?_⟩
  rw [part3eq]
  exact part2 A B _ _ hS hT

lemma single_zero_cons {r : ℕ} {C : Fin (r + 1) → Type} [∀ i, AddGroup (C i)] (s : C 0) :
    (Pi.single 0 s : ∀ i, C i) = Fin.cons s 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

lemma single_succ_cons {r : ℕ} {C : Fin (r + 1) → Type} [∀ i, AddGroup (C i)] (j : Fin r)
    (s : C j.succ) :
    (Pi.single j.succ s : ∀ i, C i) = Fin.cons 0 (Pi.single j s) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [(Fin.succ_ne_zero j).symm]
  · by_cases hk : k = j
    · subst hk; simp
    · simp [hk]

lemma cons_add_cons' {r : ℕ} {C : Fin (r + 1) → Type} [∀ i, AddGroup (C i)] (x x' : C 0)
    (y y' : ∀ j : Fin r, C j.succ) :
    -(Fin.cons x y : ∀ i, C i) + Fin.cons x' y' = Fin.cons (-x + x') (-y + y') := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

lemma mem_union_cons {r : ℕ} (n : Fin (r + 1) → ℕ) (S : ∀ i, Set (ZMod (n i)))
    (a : ZMod (n 0)) (z : ∀ j : Fin r, ZMod (n j.succ)) :
    (Fin.cons a z : ∀ i, ZMod (n i)) ∈ (⋃ i, Pi.single i '' S i : Set (∀ i, ZMod (n i))) ↔
      (a, z) ∈ S 0 ×ˢ ({0} : Set (∀ j : Fin r, ZMod (n j.succ))) ∪
        ({0} : Set (ZMod (n 0))) ×ˢ
          (⋃ j, Pi.single j '' S j.succ : Set (∀ j : Fin r, ZMod (n j.succ))) := by
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, s, hs, he⟩
    induction i using Fin.cases with
    | zero =>
      rw [single_zero_cons] at he
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 he
      exact Or.inl ⟨hs, rfl⟩
    | succ j =>
      rw [single_succ_cons] at he
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 he
      exact Or.inr ⟨rfl, j, s, hs, rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨rfl, j, s, hs, rfl⟩)
    · exact ⟨0, a, ha, single_zero_cons (C := fun i => ZMod (n i)) a⟩
    · exact ⟨j.succ, s, hs, single_succ_cons (C := fun i => ZMod (n i)) j s⟩

theorem part4 (r : ℕ) (n : Fin r → ℕ) (S : ∀ i, Set (ZMod (n i)))
    (hS : ∀ i, TCC (addCayley (S i))) :
    TCC (addCayley (⋃ i, Pi.single i '' S i : Set (∀ i, ZMod (n i)))) := by
  induction r with
  | zero =>
    intro d _
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
    · intro u v h; exact absurd (Subsingleton.elim u v) h.ne
    · intro u v w h; exact absurd (Subsingleton.elim u v) h.ne
    · intro u v h; exact absurd (Subsingleton.elim u v) h.ne
  | succ r ih =>
    have h0 := ih (fun j => n j.succ) (fun j => S j.succ) (fun j => hS j.succ)
    have hp := (part3 _ _ (S 0) _).2 (hS 0) h0
    refine tcc_of_iso ⟨Fin.consEquiv (fun i => ZMod (n i)), ?_⟩ hp
    rintro ⟨a, y⟩ ⟨a', y'⟩
    change (addCayley _).Adj (Fin.cons a y : ∀ i, ZMod (n i)) (Fin.cons a' y') ↔ _
    rw [addCayley_adj, addCayley_adj, cons_add_cons', cons_add_cons', mem_union_cons,
      mem_union_cons]
    simp only [ne_eq, Fin.cons_inj, Prod.mk.injEq, Prod.neg_mk, Prod.mk_add_mk]

theorem part5 : (∀ (m : ℕ) (S : Set (ZMod m)), TCC (addCayley S)) →
    ∀ (r : ℕ) (n : Fin r → ℕ) (S : ∀ i, Set (ZMod (n i))),
      TCC (addCayley (⋃ i, Pi.single i '' S i : Set (∀ i, ZMod (n i)))) :=
  fun h r n S => part4 r n S fun i => h (n i) (S i)

lemma adj3 (u v : ZMod 3) : (addCayley ({1, -1} : Set (ZMod 3))).Adj u v ↔ u ≠ v := by
  rw [addCayley_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u v
  decide

lemma adjB (x y : ZMod 3 × ZMod 3) :
    ((addCayley ({1, -1} : Set (ZMod 3))).boxProd (addCayley ({1, -1} : Set (ZMod 3)))).Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  rw [boxProd_adj, adj3, adj3]

theorem part6 :
    TotalColorable ((addCayley ({1, -1} : Set (ZMod 3))).boxProd
      (addCayley ({1, -1} : Set (ZMod 3)))) 5 ∧
    ¬ TotalColorable ((addCayley ({1, -1} : Set (ZMod 3))).boxProd
      (addCayley ({1, -1} : Set (ZMod 3)))) 4 := by
  constructor
  · let toF : ZMod 3 → Fin 3 := fun x => ⟨x.val, ZMod.val_lt x⟩
    let e : Sym2 (ZMod 3) → Fin 3 := Sym2.lift ⟨fun u v => toF (-(u + v)), fun u v => by
      simp only [add_comm]⟩
    have hd : ∀ v, ((addCayley ({1, -1} : Set (ZMod 3))).neighborSet v).encard ≤ (2 : ℕ) := by
      intro v
      have hs : (addCayley ({1, -1} : Set (ZMod 3))).neighborSet v ⊆ {v + 1, v + 2} := by
        intro w hw
        rw [mem_neighborSet, adj3] at hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        revert v w
        decide
      refine (Set.encard_le_encard hs).trans ((Set.encard_insert_le _ _).trans ?_)
      rw [Set.encard_singleton]
      rfl
    have := box_lemma (addCayley ({1, -1} : Set (ZMod 3))) (addCayley ({1, -1} : Set (ZMod 3)))
      2 2 le_rfl hd e (by
        intro u v w h1 h2 hvw
        rw [adj3] at h1 h2
        simp only [e, Sym2.lift_mk]
        revert u v w
        decide)
      toF (by intro u v h; rw [adj3] at h; revert u v; decide)
      toF e ⟨by intro u v h; rw [adj3] at h; revert u v; decide, by
        intro u v w h1 h2 hvw
        rw [adj3] at h1 h2
        simp only [e, Sym2.lift_mk]
        revert u v w
        decide, by
        intro u v h
        rw [adj3] at h
        simp only [e, Sym2.lift_mk]
        revert u v
        decide⟩
    exact this
  · rintro ⟨c, e, -, h2, h3⟩
    have hl : [c (0, 0), e s((0, 0), (1, 0)), e s((0, 0), (2, 0)), e s((0, 0), (0, 1)),
        e s((0, 0), (0, 2))].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
      and_intros
      all_goals first
        | exact (h3 _ _ (by rw [adjB]; decide)).symm
        | exact h2 _ _ _ (by rw [adjB]; decide) (by rw [adjB]; decide) (by decide)
        | trivial
    have := hl.length_le_card
    simp at this

end MO320282B

theorem OMA.solution : type_of% @OMA.S_mo_320282_c2.main :=
  ⟨MO320282B.part1, MO320282B.part2, MO320282B.part3, MO320282B.part4, MO320282B.part5,
    MO320282B.part6⟩
