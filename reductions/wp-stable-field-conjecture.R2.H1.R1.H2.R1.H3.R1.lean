import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Credit: reduction of odd-prime Kummer closure (`wp-stable-field-conjecture.R2.H1.R1.H2.R1.H3`)
-- via a self-contained proof of Shelah's local 2-rank bound, Poizat's multiplicative
-- connectedness of infinite stable fields (every 0-parameter definable finite-index subgroup of
-- Fˣ equals Fˣ), infinite F_p-linearly independent Kummer classes in Fˣ / (Fˣ)^p, and a 3-way
-- split by characteristic and p-power roots of unity.

namespace OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H3_R1

open OMA.S_wp_stable_field_conjecture
open FirstOrder FirstOrder.Language
open scoped Classical

/-- Characteristic 0 infinite stable fields with all `p`-power roots of unity have no
infinite family of `𝔽_p`-linearly independent Kummer classes in `Fˣ / (Fˣ)^p`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ), Nat.Prime p → 3 ≤ p → ringChar F = 0 →
    Infinite F → IsStableField F →
    (∀ k : ℕ, ∃ ξ : F, orderOf ξ = p ^ k) →
    (∀ N : ℕ, ∃ b : Fin N → Fˣ, ∀ e : Fin N → Fin p,
      (∃ x : F, x ^ p = ∏ i : Fin N, (b i : F) ^ (e i).1) → ∀ i : Fin N, (e i).1 = 0) →
    False

/-- Characteristic 0 infinite stable fields with a maximal finite `p`-power root of unity
have no infinite family of `𝔽_p`-linearly independent Kummer classes in `Fˣ / (Fˣ)^p`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ), Nat.Prime p → 3 ≤ p → ringChar F = 0 →
    Infinite F → IsStableField F →
    (∃ k : ℕ, 1 ≤ k ∧ ∃ ξ : F, orderOf ξ = p ^ k ∧ ∀ w : F, w ^ p ≠ ξ) →
    (∀ N : ℕ, ∃ b : Fin N → Fˣ, ∀ e : Fin N → Fin p,
      (∃ x : F, x ^ p = ∏ i : Fin N, (b i : F) ^ (e i).1) → ∀ i : Fin N, (e i).1 = 0) →
    False

/-- Positive-characteristic (`q ≠ p`) infinite stable fields containing a nontrivial `p`-th
root of unity have no infinite family of `𝔽_p`-linearly independent Kummer classes in
`Fˣ / (Fˣ)^p`. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] (p q : ℕ), Nat.Prime p → 3 ≤ p → Nat.Prime q → q ≠ p →
    ringChar F = q → Infinite F → IsStableField F →
    (∃ ζ : F, ζ ≠ 1 ∧ ζ ^ p = 1) →
    (∀ N : ℕ, ∃ b : Fin N → Fˣ, ∀ e : Fin N → Fin p,
      (∃ x : F, x ^ p = ∏ i : Fin N, (b i : F) ^ (e i).1) → ∀ i : Fin N, (e i).1 = 0) →
    False

section Helpers

/- Part 1: Shelah's local 2-rank bound (binary tree height bound from no N-ladder) -/

private inductive HasTreeP {α β : Type} (R : α → β → Prop) (P : β → Prop) : ℕ → (α → Prop) → Prop
  | zero {S : α → Prop} : (∃ x, S x) → HasTreeP R P 0 S
  | succ {n : ℕ} {S : α → Prop} (b : β) : P b →
      HasTreeP R P n (fun x => S x ∧ ¬ R x b) →
      HasTreeP R P n (fun x => S x ∧ R x b) →
      HasTreeP R P (n + 1) S

private lemma HasTreeP.mono {α β : Type} {R : α → β → Prop} {P Q : β → Prop}
    (hPQ : ∀ b, P b → Q b) :
    ∀ {n : ℕ} {S T : α → Prop}, (∀ x, S x → T x) → HasTreeP R P n S → HasTreeP R Q n T
  | _, _, _, hST, .zero ⟨x, hx⟩ => .zero ⟨x, hST x hx⟩
  | _, _, _, hST, .succ b hb hL hR =>
      .succ b (hPQ b hb)
        (hL.mono hPQ fun x ⟨h1, h2⟩ => ⟨hST x h1, h2⟩)
        (hR.mono hPQ fun x ⟨h1, h2⟩ => ⟨hST x h1, h2⟩)

private lemma HasTreeP.nonempty {α β : Type} {R : α → β → Prop} {P : β → Prop} :
    ∀ {n : ℕ} {S : α → Prop}, HasTreeP R P n S → ∃ x, S x
  | _, _, .zero h => h
  | _, _, .succ _ _ hL _ => let ⟨x, hx, _⟩ := hL.nonempty; ⟨x, hx⟩

private lemma HasTreeP.down {α β : Type} {R : α → β → Prop} {P : β → Prop} :
    ∀ {n m : ℕ} {S : α → Prop}, m ≤ n → HasTreeP R P n S → HasTreeP R P m S
  | _, 0, _, _, h => .zero h.nonempty
  | n + 1, m + 1, _, hmn, .succ b hb hL hR =>
      .succ b hb (hL.down (by omega)) (hR.down (by omega))

private lemma color_prune {α β : Type} {R : α → β → Prop} {Q : β → Prop} (a : α) :
    ∀ {n r s : ℕ} {S : α → Prop}, r + s ≤ n + 1 → HasTreeP R Q n S →
      HasTreeP R (fun b => Q b ∧ R a b) r S ∨ HasTreeP R (fun b => Q b ∧ ¬ R a b) s S
  | _, 0, _, _, _, h => Or.inl (.zero h.nonempty)
  | _, _, 0, _, _, h => Or.inr (.zero h.nonempty)
  | 0, r + 1, s + 1, _, hle, _ => by omega
  | n + 1, r + 1, s + 1, S, hle, .succ b hb hL hR => by
      by_cases hab : R a b
      · rcases color_prune a (r := r) (s := s + 1) (by omega) hL with hLT | hLF
        · rcases color_prune a (r := r) (s := s + 1) (by omega) hR with hRT | hRF
          · exact Or.inl (.succ b ⟨hb, hab⟩ hLT hRT)
          · exact Or.inr (hRF.mono (fun _ h => h) fun _ hx => hx.1)
        · exact Or.inr (hLF.mono (fun _ h => h) fun _ hx => hx.1)
      · rcases color_prune a (r := r + 1) (s := s) (by omega) hL with hLT | hLF
        · exact Or.inl (hLT.mono (fun _ h => h) fun _ hx => hx.1)
        · rcases color_prune a (r := r + 1) (s := s) (by omega) hR with hRT | hRF
          · exact Or.inl (hRT.mono (fun _ h => h) fun _ hx => hx.1)
          · exact Or.inr (.succ b ⟨hb, hab⟩ hLF hRF)

private def ladderBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | r + 1, s + 1 => ladderBound r (s + 1) + ladderBound (r + 1) s + 1

private lemma two_ladders_of_hasTreeP {α β : Type} {R : α → β → Prop} :
    ∀ (r s : ℕ) {Q : β → Prop} {S : α → Prop}, HasTreeP R Q (ladderBound r s) S →
      (∃ (a : Fin r → α) (b : Fin r → β),
        (∀ i, S (a i)) ∧ (∀ j, Q (b j)) ∧ (∀ i j, R (a i) (b j) ↔ i ≤ j)) ∨
      (∃ (a : Fin s → α) (b : Fin s → β),
        (∀ i, S (a i)) ∧ (∀ j, Q (b j)) ∧ (∀ i j, R (a i) (b j) ↔ j < i))
  | 0, _, _, _, _ => Or.inl ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | _, 0, _, _, _ => Or.inr ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | r + 1, s + 1, Q, S, h => by
      have h' : HasTreeP R Q ((ladderBound r (s + 1) + ladderBound (r + 1) s) + 1) S := by simpa [ladderBound] using h
      cases h' with
      | succ b₀ hb₀ hL hR =>
        obtain ⟨a₁, ha₁S, ha₁R⟩ := hR.nonempty
        let r' := ladderBound r (s + 1)
        let s' := ladderBound (r + 1) s + 1
        have hsum : r' + s' ≤ (ladderBound r (s + 1) + ladderBound (r + 1) s) + 1 := by
          dsimp [r', s']; omega
        rcases color_prune a₁ hsum hL with hLT | hLF
        · rcases two_ladders_of_hasTreeP r (s + 1) hLT with ⟨a, b, ha, hb, hmat⟩ | ⟨a, b, ha, hb, hmat⟩
          · refine Or.inl ⟨Fin.cons a₁ a, Fin.cons b₀ b, ?_, ?_, ?_⟩
            · intro i; refine Fin.cases ha₁S (fun i' => (ha i').1) i
            · intro j; refine Fin.cases hb₀ (fun j' => (hb j').1) j
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
              · simpa using ha₁R
              · simpa using (hb j').2
              · simp [show ¬ i'.succ ≤ 0 from by change ¬ (i'.1 + 1 ≤ 0); omega, (ha i').2]
              · simpa [Fin.succ_le_succ_iff] using hmat i' j'
          · exact Or.inr ⟨a, b, fun i => (ha i).1, fun j => (hb j).1, hmat⟩
        · have hLF' : HasTreeP R (fun b => Q b ∧ ¬ R a₁ b) (ladderBound (r + 1) s + 1) (fun x => (S x ∧ ¬ R x b₀)) := hLF
          cases hLF' with
          | succ b₁ hb₁ _ hLR =>
            rcases two_ladders_of_hasTreeP (r + 1) s hLR with ⟨a, b, ha, hb, hmat⟩ | ⟨a, b, ha, hb, hmat⟩
            · exact Or.inl ⟨a, b, fun i => (ha i).1.1, fun j => (hb j).1, hmat⟩
            · refine Or.inr ⟨Fin.cons a₁ a, Fin.cons b₁ b, ?_, ?_, ?_⟩
              · intro i; refine Fin.cases ha₁S (fun i' => (ha i').1.1) i
              · intro j; refine Fin.cases hb₁.1 (fun j' => (hb j').1) j
              · intro i j
                refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
                · simp [hb₁.2]
                · simp [(hb j').2]
                · simpa [Fin.succ_pos] using (ha i').2
                · simpa [Fin.succ_lt_succ_iff] using hmat i' j'


private lemma hasTree_to_OP {α β : Type} {R : α → β → Prop} (N : ℕ)
    (h : HasTreeP R (fun _ => True) (ladderBound (N + 1) (N + 1)) (fun _ => True)) :
    ∃ (a : Fin N → α) (b : Fin N → β), ∀ i j : Fin N, R (a i) (b j) ↔ i < j := by
  rcases two_ladders_of_hasTreeP (N + 1) (N + 1) h with ⟨a, b, _, _, hmat⟩ | ⟨a, b, _, _, hmat⟩
  · refine ⟨fun i => a i.succ, fun j => b j.castSucc, fun i j => ?_⟩
    rw [hmat]
    change i.1 + 1 ≤ j.1 ↔ i.1 < j.1
    omega
  · refine ⟨fun i => a ⟨N - 1 - i.1, by omega⟩, fun j => b ⟨N - 1 - j.1, by omega⟩, fun i j => ?_⟩
    rw [hmat]
    change N - 1 - j.1 < N - 1 - i.1 ↔ i.1 < j.1
    omega

/- Part 2: Boolean algebra ΔExpr and Cantor-Bendixson rank for a binary predicate ψ -/

private inductive ΔExpr : ℕ → Type
  | top : ΔExpr 0
  | bot : ΔExpr 0
  | atom : ΔExpr 2
  | not {d : ℕ} : ΔExpr d → ΔExpr d
  | and {d₁ d₂ : ℕ} : ΔExpr d₁ → ΔExpr d₂ → ΔExpr (d₁ + d₂)
  | or {d₁ d₂ : ℕ} : ΔExpr d₁ → ΔExpr d₂ → ΔExpr (d₁ + d₂)

private def ΔExpr.eval {α : Type} (ψ : α → α × α → Prop) :
    ∀ {d : ℕ}, ΔExpr d → (Fin d → α) → α → Prop
  | _, .top, _, _ => True
  | _, .bot, _, _ => False
  | _, .atom, q, x => ψ x (q 0, q 1)
  | _, .not e, q, x => ¬ e.eval ψ q x
  | _, .and (d₁ := d₁) e₁ e₂, q, x =>
      e₁.eval ψ (fun i => q (Fin.castAdd _ i)) x ∧ e₂.eval ψ (fun j => q (Fin.natAdd d₁ j)) x
  | _, .or (d₁ := d₁) e₁ e₂, q, x =>
      e₁.eval ψ (fun i => q (Fin.castAdd _ i)) x ∨ e₂.eval ψ (fun j => q (Fin.natAdd d₁ j)) x

private def ΔSet {α : Type} (ψ : α → α × α → Prop) (S : α → Prop) : Prop :=
  ∃ (d : ℕ) (e : ΔExpr d) (q : Fin d → α), ∀ x, S x ↔ e.eval ψ q x

private lemma ΔSet.top {α : Type} {ψ : α → α × α → Prop} : ΔSet ψ (fun _ => True) :=
  ⟨0, .top, Fin.elim0, fun _ => Iff.rfl⟩

private lemma ΔSet.bot {α : Type} {ψ : α → α × α → Prop} : ΔSet ψ (fun _ => False) :=
  ⟨0, .bot, Fin.elim0, fun _ => Iff.rfl⟩

private lemma ΔSet.atom {α : Type} {ψ : α → α × α → Prop} (b : α × α) :
    ΔSet ψ (fun x => ψ x b) :=
  ⟨2, .atom, ![b.1, b.2], fun x => by simp [ΔExpr.eval]⟩

private lemma ΔSet.not {α : Type} {ψ : α → α × α → Prop} {S : α → Prop} (h : ΔSet ψ S) :
    ΔSet ψ (fun x => ¬ S x) := by
  obtain ⟨d, e, q, he⟩ := h
  exact ⟨d, .not e, q, fun x => by simp [ΔExpr.eval, he x]⟩

private lemma ΔSet.and {α : Type} {ψ : α → α × α → Prop} {S T : α → Prop}
    (hS : ΔSet ψ S) (hT : ΔSet ψ T) : ΔSet ψ (fun x => S x ∧ T x) := by
  obtain ⟨d₁, e₁, q₁, h₁⟩ := hS
  obtain ⟨d₂, e₂, q₂, h₂⟩ := hT
  refine ⟨d₁ + d₂, .and e₁ e₂, Fin.append q₁ q₂, fun x => ?_⟩
  simp [ΔExpr.eval, h₁ x, h₂ x, Fin.append_left, Fin.append_right]

private lemma ΔSet.or {α : Type} {ψ : α → α × α → Prop} {S T : α → Prop}
    (hS : ΔSet ψ S) (hT : ΔSet ψ T) : ΔSet ψ (fun x => S x ∨ T x) := by
  obtain ⟨d₁, e₁, q₁, h₁⟩ := hS
  obtain ⟨d₂, e₂, q₂, h₂⟩ := hT
  refine ⟨d₁ + d₂, .or e₁ e₂, Fin.append q₁ q₂, fun x => ?_⟩
  simp [ΔExpr.eval, h₁ x, h₂ x, Fin.append_left, Fin.append_right]

private lemma ΔSet.congr {α : Type} {ψ : α → α × α → Prop} {S T : α → Prop}
    (h : ∀ x, S x ↔ T x) (hS : ΔSet ψ S) : ΔSet ψ T := by
  obtain ⟨d, e, q, he⟩ := hS
  exact ⟨d, e, q, fun x => (h x).symm.trans (he x)⟩

private lemma ΔSet.iOr {α ι : Type} {ψ : α → α × α → Prop} (s : Finset ι) {P : ι → α → Prop}
    (hP : ∀ i ∈ s, ΔSet ψ (P i)) : ΔSet ψ (fun x => ∃ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ΔSet.congr (fun x => by simp) ΔSet.bot
  | @insert a s ha ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    exact ΔSet.congr (fun x => by simp) (h1.or h2)

private lemma ΔSet.iAnd {α ι : Type} {ψ : α → α × α → Prop} (s : Finset ι) {P : ι → α → Prop}
    (hP : ∀ i ∈ s, ΔSet ψ (P i)) : ΔSet ψ (fun x => ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ΔSet.congr (fun x => by simp) ΔSet.top
  | @insert a s ha ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    exact ΔSet.congr (fun x => by simp) (h1.and h2)

private theorem ΔSet.to_dnf {α : Type} {ψ : α → α × α → Prop} {S : α → Prop} (h : ΔSet ψ S) :
    ∃ (dnf : List (List ((α × α) × Bool))),
      ∀ x, S x ↔ ∃ c ∈ dnf, ∀ l ∈ c, if l.2 then ψ x l.1 else ¬ ψ x l.1 := by
  obtain ⟨d, e, q, he⟩ := h
  have haux : ∀ {d : ℕ} (e : ΔExpr d) (q : Fin d → α),
      ∃ dnf : List (List ((α × α) × Bool)),
        ∀ x, e.eval ψ q x ↔ ∃ c ∈ dnf, ∀ l ∈ c, if l.2 then ψ x l.1 else ¬ ψ x l.1 := by
    intro d e
    induction e with
    | top => intro q; exact ⟨[ [] ], fun x => by simp [ΔExpr.eval]⟩
    | bot => intro q; exact ⟨[], fun x => by simp [ΔExpr.eval]⟩
    | atom => intro q; exact ⟨[ [((q 0, q 1), true)] ], fun x => by simp [ΔExpr.eval]⟩
    | @or d₁ d₂ e₁ e₂ ih₁ ih₂ =>
      intro q
      obtain ⟨dnf₁, h₁⟩ := ih₁ (fun i => q (Fin.castAdd d₂ i))
      obtain ⟨dnf₂, h₂⟩ := ih₂ (fun j => q (Fin.natAdd d₁ j))
      refine ⟨dnf₁ ++ dnf₂, fun x => ?_⟩
      simp [ΔExpr.eval, h₁ x, h₂ x, List.mem_append, or_and_right, exists_or]
    | @and d₁ d₂ e₁ e₂ ih₁ ih₂ =>
      intro q
      obtain ⟨dnf₁, h₁⟩ := ih₁ (fun i => q (Fin.castAdd d₂ i))
      obtain ⟨dnf₂, h₂⟩ := ih₂ (fun j => q (Fin.natAdd d₁ j))
      refine ⟨dnf₁.flatMap (fun c₁ => dnf₂.map (fun c₂ => c₁ ++ c₂)), fun x => ?_⟩
      simp only [ΔExpr.eval, h₁ x, h₂ x, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
        rcases List.mem_append.mp hl with h' | h'
        · exact hx₁ l h'
        · exact hx₂ l h'
      · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hx⟩
        exact ⟨⟨c₁, hc₁, fun l hl => hx l (List.mem_append_left c₂ hl)⟩,
          ⟨c₂, hc₂, fun l hl => hx l (List.mem_append_right c₁ hl)⟩⟩
    | @not d e ih =>
      intro q
      obtain ⟨dnf, hdnf⟩ := ih q
      have hconj : ∀ cs : List (List ((α × α) × Bool)),
          ∃ out : List (List ((α × α) × Bool)),
            ∀ x, (∀ c ∈ cs, ∃ l ∈ c, ¬ (if l.2 then ψ x l.1 else ¬ ψ x l.1)) ↔
              ∃ c' ∈ out, ∀ l ∈ c', if l.2 then ψ x l.1 else ¬ ψ x l.1 := by
        intro cs
        induction cs with
        | nil => exact ⟨[ [] ], fun x => by simp⟩
        | cons c cs ihc =>
          obtain ⟨out, hout⟩ := ihc
          refine ⟨c.flatMap (fun l => out.map (fun c' => (l.1, !l.2) :: c')), fun x => ?_⟩
          simp only [List.mem_cons, forall_eq_or_imp, hout x, List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨⟨l, hl, hnl⟩, ⟨c', hc', hx'⟩⟩
            refine ⟨(l.1, !l.2) :: c', ⟨l, hl, c', hc', rfl⟩, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · cases hl2 : l.2 <;> simp_all
            · exact hx' u hu'
          · rintro ⟨_, ⟨l, hl, c', hc', rfl⟩, hx⟩
            refine ⟨⟨l, hl, ?_⟩, ⟨c', hc', fun u hu => hx u (List.mem_cons_of_mem _ hu)⟩⟩
            have h0 := hx (l.1, !l.2) (List.mem_cons_self ..)
            cases hl2 : l.2 <;> simp_all
      obtain ⟨out, hout⟩ := hconj dnf
      exact ⟨out, fun x => by
        rw [ΔExpr.eval, hdnf x]
        push Not
        exact hout x⟩
  obtain ⟨dnf, hdnf⟩ := haux e q
  exact ⟨dnf, fun x => (he x).trans (hdnf x)⟩

private def CBRank {α : Type} (ψ : α → α × α → Prop) : ℕ → (α → Prop) → Prop
  | 0, S => ∃ x, S x
  | n + 1, S => ∀ k : ℕ, ∃ D : Fin k → α → Prop,
      (∀ i, ΔSet ψ (D i)) ∧
      (∀ i x, D i x → S x) ∧
      (∀ i j, i ≠ j → ∀ x, ¬ (D i x ∧ D j x)) ∧
      (∀ i, CBRank ψ n (D i))

private lemma CBRank.mono {α : Type} {ψ : α → α × α → Prop} :
    ∀ {n : ℕ} {S T : α → Prop}, (∀ x, S x → T x) → CBRank ψ n S → CBRank ψ n T
  | 0, _, _, hST, ⟨x, hx⟩ => ⟨x, hST x hx⟩
  | _ + 1, _, _, hST, h => fun k =>
      let ⟨D, hDΔ, hDS, hDdisj, hDr⟩ := h k
      ⟨D, hDΔ, fun i x hx => hST x (hDS i x hx), hDdisj, hDr⟩

private lemma CBRank.or_iff {α : Type} {ψ : α → α × α → Prop} :
    ∀ {n : ℕ} {S T : α → Prop}, ΔSet ψ S → ΔSet ψ T →
      (CBRank ψ n (fun x => S x ∨ T x) ↔ CBRank ψ n S ∨ CBRank ψ n T)
  | 0, _, _, _, _ => by
      constructor
      · rintro ⟨x, hx | hx⟩
        · exact Or.inl ⟨x, hx⟩
        · exact Or.inr ⟨x, hx⟩
      · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · exact ⟨x, Or.inl hx⟩
        · exact ⟨x, Or.inr hx⟩
  | n + 1, S, T, hS, hT => by
      constructor
      · intro h
        by_contra hneither
        push Not at hneither
        obtain ⟨hnotS, hnotT⟩ := hneither
        dsimp only [CBRank] at hnotS hnotT
        push Not at hnotS hnotT
        obtain ⟨k₁, hk₁⟩ := hnotS
        obtain ⟨k₂, hk₂⟩ := hnotT
        obtain ⟨D, hDΔ, hDST, hDdisj, hDr⟩ := h (k₁ + k₂)
        let A : Finset (Fin (k₁ + k₂)) := Finset.univ.filter fun i => CBRank ψ n (fun x => D i x ∧ S x)
        let B : Finset (Fin (k₁ + k₂)) := Finset.univ.filter fun i => CBRank ψ n (fun x => D i x ∧ T x)
        have hcov : Finset.univ ⊆ A ∪ B := fun i _ => by
          have heq : ∀ x, D i x ↔ (D i x ∧ S x) ∨ (D i x ∧ T x) := fun x =>
            ⟨fun hx => (hDST i x hx).imp (fun h1 => ⟨hx, h1⟩) (fun h2 => ⟨hx, h2⟩),
             fun hx => hx.elim And.left And.left⟩
          have hr : CBRank ψ n (fun x => (D i x ∧ S x) ∨ (D i x ∧ T x)) :=
            (hDr i).mono fun x hx => (heq x).mp hx
          rcases (CBRank.or_iff ((hDΔ i).and hS) ((hDΔ i).and hT)).mp hr with h1 | h2
          · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
        have hcard : k₁ + k₂ ≤ A.card + B.card := by
          have h1 := Finset.card_le_card hcov
          have h2 := Finset.card_union_le A B
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          omega
        by_cases hA : k₁ ≤ A.card
        · let e := A.equivFin
          let g : Fin k₁ → Fin (k₁ + k₂) := fun j => (e.symm ⟨j.1, lt_of_lt_of_le j.2 hA⟩).1
          have hg_inj : Function.Injective g := fun j₁ j₂ hj => by
            have := e.symm.injective (Subtype.ext hj)
            exact Fin.ext (by simpa using congrArg Fin.val this)
          obtain ⟨j, hj⟩ := hk₁ (fun j x => D (g j) x ∧ S x)
            (fun j => (hDΔ (g j)).and hS)
            (fun _ _ h => h.2)
            (fun j₁ j₂ hj x h1 h2 => hDdisj (g j₁) (g j₂) (fun he => hj (hg_inj he)) x ⟨h1.1, h2.1⟩)
          exact hj (Finset.mem_filter.mp (e.symm ⟨j.1, lt_of_lt_of_le j.2 hA⟩).2).2
        · have hB : k₂ ≤ B.card := by omega
          let e := B.equivFin
          let g : Fin k₂ → Fin (k₁ + k₂) := fun j => (e.symm ⟨j.1, lt_of_lt_of_le j.2 hB⟩).1
          have hg_inj : Function.Injective g := fun j₁ j₂ hj => by
            have := e.symm.injective (Subtype.ext hj)
            exact Fin.ext (by simpa using congrArg Fin.val this)
          obtain ⟨j, hj⟩ := hk₂ (fun j x => D (g j) x ∧ T x)
            (fun j => (hDΔ (g j)).and hT)
            (fun _ _ h => h.2)
            (fun j₁ j₂ hj x h1 h2 => hDdisj (g j₁) (g j₂) (fun he => hj (hg_inj he)) x ⟨h1.1, h2.1⟩)
          exact hj (Finset.mem_filter.mp (e.symm ⟨j.1, lt_of_lt_of_le j.2 hB⟩).2).2
      · rintro (h | h)
        · exact h.mono fun _ => Or.inl
        · exact h.mono fun _ => Or.inr

private lemma CBRank.nonempty {α : Type} {ψ : α → α × α → Prop} :
    ∀ {n : ℕ} {S : α → Prop}, CBRank ψ n S → ∃ x, S x
  | 0, _, h => h
  | _ + 1, _, h =>
      let ⟨_D, _, hDS, _, hDr⟩ := h 1
      let ⟨x, hx⟩ := (hDr 0).nonempty
      ⟨x, hDS 0 x hx⟩

private lemma CBRank.iOr_iff {α ι : Type} {ψ : α → α × α → Prop} {n : ℕ}
    (s : Finset ι) {P : ι → α → Prop} (hP : ∀ i ∈ s, ΔSet ψ (P i))
    (h : CBRank ψ n (fun x => ∃ i ∈ s, P i x)) :
    ∃ i ∈ s, CBRank ψ n (P i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨_, hx⟩ := h.nonempty
    simp at hx
  | @insert a s ha ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 : ΔSet ψ (fun x => ∃ i ∈ s, P i x) := ΔSet.iOr s fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have h' : CBRank ψ n (fun x => P a x ∨ ∃ i ∈ s, P i x) := h.mono fun x hx => by simpa using hx
    rcases (CBRank.or_iff h1 h2).mp h' with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · obtain ⟨i, hi, hri⟩ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi)) hs'
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private lemma CBRank.down {α : Type} {ψ : α → α × α → Prop} :
    ∀ {n m : ℕ} {S : α → Prop}, m ≤ n → CBRank ψ n S → CBRank ψ m S
  | _, 0, _, _, h => h.nonempty
  | _ + 1, m + 1, _, hmn, h => fun k =>
      let ⟨D, hDΔ, hDS, hDdisj, hDr⟩ := h k
      ⟨D, hDΔ, hDS, hDdisj, fun i => (hDr i).down (by omega)⟩

private lemma CBRank.to_hasTreeP {α : Type} {ψ : α → α × α → Prop} :
    ∀ {n : ℕ} {S : α → Prop}, CBRank ψ n S → HasTreeP ψ (fun _ => True) n S
  | 0, _, h => .zero h
  | n + 1, S, h => by
      obtain ⟨D, hDΔ, hDS, hDdisj, hDr⟩ := h 2
      obtain ⟨dnf, hdnf⟩ := (hDΔ 0).to_dnf
      have hcov : CBRank ψ n (fun x => ∃ c ∈ dnf.toFinset, ∀ l ∈ c, if l.2 then ψ x l.1 else ¬ ψ x l.1) :=
        (hDr 0).mono fun x hx => by
          obtain ⟨c, hc, hcx⟩ := (hdnf x).mp hx
          exact ⟨c, List.mem_toFinset.mpr hc, hcx⟩
      have hconjΔ : ∀ c : List ((α × α) × Bool), ΔSet ψ (fun x => ∀ l ∈ c, if l.2 then ψ x l.1 else ¬ ψ x l.1) :=
        fun c => ΔSet.congr (fun x => by simp) (ΔSet.iAnd (P := fun l x => if l.2 then ψ x l.1 else ¬ ψ x l.1) c.toFinset fun l _ => by
          cases hl : l.2
          · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1).not
          · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1))
      obtain ⟨c, hc, hcr⟩ := CBRank.iOr_iff dnf.toFinset (fun c _ => hconjΔ c) hcov
      have hD1cov : CBRank ψ n (fun x => ∃ l ∈ c.toFinset, D 1 x ∧ ¬ (if l.2 then ψ x l.1 else ¬ ψ x l.1)) :=
        (hDr 1).mono fun x hx => by
          by_contra hall
          push Not at hall
          have h0 : D 0 x := (hdnf x).mpr ⟨c, List.mem_toFinset.mp hc, fun l hl => hall l (List.mem_toFinset.mpr hl) hx⟩
          exact hDdisj 0 1 (by decide) x ⟨h0, hx⟩
      have hlitΔ : ∀ l : (α × α) × Bool, ΔSet ψ (fun x => D 1 x ∧ ¬ (if l.2 then ψ x l.1 else ¬ ψ x l.1)) :=
        fun l => (hDΔ 1).and (by
          cases hl : l.2
          · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1)
          · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1).not)
      obtain ⟨l, hl, hlr'⟩ := CBRank.iOr_iff c.toFinset (fun l _ => hlitΔ l) hD1cov
      have hCt_sub_S : ∀ x, (∀ u ∈ c, if u.2 then ψ x u.1 else ¬ ψ x u.1) → S x := fun x hx =>
        hDS 0 x ((hdnf x).mpr ⟨c, List.mem_toFinset.mp hc, hx⟩)
      have hD1_sub : ∀ x, (D 1 x ∧ ¬ (if l.2 then ψ x l.1 else ¬ ψ x l.1)) → S x := fun x hx => hDS 1 x hx.1
      cases hl2 : l.2
      · have hL : HasTreeP ψ (fun _ => True) n (fun x => S x ∧ ¬ ψ x l.1) :=
          (hcr.mono fun x hx => ⟨hCt_sub_S x hx, by simpa [hl2] using hx l (List.mem_toFinset.mp hl)⟩).to_hasTreeP
        have hR : HasTreeP ψ (fun _ => True) n (fun x => S x ∧ ψ x l.1) :=
          (hlr'.mono fun x hx => ⟨hD1_sub x hx, by simpa [hl2] using hx.2⟩).to_hasTreeP
        exact .succ l.1 trivial hL hR
      · have hL : HasTreeP ψ (fun _ => True) n (fun x => S x ∧ ¬ ψ x l.1) :=
          (hlr'.mono fun x hx => ⟨hD1_sub x hx, by simpa [hl2] using hx.2⟩).to_hasTreeP
        have hR : HasTreeP ψ (fun _ => True) n (fun x => S x ∧ ψ x l.1) :=
          (hcr.mono fun x hx => ⟨hCt_sub_S x hx, by simpa [hl2] using hx l (List.mem_toFinset.mp hl)⟩).to_hasTreeP
        exact .succ l.1 trivial hL hR

/- Part 3: Generalized additive connectedness & first-order HasTree formula -/

private lemma stable_addSubgroup_eq_top_of_finiteIndex_params
    {F : Type} [Field F] [Infinite F] (hstab : IsStableField F)
    (G : AddSubgroup F) {d : ℕ} (q : Fin d → F)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin (1 + d)))
    (hφ : let := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x c : F), φ.Realize (Sum.elim (fun _ => x) (Fin.append (fun _ => c) q)) ↔ ∃ y ∈ G, c * y = x)
    (hfin : G.index ≠ 0) :
    G = ⊤ := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  let H : F → AddSubgroup F := fun c =>
    { carrier := {x : F | ∃ y ∈ G, c * y = x}
      add_mem' := by rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩; exact ⟨y₁ + y₂, G.add_mem hy₁ hy₂, by ring⟩
      zero_mem' := ⟨0, G.zero_mem, by ring⟩
      neg_mem' := by rintro _ ⟨y, hy, rfl⟩; exact ⟨-y, G.neg_mem hy, by ring⟩ }
  obtain ⟨N, hN⟩ := hstab 1 (1 + d) φ
  have hirred : ¬ ∃ (a : Fin N → F) (b : Fin N → F), ∀ i j : Fin N, a i ∈ H (b j) ↔ i ≠ j := by
    rintro ⟨a, b, hab⟩
    apply hN
    let c : Fin N → Fin 1 → F := fun i _ => ∑ t ∈ Finset.univ.filter (fun t : Fin N => t ≤ i), a t
    refine ⟨c, fun j => Fin.append (fun _ => b j) q, fun i j => ?_⟩
    rw [hφ (c i 0) (b j)]
    change c i 0 ∈ H (b j) ↔ i < j
    constructor
    · intro hc
      by_contra hge
      have hji : j ≤ i := le_of_not_gt hge
      have hmem_j : j ∈ Finset.univ.filter (fun t : Fin N => t ≤ i) := by simp [hji]
      have hsplit : c i 0 = a j + ∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a t :=
        (Finset.add_sum_erase _ _ hmem_j).symm
      have hrest : (∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a t) ∈ H (b j) :=
        AddSubgroup.sum_mem (H (b j)) fun t ht => (hab t j).mpr (Finset.ne_of_mem_erase ht)
      rw [hsplit] at hc
      exact (hab j j).mp (by simpa using (H (b j)).sub_mem hc hrest) rfl
    · intro hij
      exact AddSubgroup.sum_mem (H (b j)) fun t ht =>
        (hab t j).mpr (ne_of_lt (lt_of_le_of_lt (Finset.mem_filter.mp ht).2 hij))
  have hidx_scale : ∀ c : F, c ≠ 0 → (H c).index = G.index := by
    intro c hc
    have hmap_mem : G ≤ (H c).comap (AddMonoidHom.mulLeft c) := fun x hx => ⟨x, hx, rfl⟩
    let qmap : (F ⧸ G) → (F ⧸ H c) := QuotientAddGroup.map G (H c) (AddMonoidHom.mulLeft c) hmap_mem
    have hbij : Function.Bijective qmap := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with
        | H x₁ =>
          induction q₂ using QuotientAddGroup.induction_on with
          | H x₂ =>
            change QuotientAddGroup.mk (c * x₁) = QuotientAddGroup.mk (c * x₂) at hq
            rw [QuotientAddGroup.eq] at hq ⊢
            obtain ⟨y, hyG, hy⟩ := hq
            have hxy : y = -x₁ + x₂ := mul_left_cancel₀ hc (by simpa [mul_add] using hy)
            rwa [← hxy]
      · intro q'
        induction q' using QuotientAddGroup.induction_on with
        | H x =>
          refine ⟨QuotientAddGroup.mk (c⁻¹ * x), ?_⟩
          change QuotientAddGroup.mk (c * (c⁻¹ * x)) = QuotientAddGroup.mk x
          rw [mul_inv_cancel_left₀ hc]
    exact (Nat.card_congr (Equiv.ofBijective qmap hbij)).symm
  have hirred_sub : ∀ s : Finset F, (∀ c ∈ s, c ≠ 0) →
      ∃ t ⊆ s, (⨅ c ∈ t, H c) = (⨅ c ∈ s, H c) ∧
        ∀ c ∈ t, ¬ ((⨅ d ∈ t.erase c, H d) ≤ H c) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      by_cases h : ∀ c ∈ s, ¬ ((⨅ d ∈ s.erase c, H d) ≤ H c)
      · exact ⟨s, Finset.Subset.refl s, rfl, h⟩
      · push Not at h
        obtain ⟨c, hc, hle⟩ := h
        obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ := ih (s.erase c) (Finset.erase_ssubset hc)
          fun d hd => hs d (Finset.mem_of_mem_erase hd)
        refine ⟨t, ht_sub.trans (Finset.erase_subset c s), ht_eq.trans ?_, ht_irred⟩
        apply le_antisymm
        · refine le_iInf fun d => le_iInf fun hd => ?_
          by_cases hdc : d = c
          · subst hdc; exact hle
          · exact iInf₂_le d (Finset.mem_erase.mpr ⟨hdc, hd⟩)
        · exact le_iInf fun d => le_iInf fun hd => iInf₂_le d (Finset.mem_of_mem_erase hd)
  have hcard_lt : ∀ t : Finset F,
      (∀ c ∈ t, ¬ ((⨅ d ∈ t.erase c, H d) ≤ H c)) → t.card < N := by
    intro t ht
    by_contra hge; push Not at hge
    let e := t.equivFin
    let g : Fin N → F := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1
    have hg_mem : ∀ i : Fin N, g i ∈ t := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
    have hg_inj : Function.Injective g := fun i j hij =>
      Fin.ext (by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext hij)))
    have hpick : ∀ i : Fin N, ∃ a : F, a ∉ H (g i) ∧ ∀ j : Fin N, j ≠ i → a ∈ H (g j) := fun i => by
      obtain ⟨a, ha_in, ha_out⟩ := SetLike.not_le_iff_exists.mp (ht (g i) (hg_mem i))
      exact ⟨a, ha_out, fun j hji =>
        ((iInf₂_le (g j) (Finset.mem_erase.mpr ⟨fun h => hji (hg_inj h), hg_mem j⟩)) : (⨅ d ∈ t.erase (g i), H d) ≤ H (g j)) ha_in⟩
    choose a ha_out ha_in using hpick
    exact hirred ⟨a, g, fun i j => ⟨fun hm hij => by subst hij; exact ha_out i hm, fun hij => ha_in i j hij.symm⟩⟩
  have hidx_le : ∀ s : Finset F, (∀ c ∈ s, c ≠ 0) → (⨅ c ∈ s, H c).index ≤ G.index ^ N := by
    intro s hs
    obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ := hirred_sub s hs
    rw [← ht_eq]
    have hmul_le : ∀ u : Finset F, (∀ c ∈ u, c ≠ 0) → (⨅ c ∈ u, H c).index ≤ G.index ^ u.card := by
      intro u
      induction u using Finset.induction with
      | empty => intro _; simp
      | @insert c u hcu ih =>
        intro hu
        have hstep : (⨅ d ∈ insert c u, H d) = H c ⊓ (⨅ d ∈ u, H d) := by
          simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
        rw [hstep, Finset.card_insert_of_notMem hcu, pow_succ, mul_comm]
        have h1 : (H c ⊓ (⨅ d ∈ u, H d)).index ≤ (H c).index * (⨅ d ∈ u, H d).index :=
          AddSubgroup.index_inf_le
        rw [hidx_scale c (hu c (Finset.mem_insert_self c u))] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (ih fun d hd => hu d (Finset.mem_insert_of_mem hd)))
    exact (hmul_le t fun c hc => hs c (ht_sub hc)).trans
      (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr hfin) (hcard_lt t ht_irred).le)
  let idxSet : Set ℕ := {k : ℕ | ∃ s : Finset F, (∀ c ∈ s, c ≠ 0) ∧ (⨅ c ∈ s, H c).index = k}
  have hne_idx : idxSet.Nonempty := ⟨1, ∅, by simp, by simp⟩
  have hbdd_idx : BddAbove idxSet := ⟨G.index ^ N, by rintro _ ⟨s, hs, rfl⟩; exact hidx_le s hs⟩
  obtain ⟨s₀, hs₀_nz, hs₀_max⟩ := Nat.sSup_mem hne_idx hbdd_idx
  let I : AddSubgroup F := ⨅ c ∈ s₀, H c
  have hI_fin : I.index ≠ 0 := by
    have hge : 1 ≤ sSup idxSet := le_csSup hbdd_idx (show 1 ∈ idxSet from ⟨∅, by simp, by simp⟩)
    rw [show I.index = sSup idxSet from hs₀_max]; omega
  have hI_le : ∀ c : F, c ≠ 0 → I ≤ H c := by
    intro c hc; by_contra hnot
    have hlt_sub : I ⊓ H c < I := lt_of_le_of_ne inf_le_left fun heq => hnot (heq ▸ inf_le_right)
    have hstrict : I.index < (I ⊓ H c).index := by
      have hrel : (I ⊓ H c).index = (AddSubgroup.addSubgroupOf (I ⊓ H c) I).index * I.index :=
        (AddSubgroup.relIndex_mul_index (inf_le_left : I ⊓ H c ≤ I)).symm
      have hrel_gt : 1 < (AddSubgroup.addSubgroupOf (I ⊓ H c) I).index := by
        by_contra hle1; push Not at hle1
        have hpos_rel : (AddSubgroup.addSubgroupOf (I ⊓ H c) I).index ≠ 0 := fun hz => by
          have hfin_inf : (I ⊓ H c).index ≠ 0 :=
            AddSubgroup.index_inf_ne_zero hI_fin (by rw [hidx_scale c hc]; exact hfin)
          rw [hrel, hz, zero_mul] at hfin_inf; exact hfin_inf rfl
        have htop := AddSubgroup.index_eq_one.mp (show (AddSubgroup.addSubgroupOf (I ⊓ H c) I).index = 1 by omega)
        exact hlt_sub.not_ge fun x hx => (by rw [htop]; trivial : (⟨x, hx⟩ : I) ∈ AddSubgroup.addSubgroupOf (I ⊓ H c) I)
      rw [hrel]; nlinarith [Nat.one_le_iff_ne_zero.mpr hI_fin]
    have hmem_new : (I ⊓ H c).index ∈ idxSet :=
      ⟨insert c s₀, fun d hd => (Finset.mem_insert.mp hd).elim (fun h => h ▸ hc) (hs₀_nz d),
        by change (⨅ d ∈ insert c s₀, H d).index = (I ⊓ H c).index; congr 1; rw [Finset.iInf_insert, inf_comm]⟩
    exact lt_irrefl _ (lt_of_lt_of_le hstrict (hs₀_max ▸ le_csSup hbdd_idx hmem_new))
  have hI_ne_bot : I ≠ ⊥ := fun hbot => by
    rw [hbot, AddSubgroup.index_bot] at hI_fin; exact hI_fin Nat.card_eq_zero_of_infinite
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI_ne_bot (le_antisymm (fun x hx => by simpa using hall x hx) bot_le)
  have htop_I : I = ⊤ := by
    ext x; simp only [AddSubgroup.mem_top, iff_true]
    by_cases hx0 : x = 0
    · exact hx0 ▸ I.zero_mem
    · change x ∈ ⨅ c ∈ s₀, H c
      rw [AddSubgroup.mem_iInf]; intro c; rw [AddSubgroup.mem_iInf]; intro hc
      obtain ⟨y, hyG, hy⟩ := hI_le ((x * z⁻¹)⁻¹ * c)
        (mul_ne_zero (inv_ne_zero (mul_ne_zero hx0 (inv_ne_zero hz0))) (hs₀_nz c hc)) hzI
      exact ⟨y, hyG, by have := congrArg ((x * z⁻¹) * ·) hy; field_simp [hx0, hz0] at this ⊢; linear_combination this⟩
  ext x; simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨y, hyG, hy⟩ := hI_le 1 one_ne_zero (by rw [htop_I]; trivial : x ∈ I)
  have hy' : y = x := by simpa only [one_mul] using hy
  exact hy' ▸ hyG

private def powTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => powTerm t n * t

private lemma realize_powTerm {F α : Type*} [Field F] (t : Language.ring.Term α) (n : ℕ) (v : α → F) :
    let := FirstOrder.Ring.compatibleRingOfRing F
    (powTerm t n).realize v = (t.realize v) ^ n := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  induction n with
  | zero => simp [powTerm]
  | succ n ih => simp [powTerm, ih, pow_succ]

private def exF {n : ℕ} (φ : Language.ring.Formula (Fin (n + 1))) : Language.ring.Formula (Fin n) :=
  (BoundedFormula.relabel (fun i : Fin (n + 1) =>
    if h : i.1 < n then Sum.inl ⟨i.1, h⟩ else Sum.inr (0 : Fin 1)) φ).ex

private lemma realize_exF {F : Type*} [Field F] [FirstOrder.Ring.CompatibleRing F] {n : ℕ}
    (φ : Language.ring.Formula (Fin (n + 1))) (v : Fin n → F) :
    (exF φ).Realize v ↔ ∃ x : F, φ.Realize (Fin.snoc v x) := by
  rw [Formula.Realize, exF, BoundedFormula.realize_ex]
  refine exists_congr fun x => ?_
  rw [BoundedFormula.realize_relabel]
  have hfun : (Sum.elim v (Fin.snoc (default : Fin 0 → F) x ∘ Fin.castAdd 0) ∘
      fun i : Fin (n + 1) => if h : i.1 < n then Sum.inl ⟨i.1, h⟩ else Sum.inr (0 : Fin 1)) =
      Fin.snoc v x := by
    ext i; dsimp only [Function.comp_apply]
    by_cases hi : i.1 < n
    · rw [dif_pos hi]; simp only [Sum.elim_inl, Fin.snoc, dif_pos hi]; rfl
    · rw [dif_neg hi]; simp only [Sum.elim_inr]
      have hlast : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      rw [hlast, Fin.snoc_last]; simp [Fin.snoc]
  have hxs : (Fin.snoc (default : Fin 0 → F) x ∘ Fin.natAdd 1) = (default : Fin 0 → F) :=
    funext fun i => i.elim0
  rw [hfun, hxs]; exact Iff.rfl

private def allF {n : ℕ} (φ : Language.ring.Formula (Fin (n + 1))) : Language.ring.Formula (Fin n) :=
  (exF φ.not).not

private lemma realize_allF {F : Type*} [Field F] [FirstOrder.Ring.CompatibleRing F] {n : ℕ}
    (φ : Language.ring.Formula (Fin (n + 1))) (v : Fin n → F) :
    (allF φ).Realize v ↔ ∀ x : F, φ.Realize (Fin.snoc v x) := by
  rw [allF, Formula.realize_not, realize_exF]
  simp only [Formula.realize_not, not_exists, not_not]

private def iffF {n : ℕ} (φ ψ : Language.ring.Formula (Fin n)) : Language.ring.Formula (Fin n) :=
  (φ ⊓ ψ) ⊔ (φ.not ⊓ ψ.not)

private lemma realize_iffF {F : Type*} [Field F] [FirstOrder.Ring.CompatibleRing F] {n : ℕ}
    (φ ψ : Language.ring.Formula (Fin n)) (v : Fin n → F) :
    (iffF φ ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  rw [iffF, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_not, Formula.realize_not]
  tauto

private def ΔExpr.toFormula (ψF : Language.ring.Formula (Fin 3)) :
    ∀ {d : ℕ}, ΔExpr d → Language.ring.Formula (Fin (d + 1))
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .atom => ψF
  | _, .not e => (e.toFormula ψF).not
  | _, .and (d₁ := d₁) (d₂ := d₂) e₁ e₂ =>
      (e₁.toFormula ψF).relabel (Fin.lastCases (Fin.last (d₁ + d₂)) fun i => (Fin.castAdd d₂ i).castSucc) ⊓
      (e₂.toFormula ψF).relabel (Fin.lastCases (Fin.last (d₁ + d₂)) fun j => (Fin.natAdd d₁ j).castSucc)
  | _, .or (d₁ := d₁) (d₂ := d₂) e₁ e₂ =>
      (e₁.toFormula ψF).relabel (Fin.lastCases (Fin.last (d₁ + d₂)) fun i => (Fin.castAdd d₂ i).castSucc) ⊔
      (e₂.toFormula ψF).relabel (Fin.lastCases (Fin.last (d₁ + d₂)) fun j => (Fin.natAdd d₁ j).castSucc)

private lemma ΔExpr.realize_toFormula {F : Type} [Field F] [FirstOrder.Ring.CompatibleRing F]
    (ψ : F → F × F → Prop) (ψF : Language.ring.Formula (Fin 3))
    (hψ : ∀ (a b x : F), ψF.Realize ![a, b, x] ↔ ψ x (a, b)) :
    ∀ {d : ℕ} (e : ΔExpr d) (q : Fin d → F) (x : F),
      (e.toFormula ψF).Realize (Fin.snoc q x) ↔ e.eval ψ q x := by
  intro d e
  induction e with
  | top => intro q x; simp [ΔExpr.toFormula, ΔExpr.eval]
  | bot => intro q x; simp [ΔExpr.toFormula, ΔExpr.eval]
  | atom =>
    intro q x
    have hv : Fin.snoc q x = ![q 0, q 1, x] := by ext i; fin_cases i <;> simp [Fin.snoc]
    rw [ΔExpr.toFormula, hv, hψ]; rfl
  | not e ih => intro q x; simp [ΔExpr.toFormula, ΔExpr.eval, ih q x]
  | @and d₁ d₂ e₁ e₂ ih₁ ih₂ =>
    intro q x
    rw [ΔExpr.toFormula, Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
    have h1 : Fin.snoc q x ∘ Fin.lastCases (Fin.last (d₁ + d₂)) (fun i => (Fin.castAdd d₂ i).castSucc) =
        Fin.snoc (fun i => q (Fin.castAdd d₂ i)) x := by
      ext i; refine Fin.lastCases (by simp) (fun i' => by simp [Fin.snoc_castSucc]) i
    have h2 : Fin.snoc q x ∘ Fin.lastCases (Fin.last (d₁ + d₂)) (fun j => (Fin.natAdd d₁ j).castSucc) =
        Fin.snoc (fun j => q (Fin.natAdd d₁ j)) x := by
      ext j; refine Fin.lastCases (by simp) (fun j' => by simp [Fin.snoc, show d₁ + j'.1 < d₁ + d₂ by omega]; congr 1) j
    rw [h1, h2, ih₁, ih₂]; rfl
  | @or d₁ d₂ e₁ e₂ ih₁ ih₂ =>
    intro q x
    rw [ΔExpr.toFormula, Formula.realize_sup, Formula.realize_relabel, Formula.realize_relabel]
    have h1 : Fin.snoc q x ∘ Fin.lastCases (Fin.last (d₁ + d₂)) (fun i => (Fin.castAdd d₂ i).castSucc) =
        Fin.snoc (fun i => q (Fin.castAdd d₂ i)) x := by
      ext i; refine Fin.lastCases (by simp) (fun i' => by simp [Fin.snoc_castSucc]) i
    have h2 : Fin.snoc q x ∘ Fin.lastCases (Fin.last (d₁ + d₂)) (fun j => (Fin.natAdd d₁ j).castSucc) =
        Fin.snoc (fun j => q (Fin.natAdd d₁ j)) x := by
      ext j; refine Fin.lastCases (by simp) (fun j' => by simp [Fin.snoc, show d₁ + j'.1 < d₁ + d₂ by omega]; congr 1) j
    rw [h1, h2, ih₁, ih₂]; rfl

private def hasTreeF (ψF : Language.ring.Formula (Fin 3)) :
    ℕ → ∀ {k : ℕ}, Language.ring.Formula (Fin (k + 1)) → Language.ring.Formula (Fin k)
  | 0, _, S => exF S
  | m + 1, k, S =>
      let Sshift : Language.ring.Formula (Fin (k + 3)) :=
        S.relabel (Fin.lastCases (Fin.last (k + 2)) fun i => i.castSucc.castSucc.castSucc)
      let ψshift : Language.ring.Formula (Fin (k + 3)) :=
        ψF.relabel ![⟨k, by omega⟩, ⟨k + 1, by omega⟩, Fin.last (k + 2)]
      exF (exF (hasTreeF ψF m (Sshift ⊓ ψshift.not) ⊓ hasTreeF ψF m (Sshift ⊓ ψshift)))

private lemma realize_hasTreeF {F : Type} [Field F] [FirstOrder.Ring.CompatibleRing F]
    (ψ : F → F × F → Prop) (ψF : Language.ring.Formula (Fin 3))
    (hψ : ∀ (a b x : F), ψF.Realize ![a, b, x] ↔ ψ x (a, b)) :
    ∀ (m : ℕ) {k : ℕ} (S : Language.ring.Formula (Fin (k + 1))) (v : Fin k → F),
      (hasTreeF ψF m S).Realize v ↔ HasTreeP ψ (fun _ => True) m (fun x => S.Realize (Fin.snoc v x)) := by
  intro m
  induction m with
  | zero =>
    intro k S v
    rw [hasTreeF, realize_exF]
    exact ⟨fun h => .zero h, fun h => h.nonempty⟩
  | succ m ih =>
    intro k S v
    rw [hasTreeF, realize_exF]
    constructor
    · rintro ⟨a, h⟩
      rw [realize_exF] at h
      obtain ⟨b, h⟩ := h
      rw [Formula.realize_inf, ih, ih] at h
      have hL : HasTreeP ψ (fun _ => True) m (fun x => S.Realize (Fin.snoc v x) ∧ ¬ ψ x (a, b)) := by
        refine h.1.mono (fun _ h => h) fun x hx => ?_
        rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_not, Formula.realize_relabel] at hx
        have h1 : Fin.snoc (Fin.snoc (Fin.snoc v a) b) x ∘
            Fin.lastCases (Fin.last (k + 2)) (fun i => i.castSucc.castSucc.castSucc) = Fin.snoc v x := by
          ext i; refine Fin.lastCases (by simp) (fun i' => by simp [Fin.snoc_castSucc]) i
        have h2 : Fin.snoc (Fin.snoc (Fin.snoc v a) b) x ∘
            ![⟨k, by omega⟩, ⟨k + 1, by omega⟩, Fin.last (k + 2)] = ![a, b, x] := by
          ext i; fin_cases i
          · exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc v a) b) x (Fin.last k).castSucc.castSucc = a by simp [Fin.snoc_castSucc]
          · exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc v a) b) x (Fin.last (k + 1)).castSucc = b by simp [Fin.snoc_castSucc]
          · simp
        rw [h1, h2, hψ] at hx; exact hx
      have hR : HasTreeP ψ (fun _ => True) m (fun x => S.Realize (Fin.snoc v x) ∧ ψ x (a, b)) := by
        refine h.2.mono (fun _ h => h) fun x hx => ?_
        rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel] at hx
        have h1 : Fin.snoc (Fin.snoc (Fin.snoc v a) b) x ∘
            Fin.lastCases (Fin.last (k + 2)) (fun i => i.castSucc.castSucc.castSucc) = Fin.snoc v x := by
          ext i; refine Fin.lastCases (by simp) (fun i' => by simp [Fin.snoc_castSucc]) i
        have h2 : Fin.snoc (Fin.snoc (Fin.snoc v a) b) x ∘
            ![⟨k, by omega⟩, ⟨k + 1, by omega⟩, Fin.last (k + 2)] = ![a, b, x] := by
          ext i; fin_cases i
          · exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc v a) b) x (Fin.last k).castSucc.castSucc = a by simp [Fin.snoc_castSucc]
          · exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc v a) b) x (Fin.last (k + 1)).castSucc = b by simp [Fin.snoc_castSucc]
          · simp
        rw [h1, h2, hψ] at hx; exact hx
      exact .succ (a, b) trivial hL hR
    · intro ht
      cases ht with
      | succ p' _ hL hR =>
        refine ⟨p'.1, (realize_exF _ _).mpr ⟨p'.2, ?_⟩⟩
        rw [Formula.realize_inf, ih, ih]
        have heq_s : ∀ x, Fin.snoc (Fin.snoc (Fin.snoc v p'.1) p'.2) x ∘
            Fin.lastCases (Fin.last (k + 2)) (fun i => i.castSucc.castSucc.castSucc) = Fin.snoc v x :=
          fun x => by ext i; refine Fin.lastCases (by simp) (fun i' => by simp [Fin.snoc_castSucc]) i
        have heq_p : ∀ x, Fin.snoc (Fin.snoc (Fin.snoc v p'.1) p'.2) x ∘
            ![⟨k, by omega⟩, ⟨k + 1, by omega⟩, Fin.last (k + 2)] = ![p'.1, p'.2, x] :=
          fun x => by
            ext i; fin_cases i
            · exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc v p'.1) p'.2) x (Fin.last k).castSucc.castSucc = p'.1 by simp [Fin.snoc_castSucc]
            · exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc v p'.1) p'.2) x (Fin.last (k + 1)).castSucc = p'.2 by simp [Fin.snoc_castSucc]
            · simp
        refine ⟨hL.mono (fun _ h => h) fun x hx => ?_, hR.mono (fun _ h => h) fun x hx => ?_⟩
        · rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_not, Formula.realize_relabel,
            heq_s x, heq_p x, hψ]; exact hx
        · rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel,
            heq_s x, heq_p x, hψ]; exact hx

/- Part 4: Poizat's multiplicative connectedness for finite-index p-th powers -/

private lemma not_thick_and_thick_compl {F : Type} [Field F] (hstab : IsStableField F)
    (S : F → Prop) (φ : Language.ring.Formula (Fin 1 ⊕ Fin 1))
    (hφ : let := FirstOrder.Ring.compatibleRingOfRing F
      ∀ x y : F, φ.Realize (Sum.elim (fun _ => x) (fun _ => y)) ↔ S (x + y))
    (hT : ∀ s : Finset F, ∃ x : F, ∀ b ∈ s, S (x + b))
    (hTc : ∀ s : Finset F, ∃ x : F, ∀ b ∈ s, ¬ S (x + b)) :
    False := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  obtain ⟨N, hN⟩ := hstab 1 1 φ
  have hbuild : ∀ n : ℕ, ∃ (a b : Fin n → F), ∀ i j : Fin n, S (a i + b j) ↔ j < i := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      obtain ⟨aₙ, haₙ⟩ := hT (Finset.univ.image b)
      obtain ⟨bₙ, hbₙ⟩ := hTc (insert aₙ (Finset.univ.image a))
      refine ⟨Fin.snoc a aₙ, Fin.snoc b bₙ, fun i j => ?_⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last, lt_self_iff_false, iff_false]
        simpa [add_comm] using hbₙ aₙ (Finset.mem_insert_self ..)
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_lt_last, iff_true]
        exact haₙ (b j') (Finset.mem_image_of_mem b (Finset.mem_univ j'))
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, show ¬ Fin.last n < i'.castSucc from fun h => Nat.not_lt.mpr i'.isLt.le h, iff_false]
        simpa [add_comm] using hbₙ (a i') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i')))
      · simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact hab i' j'
  obtain ⟨a, b, hab⟩ := hbuild N
  exact hN ⟨fun i _ => b i, fun j _ => a j, fun i j => by
    rw [hφ (b i) (a j), add_comm]; exact hab j i⟩

private lemma pth_powers_eq_top_of_finiteIndex
    {F : Type} [Field F] [Infinite F] (hstab : IsStableField F)
    (p : ℕ) (hp : 1 ≤ p)
    (G : Subgroup Fˣ)
    (hG : ∀ u : Fˣ, u ∈ G ↔ ∃ y : F, y ^ p = (u : F))
    (hfin : G.index ≠ 0) :
    G = ⊤ := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  let ψ : F → F × F → Prop := fun x ab =>
    ab.1 * x + ab.2 ≠ 0 ∧ ∃ y : F, y ^ p = ab.1 * x + ab.2
  -- First-order formula ψF(a, b, x) realizing ψ x (a, b).
  let aT : Language.ring.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let bT : Language.ring.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let xT : Language.ring.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 2)
  let yT : Language.ring.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let linT : Language.ring.Term (Fin 3 ⊕ Fin 1) := aT * xT + bT
  let linT3 : Language.ring.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0) * Term.var (Sum.inl 2) + Term.var (Sum.inl 1)
  let ψF : Language.ring.Formula (Fin 3) :=
    (Term.bdEqual linT3 0).not ⊓
    BoundedFormula.ex (Term.bdEqual (powTerm yT p) linT)
  have hψF : ∀ a b x : F, ψF.Realize ![a, b, x] ↔ ψ x (a, b) := fun a b x => by
    rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_bdEqual, realize_powTerm, ψ, aT, bT, xT, yT, linT, linT3]
    simp [Fin.snoc_zero]
  -- Stability gives a uniform bound on HasTreeP height for ψ.
  obtain ⟨Nψ, hNψ⟩ := hstab 1 2 (ψF.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl 0])
  have hno_tree : ¬ HasTreeP ψ (fun _ => True) (ladderBound (Nψ + 1) (Nψ + 1)) (fun _ => True) := by
    intro ht
    obtain ⟨a, b, hab⟩ := hasTree_to_OP Nψ ht
    apply hNψ
    refine ⟨fun i _ => a i, fun j => ![(b j).1, (b j).2], fun i j => ?_⟩
    rw [Formula.realize_relabel]
    have hv : (Sum.elim (fun _ : Fin 1 => a i) ![(b j).1, (b j).2] ∘
        ![Sum.inr (0 : Fin 2), Sum.inr 1, Sum.inl 0]) = ![(b j).1, (b j).2, a i] := by
      ext t; fin_cases t <;> simp
    rw [hv, hψF]
    exact hab i j
  -- Every coset c • G and every singleton {t} lies in ΔSet ψ.
  have hcoset_mem : ∀ u : Fˣ, ΔSet ψ (fun x => x ≠ 0 ∧ ∃ y : F, y ^ p = (u⁻¹ : Fˣ) * x) := fun u =>
    ΔSet.congr (fun x => by
      simp only [ψ, add_zero]
      exact ⟨fun ⟨hx, hy⟩ => ⟨(mul_ne_zero_iff.mp hx).2, hy⟩,
        fun ⟨hx, hy⟩ => ⟨mul_ne_zero (Units.ne_zero _) hx, hy⟩⟩)
      (ΔSet.atom (((u⁻¹ : Fˣ) : F), (0 : F)))
  have hfin_q : Finite (Fˣ ⧸ G) := Nat.finite_of_card_ne_zero hfin
  let : Fintype (Fˣ ⧸ G) := Fintype.ofFinite (Fˣ ⧸ G)
  let rep : Fˣ ⧸ G → Fˣ := fun q => Quotient.out q
  have hzero_Δ : ΔSet ψ (fun x => x = 0) := by
    have hcov : ∀ x : F, x = 0 ↔ ¬ ∃ q : Fˣ ⧸ G, x ≠ 0 ∧ ∃ y : F, y ^ p = ((rep q)⁻¹ : Fˣ) * x := by
      intro x; constructor
      · rintro rfl ⟨_, h0, _⟩; exact h0 rfl
      · intro hnot; by_contra hx0
        let ux : Fˣ := Units.mk0 x hx0
        let q : Fˣ ⧸ G := QuotientGroup.mk ux
        have hmemG : (rep q)⁻¹ * ux ∈ G := by
          have hq : QuotientGroup.mk (s := G) (rep q) = QuotientGroup.mk ux := Quotient.out_eq q
          exact QuotientGroup.eq.mp hq
        exact hnot ⟨q, hx0, (hG _).mp hmemG⟩
    exact ΔSet.congr (fun x => (hcov x).symm)
      (ΔSet.iOr Finset.univ (fun q _ => hcoset_mem (rep q)) |>.congr (fun x => by simp) |>.not)
  -- Affine invariance of ΔSet ψ and CBRank ψ.
  have hΔ_aff : ∀ (c d : F), c ≠ 0 → ∀ {S : F → Prop}, ΔSet ψ S → ΔSet ψ (fun x => S (c * x + d)) := by
    intro c d _ S hS
    obtain ⟨m, e, q, he⟩ := hS
    have haux : ∀ {m : ℕ} (e : ΔExpr m) (q : Fin m → F), ΔSet ψ (fun x => e.eval ψ q (c * x + d)) := by
      intro m e; induction e with
      | top => intro _; exact ΔSet.top
      | bot => intro _; exact ΔSet.bot
      | atom =>
        intro q
        exact ΔSet.congr (fun x => by simp [ΔExpr.eval, ψ]; ring_nf) (ΔSet.atom (q 0 * c, q 0 * d + q 1))
      | not e ih => intro q; exact (ih q).not
      | @and m₁ m₂ e₁ e₂ ih₁ ih₂ =>
        intro q; exact (ih₁ (fun i => q (Fin.castAdd m₂ i))).and (ih₂ (fun j => q (Fin.natAdd m₁ j)))
      | @or m₁ m₂ e₁ e₂ ih₁ ih₂ =>
        intro q; exact (ih₁ (fun i => q (Fin.castAdd m₂ i))).or (ih₂ (fun j => q (Fin.natAdd m₁ j)))
    exact ΔSet.congr (fun x => (he (c * x + d)).symm) (haux e q)
  have hCB_aff : ∀ (c d : F), c ≠ 0 → ∀ {n : ℕ} {S : F → Prop},
      CBRank ψ n S → CBRank ψ n (fun x => S (c * x + d)) := by
    intro c d hc n
    induction n with
    | zero =>
      intro S ⟨x, hx⟩
      exact ⟨c⁻¹ * (x - d), by dsimp only; rwa [mul_inv_cancel_left₀ hc, sub_add_cancel]⟩
    | succ n ih =>
      intro S h k
      obtain ⟨D, hDΔ, hDS, hDdisj, hDr⟩ := h k
      exact ⟨fun i x => D i (c * x + d),
        fun i => hΔ_aff c d hc (hDΔ i),
        fun i x hx => hDS i (c * x + d) hx,
        fun i j hij x hx => hDdisj i j hij (c * x + d) hx,
        fun i => ih (hDr i)⟩
  have hCB_aff_iff : ∀ (c d : F), c ≠ 0 → ∀ {n : ℕ} {S : F → Prop},
      CBRank ψ n (fun x => S (c * x + d)) ↔ CBRank ψ n S := fun c d hc n S =>
    ⟨fun h => by
      have h' := hCB_aff c⁻¹ (-c⁻¹ * d) (inv_ne_zero hc) h
      exact h'.mono fun x hx => by
        rwa [show c * (c⁻¹ * x + -c⁻¹ * d) + d = x by field_simp [hc]; ring] at hx,
     hCB_aff c d hc⟩
  -- r₀ := max {n | CBRank ψ n Set.univ}; note 1 ≤ r₀ < ladderBound (Nψ + 1) (Nψ + 1).
  have hCB1 : CBRank ψ 1 (fun _ => True) := fun k => by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F k
    let e := s.equivFin
    let t : Fin k → F := fun i => (e.symm ⟨i.1, by omega⟩).1
    have ht_inj : Function.Injective t := fun i j hij =>
      Fin.ext (by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext hij)))
    refine ⟨fun i x => x = t i,
      fun i => ΔSet.congr (fun x => by simp [add_neg_eq_zero]) (hΔ_aff 1 (-t i) one_ne_zero hzero_Δ),
      fun _ _ _ => trivial,
      fun i j hij x ⟨h1, h2⟩ => hij (ht_inj (h1.symm.trans h2)),
      fun i => ⟨t i, rfl⟩⟩
  let rSet : Set ℕ := {n : ℕ | CBRank ψ n (fun _ => True)}
  have hr_ne : rSet.Nonempty := ⟨1, hCB1⟩
  have hr_bdd : BddAbove rSet := ⟨ladderBound (Nψ + 1) (Nψ + 1), fun n hn => by
    by_contra hgt; push Not at hgt
    exact hno_tree (hn.to_hasTreeP.down hgt.le)⟩
  let r₀ : ℕ := sSup rSet
  have hr₀_mem : CBRank ψ r₀ (fun _ => True) := Nat.sSup_mem hr_ne hr_bdd
  have hr₀_ge1 : 1 ≤ r₀ := le_csSup hr_bdd hCB1
  have hr₀_max : ¬ CBRank ψ (r₀ + 1) (fun _ => True) := fun h =>
    Nat.not_succ_le_self r₀ (le_csSup hr_bdd h)
  -- Finite multiplicity K: no K pairwise disjoint Big ΔSet's exist.
  dsimp only [CBRank] at hr₀_max
  push Not at hr₀_max
  obtain ⟨K, hK⟩ := hr₀_max
  let Big : (F → Prop) → Prop := CBRank ψ r₀
  have hno_K : ¬ ∃ D : Fin K → F → Prop,
      (∀ i, ΔSet ψ (D i)) ∧ (∀ i j, i ≠ j → ∀ x, ¬ (D i x ∧ D j x)) ∧ (∀ i, Big (D i)) := by
    rintro ⟨D, hDΔ, hDdisj, hDB⟩
    obtain ⟨i, hi⟩ := hK D hDΔ (fun _ _ _ => trivial) (fun i j hij x h1 h2 => hDdisj i j hij x ⟨h1, h2⟩)
    exact hi (hDB i)
  -- Minimal 2-rank m among Big ΔSet's, and a witnessing set D₀.
  let mSet : Set ℕ := {m : ℕ | ∃ D : F → Prop, ΔSet ψ D ∧ Big D ∧ ¬ HasTreeP ψ (fun _ => True) (m + 1) D}
  have hm_ne : mSet.Nonempty := ⟨ladderBound (Nψ + 1) (Nψ + 1), fun _ => True, ΔSet.top, hr₀_mem,
    fun h => hno_tree (h.down (Nat.le_succ _))⟩
  let m₀ : ℕ := Nat.find hm_ne
  obtain ⟨D₀, hD₀Δ, hD₀Big, hD₀_noTree⟩ := Nat.find_spec hm_ne
  have hm₀_min : ∀ D : F → Prop, ΔSet ψ D → Big D → HasTreeP ψ (fun _ => True) m₀ D := by
    intro D hDΔ hDB
    cases hm : m₀ with
    | zero => exact .zero hDB.nonempty
    | succ m' =>
      by_contra hnot
      have hlt : m' < m₀ := by omega
      exact Nat.find_min hm_ne hlt ⟨D, hDΔ, hDB, hnot⟩
  -- For every literal atom ψ_{a,b}: Big (D₀ ∩ ψ_{a,b}) ↔ HasTreeP m₀ (D₀ ∩ ψ_{a,b}).
  have hBig_iff_tree : ∀ a b : F,
      Big (fun x => D₀ x ∧ ψ x (a, b)) ↔ HasTreeP ψ (fun _ => True) m₀ (fun x => D₀ x ∧ ψ x (a, b)) := by
    intro a b
    constructor
    · exact fun hB => hm₀_min _ (hD₀Δ.and (ΔSet.atom (a, b))) hB
    · intro hT
      by_contra hnotB
      have hD₀_split : Big (fun x => (D₀ x ∧ ψ x (a, b)) ∨ (D₀ x ∧ ¬ ψ x (a, b))) :=
        hD₀Big.mono fun x hx => by by_cases h' : ψ x (a, b) <;> simp [hx, h']
      rcases (CBRank.or_iff (hD₀Δ.and (ΔSet.atom (a, b))) (hD₀Δ.and (ΔSet.atom (a, b)).not)).mp hD₀_split with h1 | h2
      · exact hnotB h1
      · exact hD₀_noTree (.succ (a, b) trivial (hm₀_min _ (hD₀Δ.and (ΔSet.atom (a, b)).not) h2) hT)
  -- D₀ is indivisible on ΔSet ψ.
  have hD₀_indiv : ∀ E : F → Prop, ΔSet ψ E → ¬ (Big (fun x => D₀ x ∧ E x) ∧ Big (fun x => D₀ x ∧ ¬ E x)) := by
    intro E hE ⟨h1, h2⟩
    have hT1 := hm₀_min _ (hD₀Δ.and hE) h1
    have hT2 := hm₀_min _ (hD₀Δ.and hE.not) h2
    -- Use DNF of E to extract a separating literal atom ψ_{a,b}!
    obtain ⟨dnf, hdnf⟩ := hE.to_dnf
    have hcov : Big (fun x => ∃ c ∈ dnf.toFinset, D₀ x ∧ ∀ l ∈ c, if l.2 then ψ x l.1 else ¬ ψ x l.1) :=
      h1.mono fun x ⟨hxD, hxE⟩ => by
        obtain ⟨c, hc, hcx⟩ := (hdnf x).mp hxE
        exact ⟨c, List.mem_toFinset.mpr hc, hxD, hcx⟩
    have hconjΔ : ∀ c : List ((F × F) × Bool), ΔSet ψ (fun x => D₀ x ∧ ∀ l ∈ c, if l.2 then ψ x l.1 else ¬ ψ x l.1) :=
      fun c => hD₀Δ.and (ΔSet.congr (fun x => by simp) (ΔSet.iAnd (P := fun l x => if l.2 then ψ x l.1 else ¬ ψ x l.1) c.toFinset fun l _ => by
        cases hl : l.2
        · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1).not
        · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1)))
    obtain ⟨c, hc, hcr⟩ := CBRank.iOr_iff dnf.toFinset (fun c _ => hconjΔ c) hcov
    have h2cov : Big (fun x => ∃ l ∈ c.toFinset, D₀ x ∧ ¬ (if l.2 then ψ x l.1 else ¬ ψ x l.1)) :=
      h2.mono fun x ⟨hxD, hxnE⟩ => by
        by_contra hall; push Not at hall
        exact hxnE ((hdnf x).mpr ⟨c, List.mem_toFinset.mp hc, fun l hl => hall l (List.mem_toFinset.mpr hl) hxD⟩)
    have hlitΔ : ∀ l : (F × F) × Bool, ΔSet ψ (fun x => D₀ x ∧ ¬ (if l.2 then ψ x l.1 else ¬ ψ x l.1)) :=
      fun l => hD₀Δ.and (by
        cases hl : l.2
        · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1)
        · exact ΔSet.congr (fun x => by simp) (ΔSet.atom (ψ := ψ) l.1).not)
    obtain ⟨l, hl, hlr⟩ := CBRank.iOr_iff c.toFinset (fun l _ => hlitΔ l) h2cov
    cases hl2 : l.2
    · exact hD₀_noTree (.succ l.1 trivial
        (hm₀_min _ (hD₀Δ.and (ΔSet.atom l.1).not) (hcr.mono fun x hx => ⟨hx.1, by simpa [hl2] using hx.2 l (List.mem_toFinset.mp hl)⟩))
        (hm₀_min _ (hD₀Δ.and (ΔSet.atom l.1)) (hlr.mono fun x hx => ⟨hx.1, by simpa [hl2] using hx.2⟩)))
    · exact hD₀_noTree (.succ l.1 trivial
        (hm₀_min _ (hD₀Δ.and (ΔSet.atom l.1).not) (hlr.mono fun x hx => ⟨hx.1, by simpa [hl2] using hx.2⟩))
        (hm₀_min _ (hD₀Δ.and (ΔSet.atom l.1)) (hcr.mono fun x hx => ⟨hx.1, by simpa [hl2] using hx.2 l (List.mem_toFinset.mp hl)⟩)))
  -- Additive stabilizer Stab(D₀) of the complete Δ-type determined by D₀.
  let Stab : AddSubgroup F :=
    { carrier := {t : F | ∀ a b : F, Big (fun x => D₀ x ∧ ψ x (a, a * t + b)) ↔ Big (fun x => D₀ x ∧ ψ x (a, b))}
      zero_mem' := fun a b => by simp
      neg_mem' := fun {t} ht a b => by
        have := ht a (a * (-t) + b)
        simpa [show a * t + (a * -t + b) = b by ring] using this.symm
      add_mem' := fun {t₁ t₂} ht₁ ht₂ a b => by
        have h1 := ht₁ a (a * t₂ + b)
        have h2 := ht₂ a b
        rw [show a * (t₁ + t₂) + b = a * t₁ + (a * t₂ + b) by ring]
        exact h1.trans h2 }
  -- Stab is definable by a ring formula (with parameters q from D₀).
  have ⟨d, e₀, q₀, he₀⟩ := hD₀Δ
  let SatomF : Language.ring.Formula (Fin (d + 3)) :=
    (e₀.toFormula ψF).relabel (Fin.lastCases (Fin.last (d + 2)) fun i => (Fin.castAdd 2 i).castSucc) ⊓
    ψF.relabel ![⟨d, by omega⟩, ⟨d + 1, by omega⟩, Fin.last (d + 2)]
  let TF : Language.ring.Formula (Fin (d + 2)) := hasTreeF ψF m₀ SatomF
  have hTF : ∀ (a b : F), TF.Realize (Fin.append q₀ ![a, b]) ↔ Big (fun x => D₀ x ∧ ψ x (a, b)) := by
    intro a b
    rw [hBig_iff_tree a b, realize_hasTreeF ψ ψF hψF]
    have heq : ∀ x : F, SatomF.Realize (Fin.snoc (Fin.append q₀ ![a, b]) x) ↔ (D₀ x ∧ ψ x (a, b)) := by
      intro x
      rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
      have h1 : Fin.snoc (Fin.append q₀ ![a, b]) x ∘
          Fin.lastCases (Fin.last (d + 2)) (fun i => (Fin.castAdd 2 i).castSucc) = Fin.snoc q₀ x := by
        ext i; refine Fin.lastCases (by simp) (fun i' => by simp [Fin.snoc_castSucc, Fin.append_left]) i
      have h2 : Fin.snoc (Fin.append q₀ ![a, b]) x ∘
          ![⟨d, by omega⟩, ⟨d + 1, by omega⟩, Fin.last (d + 2)] = ![a, b, x] := by
        ext i; fin_cases i
        · change (Fin.snoc (α := fun _ => F) (Fin.append q₀ ![a, b]) x) ⟨d, by omega⟩ = a
          rw [show (⟨d, by omega⟩ : Fin (d + 3)) = (Fin.natAdd d (0 : Fin 2)).castSucc from Fin.ext (by simp),
            Fin.snoc_castSucc, Fin.append_right]; rfl
        · change (Fin.snoc (α := fun _ => F) (Fin.append q₀ ![a, b]) x) ⟨d + 1, by omega⟩ = b
          rw [show (⟨d + 1, by omega⟩ : Fin (d + 3)) = (Fin.natAdd d (1 : Fin 2)).castSucc from Fin.ext (by simp),
            Fin.snoc_castSucc, Fin.append_right]; rfl
        · simp
      rw [h1, h2, ΔExpr.realize_toFormula ψ ψF hψF, ← he₀ x, hψF]
    exact ⟨fun h => h.mono (fun _ h => h) fun x hx => (heq x).mp hx,
      fun h => h.mono (fun _ h => h) fun x hx => (heq x).mpr hx⟩
  -- Build φ_stab(x; c, q₀) := ∃ t, c * t = x ∧ ∀ a b, TF(q₀, a, a*t + b) ↔ TF(q₀, a, b).
  let shiftTerm (i : Fin (d + 2)) : Language.ring.Term (Fin (d + 3)) :=
    if h : i.1 < d then Term.var ⟨i.1, by omega⟩
    else if i.1 = d then Term.var ⟨d + 1, by omega⟩
    else Term.var ⟨d + 1, by omega⟩ * Term.var ⟨d, by omega⟩ + Term.var ⟨d + 2, by omega⟩
  let stabBody : Language.ring.Formula (Fin (d + 1)) :=
    allF (allF (iffF (TF.subst shiftTerm)
      (TF.relabel (Fin.lastCases (Fin.last (d + 2)) fun i =>
        if h : i.1 < d then ⟨i.1, by omega⟩ else ⟨d + 1, by omega⟩))))
  have hstabBody : ∀ t : F, stabBody.Realize (Fin.snoc q₀ t) ↔ t ∈ Stab := by
    intro t
    rw [realize_allF]; refine forall_congr' fun a => ?_
    rw [realize_allF]; refine forall_congr' fun b => ?_
    rw [realize_iffF, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, Formula.realize_relabel]
    have h1 : (fun i : Fin (d + 2) => (shiftTerm i).realize (Fin.snoc (Fin.snoc (Fin.snoc q₀ t) a) b)) =
        Fin.append q₀ ![a, a * t + b] := by
      ext i; dsimp only [shiftTerm]
      by_cases hd : i.1 < d
      · rw [dif_pos hd]
        have hL : Fin.append q₀ ![a, a * t + b] i = q₀ ⟨i.1, hd⟩ := by
          have := Fin.append_left q₀ ![a, a * t + b] ⟨i.1, hd⟩
          convert this using 2; exact Fin.ext rfl
        rw [hL]
        simp [Fin.snoc, hd, show i.1 < d + 1 by omega, show i.1 < d + 2 by omega]; congr 1
      · rw [dif_neg hd]
        by_cases hdeq : i.1 = d
        · rw [if_pos hdeq]
          have hi : i = Fin.natAdd d (0 : Fin 2) := Fin.ext (by simp [hdeq])
          rw [hi, Fin.append_right]
          exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b
            (Fin.last (d + 1)).castSucc = a by simp [Fin.snoc_castSucc]
        · rw [if_neg hdeq]
          have hi : i = Fin.natAdd d (1 : Fin 2) := Fin.ext (by have := i.2; simp; omega)
          rw [hi, Fin.append_right]
          have ha_v : Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b (Fin.last (d + 1)).castSucc = a := by
            simp [Fin.snoc_castSucc]
          have ht_v : Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b (Fin.last d).castSucc.castSucc = t := by
            simp [Fin.snoc_castSucc]
          have hb_v : Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b (Fin.last (d + 2)) = b := by
            simp [Fin.snoc_last]
          change (Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b (Fin.last (d + 1)).castSucc) *
              (Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b (Fin.last d).castSucc.castSucc) +
              (Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b (Fin.last (d + 2))) = a * t + b
          rw [ha_v, ht_v, hb_v]
    have h2 : Fin.snoc (Fin.snoc (Fin.snoc q₀ t) a) b ∘
        Fin.lastCases (Fin.last (d + 2)) (fun i => if h : i.1 < d then ⟨i.1, by omega⟩ else ⟨d + 1, by omega⟩) =
        Fin.append q₀ ![a, b] := by
      ext i; dsimp only [Function.comp_apply]
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.lastCases_last, Fin.snoc_last]
        have : Fin.last (d + 1) = Fin.natAdd d (1 : Fin 2) := Fin.ext (by simp)
        rw [this, Fin.append_right]; rfl
      · intro i'; simp only [Fin.lastCases_castSucc]
        by_cases hd : i'.1 < d
        · rw [dif_pos hd]
          have : i'.castSucc = Fin.castAdd 2 ⟨i'.1, hd⟩ := Fin.ext rfl
          rw [this, Fin.append_left]
          simp [Fin.snoc, hd, show i'.1 < d + 1 by omega, show i'.1 < d + 2 by omega]; congr 1
        · rw [dif_neg hd]
          have : i'.castSucc = Fin.natAdd d (0 : Fin 2) := Fin.ext (by have := i'.2; simp; omega)
          rw [this, Fin.append_right]
          exact show Fin.snoc (α := fun _ => F) (Fin.snoc (Fin.snoc q₀ t) a) b
            (Fin.last (d + 1)).castSucc = a by simp [Fin.snoc_castSucc]
    rw [h1, h2, hTF, hTF]
  -- Complete ultrafilter p_t(E) := Big (x ↦ D₀ (x - t) ∧ E x).
  let pt : F → (F → Prop) → Prop := fun t E => Big (fun x => D₀ (x - t) ∧ E x)
  have hpt_iff : ∀ t E, pt t E ↔ Big (fun x => D₀ x ∧ E (x + t)) := fun t E => by
    have := hCB_aff_iff 1 t one_ne_zero (n := r₀) (S := fun x => D₀ (x - t) ∧ E x)
    exact this.symm.trans (by
      have hfun : (fun x => D₀ (1 * x + t - t) ∧ E (1 * x + t)) = (fun x => D₀ x ∧ E (x + t)) := by
        ext x; simp
      rw [hfun])
  have hpt_top : ∀ t, pt t (fun _ => True) := fun t => (hpt_iff t _).mpr (hD₀Big.mono fun _ h => ⟨h, trivial⟩)
  have hpt_bot : ∀ t, ¬ pt t (fun _ => False) := fun t h => let ⟨_, _, hf⟩ := h.nonempty; hf
  have hpt_or : ∀ t {E₁ E₂}, ΔSet ψ E₁ → ΔSet ψ E₂ → (pt t (fun x => E₁ x ∨ E₂ x) ↔ pt t E₁ ∨ pt t E₂) :=
    fun t E₁ E₂ h₁ h₂ => by
      rw [hpt_iff, hpt_iff, hpt_iff]
      have h1' := hΔ_aff 1 t one_ne_zero h₁
      have h2' := hΔ_aff 1 t one_ne_zero h₂
      have heq1 : (fun x => D₀ x ∧ (E₁ (x + t) ∨ E₂ (x + t))) =
          (fun x => (D₀ x ∧ E₁ (1 * x + t)) ∨ (D₀ x ∧ E₂ (1 * x + t))) := by
        ext x; simp [and_or_left]
      dsimp only [Big]
      rw [heq1, CBRank.or_iff (ΔSet.and hD₀Δ h1') (ΔSet.and hD₀Δ h2')]
      simp only [one_mul]
  have hpt_not : ∀ t {E}, ΔSet ψ E → (pt t (fun x => ¬ E x) ↔ ¬ pt t E) := fun t E hE => by
    constructor
    · intro hn hp'
      rw [hpt_iff] at hn hp'
      have hE' := hΔ_aff 1 t one_ne_zero hE
      exact hD₀_indiv (fun x => E (1 * x + t)) hE' ⟨by simpa only [one_mul] using hp', by simpa only [one_mul] using hn⟩
    · intro hnp
      rcases (hpt_or t hE hE.not).mp ((hpt_top t).mono fun x ⟨hxD, _⟩ => ⟨hxD, em (E x)⟩) with h1 | h2
      · exact absurd h1 hnp
      · exact h2
  have hpt_and : ∀ t {E₁ E₂}, ΔSet ψ E₁ → ΔSet ψ E₂ → (pt t (fun x => E₁ x ∧ E₂ x) ↔ pt t E₁ ∧ pt t E₂) :=
    fun t E₁ E₂ h₁ h₂ => by
      constructor
      · intro h; exact ⟨h.mono fun _ hx => ⟨hx.1, hx.2.1⟩, h.mono fun _ hx => ⟨hx.1, hx.2.2⟩⟩
      · rintro ⟨hp₁, hp₂⟩
        have hnot : ¬ pt t (fun x => ¬ E₁ x ∨ ¬ E₂ x) := by
          rw [hpt_or t h₁.not h₂.not, hpt_not t h₁, hpt_not t h₂]; tauto
        have h' : pt t (fun x => ¬ (¬ E₁ x ∨ ¬ E₂ x)) := (hpt_not t (h₁.not.or h₂.not)).mpr hnot
        exact h'.mono fun _ hx => ⟨hx.1, by tauto⟩
  have hpt_iAnd : ∀ t {ι : Type} (s : Finset ι) {P : ι → F → Prop},
      (∀ i ∈ s, ΔSet ψ (P i)) → (∀ i ∈ s, pt t (P i)) → pt t (fun x => ∀ i ∈ s, P i x) := by
    intro t ι s P hP hptP
    induction s using Finset.induction with
    | empty => exact (hpt_top t).mono fun _ hx => ⟨hx.1, fun _ hi => by simp at hi⟩
    | @insert a s ha ih =>
      have h1 := hP a (Finset.mem_insert_self a s)
      have h2 := ΔSet.iAnd s fun i hi => hP i (Finset.mem_insert_of_mem hi)
      exact ((hpt_and t h1 h2).mpr ⟨hptP a (Finset.mem_insert_self a s),
        ih (fun i hi => hP i (Finset.mem_insert_of_mem hi)) (fun i hi => hptP i (Finset.mem_insert_of_mem hi))⟩).mono
        fun _ hx => ⟨hx.1, by simpa using hx.2⟩
  -- Stab has finite index (< K).
  have hStab_fin : Stab.index ≠ 0 := by
    by_contra hz
    have hinf : Infinite (F ⧸ Stab) := by
      by_contra hfin'
      have : Finite (F ⧸ Stab) := not_infinite_iff_finite.mp hfin'
      exact Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩ hz
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (F ⧸ Stab) K
    let e := s.equivFin
    let qK : Fin K → F ⧸ Stab := fun i => (e.symm ⟨i.1, by omega⟩).1
    let t : Fin K → F := fun i => Quotient.out (qK i)
    have hdiff : ∀ i j : Fin K, i ≠ j → t i - t j ∉ Stab := fun i j hij hmem => by
      have hq : QuotientAddGroup.mk (s := Stab) (t i) = QuotientAddGroup.mk (s := Stab) (t j) :=
        QuotientAddGroup.eq.mpr (by
          rw [show -t i + t j = -(t i - t j) by ring]
          exact Stab.neg_mem hmem)
      have hq' : qK i = qK j := by
        have h1 : QuotientAddGroup.mk (s := Stab) (Quotient.out (qK i)) = qK i := Quotient.out_eq (qK i)
        have h2 : QuotientAddGroup.mk (s := Stab) (Quotient.out (qK j)) = qK j := Quotient.out_eq (qK j)
        exact h1.symm.trans (hq.trans h2)
      have hval : i.1 = j.1 := by
        have h := e.symm.injective (Subtype.ext hq')
        exact Fin.mk.inj h
      exact hij (Fin.ext hval)
    have hsep : ∀ i j : Fin K, i < j → ∃ E : F → Prop, ΔSet ψ E ∧ pt (t i) E ∧ ¬ pt (t j) E := by
      intro i j hij
      have hnot := hdiff i j hij.ne
      change ¬ ∀ a b : F, (Big fun x => D₀ x ∧ ψ x (a, a * (t i - t j) + b)) ↔ (Big fun x => D₀ x ∧ ψ x (a, b)) at hnot
      push Not at hnot
      obtain ⟨a, b, hab⟩ := hnot
      let b' := b - a * t j
      have h1 : pt (t i) (fun x => ψ x (a, b')) ↔ Big (fun x => D₀ x ∧ ψ x (a, a * (t i - t j) + b)) := by
        rw [hpt_iff]
        have hf : (fun x => D₀ x ∧ ψ (x + t i) (a, b')) = (fun x => D₀ x ∧ ψ x (a, a * (t i - t j) + b)) := by
          ext x; simp only [ψ, b']
          rw [show a * (x + t i) + (b - a * t j) = a * x + (a * (t i - t j) + b) by ring]
        rw [hf]
      have h2 : pt (t j) (fun x => ψ x (a, b')) ↔ Big (fun x => D₀ x ∧ ψ x (a, b)) := by
        rw [hpt_iff]
        have hf : (fun x => D₀ x ∧ ψ (x + t j) (a, b')) = (fun x => D₀ x ∧ ψ x (a, b)) := by
          ext x; simp only [ψ, b']
          rw [show a * (x + t j) + (b - a * t j) = a * x + b by ring]
        rw [hf]
      by_cases hpi : pt (t i) (fun x => ψ x (a, b'))
      · exact ⟨fun x => ψ x (a, b'), ΔSet.atom (a, b'), hpi, fun hpj =>
          hab.elim (fun h => h.2 (h2.mp hpj)) (fun h => h.1 (h1.mp hpi))⟩
      · exact ⟨fun x => ¬ ψ x (a, b'), (ΔSet.atom (a, b')).not,
          (hpt_not (t i) (ΔSet.atom (a, b'))).mpr hpi,
          fun hnpj => hab.elim (fun h => hpi (h1.mpr h.1))
            (fun h => (hpt_not (t j) (ΔSet.atom (a, b'))).mp hnpj (h2.mpr h.2))⟩
    let Sij : ∀ i j : Fin K, F → Prop := fun i j =>
      if h : i < j then (hsep i j h).choose else fun _ => True
    have hSij_Δ : ∀ i j, ΔSet ψ (Sij i j) := fun i j => by
      dsimp only [Sij]; split_ifs with h
      · exact (hsep i j h).choose_spec.1
      · exact ΔSet.top
    let E : Fin K → F → Prop := fun i x =>
      (∀ j ∈ Finset.univ.filter (fun j : Fin K => i < j), Sij i j x) ∧
      (∀ j ∈ Finset.univ.filter (fun j : Fin K => j < i), ¬ Sij j i x)
    refine hno_K ⟨E, fun i => (ΔSet.iAnd _ fun j _ => hSij_Δ i j).and (ΔSet.iAnd _ fun j _ => (hSij_Δ j i).not),
      fun i j hij x ⟨hi, hj⟩ => ?_, fun i => ?_⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hj.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (hi.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      · exact hi.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) (hj.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
    · have h1 : pt (t i) (fun x => ∀ j ∈ Finset.univ.filter (fun j : Fin K => i < j), Sij i j x) :=
        hpt_iAnd (t i) _ (fun j _ => hSij_Δ i j) fun j hj => by
          have hlt := (Finset.mem_filter.mp hj).2
          simpa [Sij, hlt] using (hsep i j hlt).choose_spec.2.1
      have h2 : pt (t i) (fun x => ∀ j ∈ Finset.univ.filter (fun j : Fin K => j < i), ¬ Sij j i x) :=
        hpt_iAnd (t i) _ (fun j _ => (hSij_Δ j i).not) fun j hj => by
          have hlt := (Finset.mem_filter.mp hj).2
          exact (hpt_not (t i) (hSij_Δ j i)).mpr (by simpa [Sij, hlt] using (hsep j i hlt).choose_spec.2.2)
      exact ((hpt_and (t i) (ΔSet.iAnd _ fun j _ => hSij_Δ i j) (ΔSet.iAnd _ fun j _ => (hSij_Δ j i).not)).mpr ⟨h1, h2⟩).mono
        fun _ hx => hx.2
  -- Build φ_mul : Formula (Fin 1 ⊕ Fin (1 + d)) for `∃ y ∈ Stab, c * y = x` and deduce Stab = ⊤!
  let t1 : Language.ring.Term ((Fin 1 ⊕ Fin (1 + d)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr (Fin.castAdd d 0)))
  let t2 : Language.ring.Term ((Fin 1 ⊕ Fin (1 + d)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let t3 : Language.ring.Term ((Fin 1 ⊕ Fin (1 + d)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let g_mul : Fin (d + 1) → (Fin 1 ⊕ Fin (1 + d)) ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr (0 : Fin 1)) fun i => Sum.inl (Sum.inr (Fin.natAdd 1 i))
  let φ_mul : Language.ring.Formula (Fin 1 ⊕ Fin (1 + d)) :=
    BoundedFormula.ex (Term.bdEqual (t1 * t2) t3 ⊓ BoundedFormula.relabel g_mul stabBody)
  have hφ_mul : ∀ x c : F, φ_mul.Realize (Sum.elim (fun _ => x) (Fin.append (fun _ => c) q₀)) ↔ ∃ y ∈ Stab, c * y = x := by
    intro x c
    rw [Formula.Realize, BoundedFormula.realize_ex]
    refine exists_congr fun y => ?_
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, BoundedFormula.realize_relabel]
    have hmul : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => c) q₀))
          (Fin.snoc (α := fun _ => F) (default : Fin 0 → F) y))
        (Sum.inl (Sum.inr (Fin.castAdd d (0 : Fin 1)))) *
        (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => c) q₀))
          (Fin.snoc (α := fun _ => F) (default : Fin 0 → F) y)) (Sum.inr (Fin.last 0)) = c * y := by
      simp [Fin.append_left]; left; rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    have hx_eq : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => c) q₀))
          (Fin.snoc (α := fun _ => F) (default : Fin 0 → F) y))
        (Sum.inl (Sum.inl (0 : Fin 1))) = x := by simp
    have hsb : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => c) q₀))
          (Fin.snoc (α := fun _ => F) (default : Fin 0 → F) y) ∘
        Fin.lastCases (Sum.inr (0 : Fin 1)) fun i => Sum.inl (Sum.inr (Fin.natAdd 1 i))) = Fin.snoc q₀ y := by
      ext i; refine Fin.lastCases (by simp; rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]) (fun i' => by simp [Fin.snoc_castSucc, Fin.append_right]) i
    have hbody : stabBody.Realize (Fin.snoc q₀ y) ↔ y ∈ Stab := hstabBody y
    change (c * y = x ∧ _) ↔ (y ∈ Stab ∧ c * y = x)
    have h2 : (BoundedFormula.Realize stabBody
        (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => c) q₀))
          (Fin.snoc (α := fun _ => F) (default : Fin 0 → F) y) ∘
          Fin.lastCases (Sum.inr (0 : Fin 1)) fun i => Sum.inl (Sum.inr (Fin.natAdd 1 i)))
        (Fin.snoc (α := fun _ => F) (default : Fin 0 → F) y ∘ fun i : Fin 0 => Fin.natAdd 1 i)) ↔ y ∈ Stab := by
      rw [hsb, ← hbody, Formula.Realize]
      exact Iff.rfl
    constructor
    · rintro ⟨heq, hst⟩; exact ⟨h2.mp hst, by simpa [hmul, hx_eq] using heq⟩
    · rintro ⟨hst, heq⟩; exact ⟨by simpa [hmul, hx_eq] using heq, h2.mpr hst⟩
  have hStab_top : Stab = ⊤ :=
    stable_addSubgroup_eq_top_of_finiteIndex_params hstab Stab q₀ φ_mul hφ_mul hStab_fin
  -- Hence p := pt 0 is an (F, +)-translation-invariant ultrafilter on ΔSet ψ!
  have hp_inv : ∀ t : F, ∀ {E : F → Prop}, ΔSet ψ E → (pt 0 (fun x => E (x + t)) ↔ pt 0 E) := by
    intro t E hE
    obtain ⟨m, e, q, he⟩ := hE
    have haux : ∀ {m : ℕ} (e : ΔExpr m) (q : Fin m → F),
        pt 0 (fun x => e.eval ψ q (x + t)) ↔ pt 0 (fun x => e.eval ψ q x) := by
      intro m e; induction e with
      | top => intro _; exact Iff.rfl
      | bot => intro _; exact Iff.rfl
      | atom =>
        intro q
        have ht : t ∈ Stab := by rw [hStab_top]; trivial
        have h1 : (fun x => D₀ (x - 0) ∧ ψ (x + t) (q 0, q 1)) =
            (fun x => D₀ x ∧ ψ x (q 0, q 0 * t + q 1)) := by ext x; simp only [sub_zero, ψ]; rw [show q 0 * (x + t) + q 1 = q 0 * x + (q 0 * t + q 1) by ring]
        have h2 : (fun x => D₀ (x - 0) ∧ ψ x (q 0, q 1)) = (fun x => D₀ x ∧ ψ x (q 0, q 1)) := by ext x; simp
        change Big (fun x => D₀ (x - 0) ∧ ψ (x + t) (q 0, q 1)) ↔ Big (fun x => D₀ (x - 0) ∧ ψ x (q 0, q 1))
        rw [h1, h2]; exact ht (q 0) (q 1)
      | not e ih =>
        intro q
        have heΔ : ΔSet ψ (fun x => e.eval ψ q x) := ⟨_, e, q, fun _ => Iff.rfl⟩
        have heΔt : ΔSet ψ (fun x => e.eval ψ q (x + t)) := by
          simpa only [one_mul] using hΔ_aff 1 t one_ne_zero heΔ
        change pt 0 (fun x => ¬ e.eval ψ q (x + t)) ↔ pt 0 (fun x => ¬ e.eval ψ q x)
        rw [hpt_not 0 heΔt, hpt_not 0 heΔ, ih q]
      | @and m₁ m₂ e₁ e₂ ih₁ ih₂ =>
        intro q
        have h1Δ : ΔSet ψ (fun x => e₁.eval ψ (fun i => q (Fin.castAdd m₂ i)) x) := ⟨_, e₁, _, fun _ => Iff.rfl⟩
        have h2Δ : ΔSet ψ (fun x => e₂.eval ψ (fun j => q (Fin.natAdd m₁ j)) x) := ⟨_, e₂, _, fun _ => Iff.rfl⟩
        have h1Δt : ΔSet ψ (fun x => e₁.eval ψ (fun i => q (Fin.castAdd m₂ i)) (x + t)) := by
          simpa only [one_mul] using hΔ_aff 1 t one_ne_zero h1Δ
        have h2Δt : ΔSet ψ (fun x => e₂.eval ψ (fun j => q (Fin.natAdd m₁ j)) (x + t)) := by
          simpa only [one_mul] using hΔ_aff 1 t one_ne_zero h2Δ
        change pt 0 (fun x => e₁.eval ψ _ (x + t) ∧ e₂.eval ψ _ (x + t)) ↔
          pt 0 (fun x => e₁.eval ψ _ x ∧ e₂.eval ψ _ x)
        rw [hpt_and 0 h1Δt h2Δt, hpt_and 0 h1Δ h2Δ, ih₁, ih₂]
      | @or m₁ m₂ e₁ e₂ ih₁ ih₂ =>
        intro q
        have h1Δ : ΔSet ψ (fun x => e₁.eval ψ (fun i => q (Fin.castAdd m₂ i)) x) := ⟨_, e₁, _, fun _ => Iff.rfl⟩
        have h2Δ : ΔSet ψ (fun x => e₂.eval ψ (fun j => q (Fin.natAdd m₁ j)) x) := ⟨_, e₂, _, fun _ => Iff.rfl⟩
        have h1Δt : ΔSet ψ (fun x => e₁.eval ψ (fun i => q (Fin.castAdd m₂ i)) (x + t)) := by
          simpa only [one_mul] using hΔ_aff 1 t one_ne_zero h1Δ
        have h2Δt : ΔSet ψ (fun x => e₂.eval ψ (fun j => q (Fin.natAdd m₁ j)) (x + t)) := by
          simpa only [one_mul] using hΔ_aff 1 t one_ne_zero h2Δ
        change pt 0 (fun x => e₁.eval ψ _ (x + t) ∨ e₂.eval ψ _ (x + t)) ↔
          pt 0 (fun x => e₁.eval ψ _ x ∨ e₂.eval ψ _ x)
        rw [hpt_or 0 h1Δt h2Δt, hpt_or 0 h1Δ h2Δ, ih₁, ih₂]
    have hl : (fun x => E (x + t)) = (fun x => e.eval ψ q (x + t)) := funext fun x => propext (he (x + t))
    have hr : E = (fun x => e.eval ψ q x) := funext fun x => propext (he x)
    rw [hl, hr]; exact haux e q
  -- Some coset c • G lies in pt 0 (since {0} ∉ pt 0 because r₀ ≥ 1).
  have hzero_not_pt : ¬ pt 0 (fun x => x = 0) := by
    intro h0
    have h1 : CBRank ψ 1 (fun x => x = 0) := (h0.mono fun _ hx => hx.2).down hr₀_ge1
    obtain ⟨D, _, hDS, hDdisj, hDr⟩ := h1 2
    obtain ⟨x₀, hx₀⟩ := hDr 0 |>.nonempty
    obtain ⟨x₁, hx₁⟩ := hDr 1 |>.nonempty
    have heq : x₀ = x₁ := (hDS 0 x₀ hx₀).trans (hDS 1 x₁ hx₁).symm
    exact hDdisj 0 1 (by decide) x₀ ⟨hx₀, heq ▸ hx₁⟩
  have hcoset_pt : ∃ q : Fˣ ⧸ G, pt 0 (fun x => x ≠ 0 ∧ ∃ y : F, y ^ p = ((rep q)⁻¹ : Fˣ) * x) := by
    have hcov : pt 0 (fun x => x = 0 ∨ ∃ q ∈ Finset.univ, x ≠ 0 ∧ ∃ y : F, y ^ p = ((rep q)⁻¹ : Fˣ) * x) :=
      (hpt_top 0).mono fun x ⟨hxD, _⟩ => ⟨hxD, by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right; let ux : Fˣ := Units.mk0 x hx0; let q : Fˣ ⧸ G := QuotientGroup.mk ux
          exact ⟨q, Finset.mem_univ q, hx0, (hG _).mp (QuotientGroup.eq.mp (Quotient.out_eq q))⟩⟩
    have hcov' : Big (fun x => (D₀ (x - 0) ∧ x = 0) ∨ ∃ q ∈ Finset.univ, D₀ (x - 0) ∧ (x ≠ 0 ∧ ∃ y : F, y ^ p = ((rep q)⁻¹ : Fˣ) * x)) :=
      hcov.mono fun x ⟨hxD, hx⟩ => hx.elim (fun h0 => Or.inl ⟨hxD, h0⟩) (fun ⟨q, hq, hqx⟩ => Or.inr ⟨q, hq, hxD, hqx⟩)
    have hD0_Δ' : ΔSet ψ (fun x => D₀ (x - 0)) := by simpa only [sub_zero] using hD₀Δ
    have hdisj := (CBRank.or_iff (hD0_Δ'.and hzero_Δ) (ΔSet.iOr Finset.univ fun q _ => hD0_Δ'.and (hcoset_mem (rep q)))).mp hcov'
    rcases hdisj with hz | hq
    · exact absurd hz hzero_not_pt
    · obtain ⟨q, _, hqB⟩ := CBRank.iOr_iff Finset.univ (fun q _ => hD0_Δ'.and (hcoset_mem (rep q))) hq
      exact ⟨q, hqB⟩
  obtain ⟨q₁, hq₁⟩ := hcoset_pt
  let S : F → Prop := fun x => x ≠ 0 ∧ ∃ y : F, y ^ p = ((rep q₁)⁻¹ : Fˣ) * x
  have hS_Δ : ΔSet ψ S := hcoset_mem (rep q₁)
  -- S is Thick!
  have hS_thick : ∀ s : Finset F, ∃ x : F, ∀ b ∈ s, S (x + b) := fun s => by
    have := hpt_iAnd 0 s (P := fun b x => S (x + b))
      (fun b _ => by simpa only [one_mul] using hΔ_aff 1 b one_ne_zero hS_Δ)
      (fun b _ => (hp_inv b hS_Δ).mpr hq₁)
    obtain ⟨x, _, hx⟩ := this.nonempty
    exact ⟨x, hx⟩
  -- If G ≠ ⊤, pick u ∉ G; then u • S ⊆ Sᶜ is also Thick, contradicting stability!
  by_contra hne_top
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, u ∉ G := by
    by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun u _ => hall u)
  have hSc_thick : ∀ s : Finset F, ∃ x : F, ∀ b ∈ s, ¬ S (x + b) := fun s => by
    obtain ⟨x, hx⟩ := hS_thick (s.image fun b => (u⁻¹ : Fˣ) * b)
    refine ⟨(u : F) * x, fun b hb hSmem => ?_⟩
    have h1 := hx ((u⁻¹ : Fˣ) * b) (Finset.mem_image_of_mem _ hb)
    have heq : (u : F) * (x + (u⁻¹ : Fˣ) * b) = (u : F) * x + b := by
      rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul]
    obtain ⟨hx1_ne, y₁, hy₁⟩ := h1
    obtain ⟨hx_ne, y₂, hy₂⟩ := hSmem
    have hy1_ne : y₁ ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by omega)] at hy₁
      exact hx1_ne (mul_eq_zero.mp hy₁.symm |>.resolve_left (Units.ne_zero _))
    have hu_in : u ∈ G := (hG u).mpr ⟨y₂ * y₁⁻¹, by
      rw [mul_pow, inv_pow, hy₂, hy₁, ← heq]
      have hne_rhs : ((rep q₁)⁻¹ : Fˣ) * (x + (u⁻¹ : Fˣ) * b) ≠ 0 := by rw [← hy₁]; exact pow_ne_zero p hy1_ne
      have heq2 : ((rep q₁)⁻¹ : Fˣ) * ((u : F) * (x + (u⁻¹ : Fˣ) * b)) =
          (u : F) * (((rep q₁)⁻¹ : Fˣ) * (x + (u⁻¹ : Fˣ) * b)) := by ring
      rw [heq2, mul_assoc, mul_inv_cancel₀ hne_rhs, mul_one]⟩
    exact hu hu_in
  -- Build exact formula for S (x + y): (rep q₁)⁻¹ * (x + y) ≠ 0 ∧ ∃ z, z^p = (rep q₁)⁻¹ * (x + y).
  let c₀ : F := ((rep q₁)⁻¹ : Fˣ)
  have hS_def : ∃ φχ : Language.ring.Formula (Fin 1 ⊕ Fin (1 + 1)),
      ∀ x y : F, φχ.Realize (Sum.elim (fun _ => x) (Fin.append (fun _ => y) (fun _ => c₀))) ↔ S (x + y) := by
    let xV : Language.ring.Term ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
    let yV : Language.ring.Term ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
    let cV : Language.ring.Term ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 1))
    let zV : Language.ring.Term ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inr 0)
    let rhs : Language.ring.Term ((Fin 1 ⊕ Fin 2) ⊕ Fin 0) :=
      Term.var (Sum.inl (Sum.inr 1)) * (Term.var (Sum.inl (Sum.inl 0)) + Term.var (Sum.inl (Sum.inr 0)))
    refine ⟨(Term.bdEqual rhs 0).not ⊓ BoundedFormula.ex (Term.bdEqual (powTerm zV p) (cV * (xV + yV))), fun x y => ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_bdEqual, realize_powTerm, xV, yV, cV, zV, rhs, S]
    have h0 : Fin.append (fun _ : Fin 1 => y) (fun _ : Fin 1 => ((rep q₁ : F)⁻¹)) (0 : Fin 2) = y := by
      simp [Fin.append, Fin.addCases]
    have h1 : Fin.append (fun _ : Fin 1 => y) (fun _ : Fin 1 => ((rep q₁ : F)⁻¹)) (1 : Fin 2) = (rep q₁ : F)⁻¹ := by
      simp [Fin.append, Fin.addCases]
    simp [c₀]
    rw [h0, h1]
    constructor
    · rintro ⟨⟨_, hne⟩, a, ha⟩
      exact ⟨hne, a, by rwa [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] at ha⟩
    · rintro ⟨hne, a, ha⟩
      exact ⟨⟨inv_ne_zero (Units.ne_zero _), hne⟩, a, by rwa [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]⟩
  obtain ⟨φχ, hφχ⟩ := hS_def
  obtain ⟨Nχ, hNχ⟩ := hstab 1 2 φχ
  have hbuild : ∀ n : ℕ, ∃ (a b : Fin n → F), ∀ i j : Fin n, S (a i + b j) ↔ j < i := fun n => by
    induction n with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      obtain ⟨aₙ, haₙ⟩ := hS_thick (Finset.univ.image b)
      obtain ⟨bₙ, hbₙ⟩ := hSc_thick (insert aₙ (Finset.univ.image a))
      refine ⟨Fin.snoc a aₙ, Fin.snoc b bₙ, fun i j => ?_⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last, lt_self_iff_false, iff_false]
        simpa [add_comm] using hbₙ aₙ (Finset.mem_insert_self ..)
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_lt_last, iff_true]
        exact haₙ (b j') (Finset.mem_image_of_mem b (Finset.mem_univ j'))
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, show ¬ Fin.last n < i'.castSucc from fun h => Nat.not_lt.mpr i'.isLt.le h, iff_false]
        simpa [add_comm] using hbₙ (a i') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i')))
      · simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact hab i' j'
  obtain ⟨a, b, hab⟩ := hbuild Nχ
  exact hNχ ⟨fun i _ => b i, fun j => Fin.append (fun _ : Fin 1 => a j) (fun _ : Fin 1 => c₀), fun i j => by
    rw [hφχ (b i) (a j), add_comm]; exact hab j i⟩

/- Part 5: Infinite F_p-linearly independent Kummer classes from infinite index -/

private lemma kummer_infinite_indep {F : Type} [Field F] {p : ℕ} (hp : Nat.Prime p)
    (G : Subgroup Fˣ)
    (hG : ∀ u : Fˣ, u ∈ G ↔ ∃ x : F, x ^ p = (u : F))
    (hinf_idx : G.index = 0) :
    ∀ N : ℕ, ∃ b : Fin N → Fˣ, ∀ e : Fin N → Fin p,
      (∃ x : F, x ^ p = ∏ i : Fin N, (b i : F) ^ (e i).1) → ∀ i : Fin N, (e i).1 = 0 := by
  classical
  have hpow_mem : ∀ (u : Fˣ) (k : ℕ), u ^ (p * k) ∈ G := fun u k =>
    (hG _).mpr ⟨((u ^ k : Fˣ) : F), by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]⟩
  intro N
  induction N with
  | zero => exact ⟨Fin.elim0, fun _ _ i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨b, hb⟩ := ih
    let S : Finset Fˣ := Finset.univ.image fun e : Fin N → Fin p => ∏ i : Fin N, b i ^ (e i).1
    have hfin_not_surj : ∃ c : Fˣ, ∀ s ∈ S, c * s ∉ G := by
      by_contra hall; push Not at hall
      let f : S → Fˣ ⧸ G := fun s => QuotientGroup.mk (s.1⁻¹)
      have hsurj : Function.Surjective f := fun q => by
        induction q using QuotientGroup.induction_on with
        | H c =>
          obtain ⟨s, hs, hcs⟩ := hall c
          refine ⟨⟨s, hs⟩, ?_⟩
          change QuotientGroup.mk (s⁻¹) = QuotientGroup.mk c
          exact QuotientGroup.eq.mpr (by simpa [mul_comm] using hcs)
      have : Finite (Fˣ ⧸ G) := Finite.of_surjective f hsurj
      exact Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩ hinf_idx
    obtain ⟨c, hc⟩ := hfin_not_surj
    refine ⟨Fin.snoc b c, fun e he i => ?_⟩
    have hprod_G : (∏ j : Fin (N + 1), Fin.snoc b c j ^ (e j).1) ∈ G :=
      (hG _).mpr (by obtain ⟨x, hx⟩ := he; exact ⟨x, by simpa [Units.coe_prod, Units.val_pow_eq_pow_val] using hx⟩)
    rw [Fin.prod_univ_castSucc] at hprod_G
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hprod_G
    by_cases hlast : (e (Fin.last N)).1 = 0
    · rw [hlast, pow_zero, mul_one] at hprod_G
      have hP : ∃ x : F, x ^ p = ∏ j : Fin N, (b j : F) ^ (e j.castSucc).1 := by
        obtain ⟨x, hx⟩ := (hG _).mp hprod_G
        exact ⟨x, by simpa [Units.coe_prod, Units.val_pow_eq_pow_val] using hx⟩
      refine Fin.lastCases hlast (fun j => hb (fun k => e k.castSucc) hP j) i
    · exfalso
      have hcop : Nat.Coprime (e (Fin.last N)).1 p :=
        (hp.coprime_iff_not_dvd.mpr fun hd => hlast (Nat.eq_zero_of_dvd_of_lt hd (e (Fin.last N)).2)).symm
      let u : ℕ := ((e (Fin.last N)).1 : ZMod p).inv.val
      have : Fact p.Prime := ⟨hp⟩
      have hu_mod : ((e (Fin.last N)).1 * u) % p = 1 := by
        have h1 : (((e (Fin.last N)).1 : ZMod p) * ((e (Fin.last N)).1 : ZMod p)⁻¹) = 1 :=
          ZMod.mul_inv_of_unit _ (by
            have hne : ((e (Fin.last N)).1 : ZMod p) ≠ 0 := fun h0 =>
              hlast (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (e (Fin.last N)).2)
            exact isUnit_iff_ne_zero.mpr hne)
        have h2 : (((e (Fin.last N)).1 * u : ℕ) : ZMod p) = 1 := by
          rw [Nat.cast_mul, show (u : ZMod p) = ((e (Fin.last N)).1 : ZMod p)⁻¹ from ZMod.natCast_zmod_val _]
          exact h1
        have h3 := congrArg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_one] at h3
        exact h3
      have hpow_G := G.pow_mem hprod_G u
      rw [mul_pow, ← pow_mul, mul_comm ((∏ j : Fin N, b j ^ (e j.castSucc).1) ^ u) _] at hpow_G
      have hsplit : c ^ ((e (Fin.last N)).1 * u) = c * c ^ (p * (((e (Fin.last N)).1 * u) / p)) := by
        conv_lhs => rw [← Nat.div_add_mod ((e (Fin.last N)).1 * u) p]
        rw [hu_mod, pow_add, pow_one, mul_comm]
      rw [hsplit] at hpow_G
      have hc_mul : c * (∏ j : Fin N, b j ^ (e j.castSucc).1) ^ u ∈ G := by
        have := G.mul_mem hpow_G (G.inv_mem (hpow_mem c (((e (Fin.last N)).1 * u) / p)))
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      let e' : Fin N → Fin p := fun j => ⟨(u * (e j.castSucc).1) % p, Nat.mod_lt _ hp.pos⟩
      have hprod_mod : (∏ j : Fin N, b j ^ (e j.castSucc).1) ^ u *
          (∏ j : Fin N, b j ^ (e' j).1)⁻¹ ∈ G := by
        rw [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine G.prod_mem fun j _ => ?_
        rw [← pow_mul, mul_comm (e j.castSucc).1 u]
        have heq : b j ^ (u * (e j.castSucc).1) = b j ^ (e' j).1 * b j ^ (p * ((u * (e j.castSucc).1) / p)) := by
          conv_lhs => rw [← Nat.div_add_mod (u * (e j.castSucc).1) p]
          rw [pow_add, mul_comm (b j ^ (p * _))]
        rw [heq, mul_assoc, mul_comm (b j ^ (p * _)), ← mul_assoc, mul_inv_cancel, one_mul]
        exact hpow_mem (b j) _
      have hc_mem : c * ∏ j : Fin N, b j ^ (e' j).1 ∈ G := by
        have := G.mul_mem hc_mul (G.inv_mem hprod_mod)
        simpa [mul_assoc] using this
      exact hc (∏ j : Fin N, b j ^ (e' j).1) (Finset.mem_image_of_mem _ (Finset.mem_univ e')) hc_mem

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 F _inst p hp hp3 hchar hinf hstab hζ a ha
  by_contra hnot
  push Not at hnot
  let G : Subgroup Fˣ :=
    { carrier := {u : Fˣ | ∃ y : F, y ^ p = (u : F)}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by rintro _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩; exact ⟨y₁ * y₂, by rw [mul_pow, hy₁, hy₂]; rfl⟩
      inv_mem' := by rintro _ ⟨y, hy⟩; exact ⟨y⁻¹, by rw [inv_pow, hy]; simp⟩ }
  have hG : ∀ u : Fˣ, u ∈ G ↔ ∃ y : F, y ^ p = (u : F) := fun _ => Iff.rfl
  have hne_top : G ≠ ⊤ := fun htop => by
    have : Units.mk0 a ha ∈ G := by rw [htop]; trivial
    obtain ⟨x, hx⟩ := this
    exact hnot x hx
  have hinf_idx : G.index = 0 := by
    by_contra hfin
    exact hne_top (pth_powers_eq_top_of_finiteIndex hstab p hp.one_lt.le G hG hfin)
  have hindep := kummer_infinite_indep hp G hG hinf_idx
  obtain ⟨ζ, hζ_ne, hζ_pow⟩ := hζ
  rcases Nat.eq_zero_or_pos (ringChar F) with hch0 | hchpos
  · by_cases hall_roots : ∀ k : ℕ, ∃ ξ : F, orderOf ξ = p ^ k
    · exact h1 F p hp hp3 hch0 hinf hstab hall_roots hindep
    · push Not at hall_roots
      have hord1 : orderOf ζ = p := by
        have hdvd := orderOf_dvd_of_pow_eq_one hζ_pow
        exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h => hζ_ne (orderOf_eq_one_iff.mp h)
      let bad : Set ℕ := {k : ℕ | ¬ ∃ ξ : F, orderOf ξ = p ^ k}
      have hbad_ne : bad.Nonempty := by obtain ⟨k, hk⟩ := hall_roots; exact ⟨k, fun ⟨ξ, hξ⟩ => hk ξ hξ⟩
      let k₀ : ℕ := Nat.find hbad_ne
      have hk₀_spec : ¬ ∃ ξ : F, orderOf ξ = p ^ k₀ := Nat.find_spec hbad_ne
      have hk₀_ge2 : 2 ≤ k₀ := by
        by_contra hlt; push Not at hlt
        interval_cases k₀
        · exact hk₀_spec ⟨1, by simp⟩
        · exact hk₀_spec ⟨ζ, by simpa using hord1⟩
      have hprev : ∃ ξ : F, orderOf ξ = p ^ (k₀ - 1) := by
        by_contra hno; exact Nat.find_min hbad_ne (by omega : k₀ - 1 < k₀) hno
      obtain ⟨ξ, hξ⟩ := hprev
      refine h2 F p hp hp3 hch0 hinf hstab ⟨k₀ - 1, by omega, ξ, hξ, fun w hw => ?_⟩ hindep
      apply hk₀_spec
      refine ⟨w, ?_⟩
      have hpow_k0 : w ^ p ^ k₀ = 1 := by
        rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ', pow_mul, hw, ← hξ, pow_orderOf_eq_one]
      have hdvd : orderOf w ∣ p ^ k₀ := orderOf_dvd_of_pow_eq_one hpow_k0
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hjeq : j = k₀
      · rwa [hjeq] at hj_eq
      · exfalso
        have hlt : j ≤ k₀ - 1 := by omega
        have h1' : w ^ p ^ (k₀ - 1) = 1 := by
          have : orderOf w ∣ p ^ (k₀ - 1) := hj_eq ▸ Nat.pow_dvd_pow p hlt
          exact orderOf_dvd_iff_pow_eq_one.mp this
        have hξ_pow : ξ ^ p ^ (k₀ - 2) = 1 := by
          rw [← hw, ← pow_mul, show p * p ^ (k₀ - 2) = p ^ (k₀ - 1) by
            rw [← pow_succ']; congr 1; omega]
          exact h1'
        have hdvd2 : p ^ (k₀ - 1) ∣ p ^ (k₀ - 2) := hξ ▸ orderOf_dvd_of_pow_eq_one hξ_pow
        have hle := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd2
        have hlt' : p ^ (k₀ - 2) < p ^ (k₀ - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
  · have hq_prime : Nat.Prime (ringChar F) :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hchpos.ne'
    exact h3 F p (ringChar F) hp hp3 hq_prime hchar rfl hinf hstab ⟨ζ, hζ_ne, hζ_pow⟩ hindep

end OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H3_R1
