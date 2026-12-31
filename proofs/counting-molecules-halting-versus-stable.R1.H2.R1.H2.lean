import OMAReductions.R_counting_molecules_halting_versus_stable_R1_H2_R1
import Mathlib

-- Step counting-molecules-halting-versus-stable.R1.H2.R1.H2: hypothesis H2 of reduction counting-molecules-halting-versus-stable.R1.H2.R1
-- Source: proofs/counting-molecules-halting-versus-stable.R1.H1.R1.H2.lean (commit a3dd926d60804c1b3d2a1ff02c5c17ff121277ac, https://lefttosolve.com/r/173936)
-- Credit: @doncan-orozco

/-!
A bounded search over the states of a network with `r` reactions is carried out by a halting network with
`O(r)` reactions. The network `N` is simulated directly, it is not encoded as data.

1. Exact generator (`rules`, `spec_all`, `gen_complete`). With 20 reactions per level and variety, a reversible
   gadget turns a start token into an end token plus exactly `2 ^ 2 ^ n` molecules (Lipton's doubly exponential
   counter in the reversible form of Mayr and Meyer). Since every reaction has its inverse, no call can get stuck;
   the invariant holds in both directions. Run backwards it is a zero test for a register with a complement.
2. Programs (`Prog`, `compile`). Regular programs (increment, decrement, zero test, sequence, choice, loop) on
   registers bounded by `2 ^ 2 ^ n` become a network with `O(n + size)` reactions. Control points are species, which
   are free. A wrong guess is abandoned: the program restarts, after cleaning the registers with zero tests.
3. Search (`check`, `prog`). Walk from the start to a guessed state `d`, then certify that no state reachable from
   `d` changes `Y`, by inductive counting (Immerman, Szelepcsényi): from the size of the set reached in `k` steps,
   count the edges that leave it, then find a set of end points that accounts for all these edges. The free room is
   kept as one more coordinate, so the molecule bound holds by itself. The program has size `O(r)`.
4. `2 ^ 2 ^ ((D + 6) * r)` exceeds all counters (`bound`).

The bound on molecule counts comes from the statement; the idea of compiling the search is that of Luchsinger, Doty and
Soloveichik (DNA 29, 2023), Theorem 7, by a different construction.
-/

namespace CH
section HA
open Classical in
noncomputable def dl {α : Type} (a : α) : α → ℕ := fun s => if s = a then 1 else 0
noncomputable def cnt {α : Type} : List α → α → ℕ
  | [] => 0
  | a :: l => dl a + cnt l

def Fires {α : Type} (l r : List α) (u v : α → ℕ) : Prop :=
  ∀ s, cnt l s ≤ u s ∧ v s + cnt l s = u s + cnt r s

/-- Species: tokens, return tokens, registers (level, variety), outer species. -/
inductive Sp (ι β : Type) : Type
  | tok : ℕ → (Fin 4 ⊕ ι) → ℕ → Sp ι β
  | ret : ℕ → (Fin 4 ⊕ ι) → Fin 4 → Sp ι β
  | reg : ℕ → (Fin 4 ⊕ ι) → Sp ι β
  | o : β → Sp ι β

open Sp
variable {ι β : Type}

def en (t : Bool) : ℕ := if t then 4 else 0
def ci : Fin 4 → Fin 4 := ![2, 0, 1, 3]
def cp (q : Fin 4) (t : Bool) : ℕ := if t then ![1, 3, 3, 1] q else ![0, 2, 1, 4] q

def base (k : Fin 4 ⊕ ι) : List (Sp ι β) × List (Sp ι β) := ([tok 0 k 0], [tok 0 k 4, reg 0 k, reg 0 k])
def call (j : ℕ) (k : Fin 4 ⊕ ι) (q : Fin 4) (t : Bool) : List (Sp ι β) × List (Sp ι β) :=
  ([tok (j+1) k (cp q t)], [tok j (Sum.inl (ci q)) (en t), ret (j+1) k q])
def mvr (j : ℕ) (k : Fin 4 ⊕ ι) : List (Sp ι β) × List (Sp ι β) :=
  ([tok (j+1) k 1, reg j (Sum.inl 2)], [tok (j+1) k 2, reg j (Sum.inl 3)])
def lpr (j : ℕ) (k : Fin 4 ⊕ ι) : List (Sp ι β) × List (Sp ι β) :=
  ([tok (j+1) k 3, reg j (Sum.inl 0)], [tok (j+1) k 3, reg j (Sum.inl 1), reg (j+1) k])

/-- All rules of the exact generator at level `j`, variety `k`. -/
def rules : ℕ → (Fin 4 ⊕ ι) → List (List (Sp ι β) × List (Sp ι β))
  | 0, k => [base k]
  | j+1, k => [call j k 0 false, call j k 0 true, call j k 1 false, call j k 1 true,
      call j k 2 false, call j k 2 true, call j k 3 false, call j k 3 true, mvr j k, lpr j k]

/-- One reversible step with rules of level at most `j` among the allowed varieties. -/
def GS (K : ℕ → (Fin 4 ⊕ ι) → Prop) (j : ℕ) (u v : Sp ι β → ℕ) : Prop :=
  ∃ i ≤ j, ∃ k, K i k ∧ ∃ p ∈ rules (β := β) i k, Fires p.1 p.2 u v ∨ Fires p.2 p.1 u v

def low (j : ℕ) (k : Fin 4 ⊕ ι) : Sp ι β → Prop
  | tok i _ _ => i ≤ j
  | ret i _ _ => i ≤ j
  | reg i k' => i < j ∨ (i = j ∧ k' = k)
  | o _ => False

def val (j : ℕ) (t : Bool) : ℕ := if t then 2 ^ 2 ^ j else 0

structure Cfg (j : ℕ) (k : Fin 4 ⊕ ι) (t : Bool) (v : Sp ι β → ℕ) : Prop where
  tk : v (tok j k (en t)) = 1
  tk0 : ∀ i ≤ j, ∀ k' p, ¬ (i = j ∧ k' = k ∧ p = en t) → v (tok i k' p) = 0
  rt : ∀ i ≤ j, ∀ k' q, v (ret i k' q) = 0
  rg : ∀ i < j, ∀ k', v (reg i k') = 0

def Spec (K : ℕ → (Fin 4 ⊕ ι) → Prop) (β : Type) (j : ℕ) : Prop :=
  ∀ (k : Fin 4 ⊕ ι) (t : Bool) (u v : Sp ι β → ℕ), Cfg j k t u → Relation.ReflTransGen (GS K j) u v →
    (∀ s, ¬ low j k s → v s = u s) ∧
    ∀ k' t', 0 < v (tok j k' (en t')) → k' = k ∧ Cfg j k t' v ∧
      v (reg j k) + val j t = u (reg j k) + val j t'

lemma en_inj {t t' : Bool} (h : en t = en t') : t = t' := by
  cases t <;> cases t' <;> simp [en] at h ⊢


lemma cnt_not_mem {α : Type} {l : List α} {s : α} (h : s ∉ l) : cnt l s = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [cnt, dl, h.1, ih h.2]

lemma cnt_mem {α : Type} {l : List α} {s : α} (h : s ∈ l) : 1 ≤ cnt l s := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [cnt, dl]
    · have := ih h
      simp only [cnt, Pi.add_apply]; omega

lemma Fires.pos {α : Type} {l r : List α} {u v : α → ℕ} (h : Fires l r u v) {s : α} (hs : s ∈ l) :
    1 ≤ u s := (cnt_mem hs).trans (h s).1

lemma Fires.same {α : Type} {l r : List α} {u v : α → ℕ} (h : Fires l r u v) {s : α} (hl : s ∉ l)
    (hr : s ∉ r) : v s = u s := by
  have := (h s).2
  rw [cnt_not_mem hl, cnt_not_mem hr] at this
  omega

lemma spec_zero (K : ℕ → (Fin 4 ⊕ ι) → Prop) : Spec K β 0 := by
  intro k t u v hu h
  have key : (∀ s, ¬ low 0 k s → v s = u s) ∧ ∃ t', Cfg 0 k t' v ∧
      v (reg 0 k) + val 0 t = u (reg 0 k) + val 0 t' := by
    induction h with
    | refl => exact ⟨fun _ _ => rfl, t, hu, rfl⟩
    | @tail a b _ hs ih =>
      obtain ⟨hf, t', hc, hv⟩ := ih
      obtain ⟨i, hi, k', _, p, hp, hF⟩ := hs
      obtain rfl : i = 0 := by omega
      simp only [rules, List.mem_singleton] at hp
      subst hp
      have hk : k' = k := by
        by_contra hne
        rcases hF with hF | hF
        · have := hF.pos (s := tok 0 k' 0) (by simp [base])
          have := hc.tk0 0 le_rfl k' 0 (by tauto)
          omega
        · have := hF.pos (s := tok 0 k' 4) (by simp [base])
          have := hc.tk0 0 le_rfl k' 4 (by tauto)
          omega
      subst hk
      have hsame : ∀ s, s ≠ tok 0 k' 0 → s ≠ tok 0 k' 4 → s ≠ reg 0 k' → b s = a s := by
        intro s h1 h2 h3
        rcases hF with hF | hF
        · exact hF.same (by simp [base, h1]) (by simp [base, h2, h3])
        · exact hF.same (by simp [base, h2, h3]) (by simp [base, h1])
      have h0 := hc.tk0 0 le_rfl k' 0
      have h4 := hc.tk0 0 le_rfl k' 4
      have h1 := hc.tk
      have hb : ∃ t2, (∀ p, p = 0 ∨ p = 4 → b (tok 0 k' p) = if p = en t2 then 1 else 0) ∧
          b (reg 0 k') + val 0 t' = a (reg 0 k') + val 0 t2 := by
        rcases hF with hF | hF
        · refine ⟨true, ?_, ?_⟩
          · have e0 := hF (tok 0 k' 0)
            have e4 := hF (tok 0 k' 4)
            simp [base, cnt, dl] at e0 e4
            cases t' <;> simp [en] at h0 h4 h1 ⊢ <;> omega
          · have e0 := hF (tok 0 k' 0)
            have e := hF (reg 0 k')
            simp [base, cnt, dl] at e0 e
            cases t' <;> simp [en, val] at h0 h4 h1 ⊢ <;> omega
        · refine ⟨false, ?_, ?_⟩
          · have e0 := hF (tok 0 k' 0)
            have e4 := hF (tok 0 k' 4)
            simp [base, cnt, dl] at e0 e4
            cases t' <;> simp [en] at h0 h4 h1 ⊢ <;> omega
          · have e4 := hF (tok 0 k' 4)
            have e := hF (reg 0 k')
            simp [base, cnt, dl] at e4 e
            cases t' <;> simp [en, val] at h0 h4 h1 ⊢ <;> omega
      obtain ⟨t2, hb1, hb2⟩ := hb
      refine ⟨fun s hs => ?_, t2, ⟨?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [← hf s hs]
        apply hsame <;> rintro rfl <;> simp [low] at hs
      · rw [hb1 _ (by cases t2 <;> simp [en])]; simp
      · intro i hi k2 p hn
        obtain rfl : i = 0 := by omega
        by_cases hh : k2 = k' ∧ (p = 0 ∨ p = 4)
        · obtain ⟨rfl, hp⟩ := hh
          rw [hb1 p hp, if_neg (by tauto)]
        · rw [hsame _ (by simp; tauto) (by simp; tauto) (by simp)]
          refine hc.tk0 0 le_rfl k2 p ?_
          rintro ⟨_, rfl, rfl⟩
          exact hh ⟨rfl, by cases t' <;> simp [en]⟩
      · intro i hi k2 q
        rw [hsame _ (by simp) (by simp) (by simp)]; exact hc.rt i hi k2 q
      · intro i hi; omega
  obtain ⟨hf, t', hc, hv⟩ := key
  refine ⟨hf, fun k' t'' h' => ?_⟩
  by_cases hh : k' = k ∧ en t'' = en t'
  · obtain ⟨rfl, h2⟩ := hh
    obtain rfl := en_inj h2
    exact ⟨rfl, hc, hv⟩
  · have := hc.tk0 0 le_rfl k' (en t'') (by tauto)
    omega

/-- The five control points of one level: counts of A, V, U, W and the output. -/
def Cnd (M : ℕ) (o : ℤ) (p a v u w O : ℕ) : Prop :=
  (p = 0 ∧ a = 0 ∧ v = 0 ∧ u = 0 ∧ w = 0 ∧ (O : ℤ) = o) ∨
  (p = 1 ∧ a = 0 ∧ v = 0 ∧ u + w = M ∧ (O : ℤ) = o + w * M) ∨
  (p = 2 ∧ a = 0 ∧ v = 0 ∧ u + w = M ∧ (O : ℤ) + M = o + w * M) ∨
  (p = 3 ∧ a + v = M ∧ u + w = M ∧ (O : ℤ) + M = o + w * M + v) ∨
  (p = 4 ∧ a = 0 ∧ v = 0 ∧ u = 0 ∧ w = 0 ∧ (O : ℤ) = o + M * M)

/-- Common part of the invariant at level `j+1`. -/
structure Com (j : ℕ) (k : Fin 4 ⊕ ι) (o : ℤ) (u0 : Sp ι β → ℕ) (p : ℕ) (v : Sp ι β → ℕ) : Prop where
  rg : ∀ i < j, ∀ k', v (reg i k') = 0
  rg' : ∀ i', v (reg j (Sum.inr i')) = 0
  cnd : Cnd (2 ^ 2 ^ j) o p (v (reg j (Sum.inl 0))) (v (reg j (Sum.inl 1))) (v (reg j (Sum.inl 2)))
    (v (reg j (Sum.inl 3))) (v (reg (j+1) k))
  fr : ∀ s, ¬ low (j+1) k s → v s = u0 s

structure Dir (j : ℕ) (k : Fin 4 ⊕ ι) (o : ℤ) (u0 : Sp ι β → ℕ) (p : ℕ) (v : Sp ι β → ℕ) : Prop
    extends Com j k o u0 p v where
  tk : v (tok (j+1) k p) = 1
  tk0 : ∀ i ≤ j+1, ∀ k' p', ¬ (i = j+1 ∧ k' = k ∧ p' = p) → v (tok i k' p') = 0
  rt : ∀ i ≤ j+1, ∀ k' q, v (ret i k' q) = 0

structure Ins (j : ℕ) (k : Fin 4 ⊕ ι) (o : ℤ) (u0 : Sp ι β → ℕ) (q : Fin 4) (t : Bool)
    (v : Sp ι β → ℕ) : Prop extends Com j k o u0 (cp q t) v where
  tk : v (tok j (Sum.inl (ci q)) (en t)) = 1
  tk0 : ∀ i ≤ j+1, ∀ k' p', ¬ (i = j ∧ k' = Sum.inl (ci q) ∧ p' = en t) → v (tok i k' p') = 0
  rt : v (ret (j+1) k q) = 1
  rt0 : ∀ i ≤ j+1, ∀ k' q', ¬ (i = j+1 ∧ k' = k ∧ q' = q) → v (ret i k' q') = 0

lemma side_tok {i : ℕ} {k : Fin 4 ⊕ ι} {p : List (Sp ι β) × List (Sp ι β)} (hp : p ∈ rules i k) :
    (∃ i' ≤ i, ∃ k' p', tok i' k' p' ∈ p.1) ∧ (∃ i' ≤ i, ∃ k' p', tok i' k' p' ∈ p.2) := by
  cases i with
  | zero =>
    simp only [rules, List.mem_singleton] at hp; subst hp
    exact ⟨⟨0, le_rfl, k, 0, by simp [base]⟩, ⟨0, le_rfl, k, 4, by simp [base]⟩⟩
  | succ j =>
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hc : ∀ q t, p = call j k q t → _ := fun q t (h : p = call j k q t) =>
      show (∃ i' ≤ j+1, ∃ k' p', tok i' k' p' ∈ p.1) ∧ (∃ i' ≤ j+1, ∃ k' p', tok i' k' p' ∈ p.2) from
      h ▸ ⟨⟨j+1, le_rfl, k, cp q t, by simp [call]⟩, ⟨j, by omega, Sum.inl (ci q), en t, by simp [call]⟩⟩
    rcases hp with h | h | h | h | h | h | h | h | h | h
    all_goals first
      | exact hc _ _ h
      | (subst h; exact ⟨⟨j+1, le_rfl, k, 1, by simp [mvr]⟩, ⟨j+1, le_rfl, k, 2, by simp [mvr]⟩⟩)
      | (subst h; exact ⟨⟨j+1, le_rfl, k, 3, by simp [lpr]⟩, ⟨j+1, le_rfl, k, 3, by simp [lpr]⟩⟩)

lemma rules_succ {j : ℕ} {k : Fin 4 ⊕ ι} {p : List (Sp ι β) × List (Sp ι β)} :
    p ∈ rules (j+1) k ↔ (∃ q t, p = call j k q t) ∨ p = mvr j k ∨ p = lpr j k := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    all_goals first
      | exact Or.inl ⟨_, _, h⟩
      | exact Or.inr (Or.inl h)
      | exact Or.inr (Or.inr h)
  · rintro (⟨q, t, h⟩ | h | h)
    · fin_cases q <;> cases t <;> simp [h]
    · simp [h]
    · simp [h]

end HA
end CH

namespace CH
section HB
open Sp
variable {ι β : Type}

lemma dir_call {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 a b : Sp ι β → ℕ} {q : Fin 4} {t : Bool}
    (h : Dir j k o u0 (cp q t) a) (hF : Fires (call (β := β) j k q t).1 (call j k q t).2 a b) :
    Ins j k o u0 q t b := by
  have hs : ∀ s, s ≠ tok (j+1) k (cp q t) → s ≠ tok j (Sum.inl (ci q)) (en t) → s ≠ ret (j+1) k q →
      b s = a s := fun s h1 h2 h3 => hF.same (by simp [call, h1]) (by simp [call, h2, h3])
  have e1 := hF (tok (j+1) k (cp q t))
  have e2 := hF (tok j (Sum.inl (ci q)) (en t))
  have e3 := hF (ret (j+1) k q)
  simp [call, cnt, dl] at e1 e2 e3
  have h1 := h.tk
  have h2 := h.tk0 j (by omega) (Sum.inl (ci q)) (en t) (by omega)
  have h3 := h.rt (j+1) le_rfl k q
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega, ?_, by omega, ?_⟩
  · intro i hi k'; rw [hs _ (by simp) (by simp) (by simp)]; exact h.rg i hi k'
  · intro i'; rw [hs _ (by simp) (by simp) (by simp)]; exact h.rg' i'
  · have := h.cnd
    rwa [← hs (reg j (Sum.inl 0)) (by simp) (by simp) (by simp),
      ← hs (reg j (Sum.inl 1)) (by simp) (by simp) (by simp),
      ← hs (reg j (Sum.inl 2)) (by simp) (by simp) (by simp),
      ← hs (reg j (Sum.inl 3)) (by simp) (by simp) (by simp),
      ← hs (reg (j+1) k) (by simp) (by simp) (by simp)] at this
  · intro s hl
    rw [← h.fr s hl]
    apply hs <;> rintro rfl <;> simp [low] at hl
  · intro i hi k' p' hn
    by_cases hh : tok i k' p' = (tok (j+1) k (cp q t) : Sp ι β)
    · rw [hh]; omega
    · rw [hs _ hh (by simpa using hn) (by simp)]
      exact h.tk0 i hi k' p' (by simpa using hh)
  · intro i hi k' q' hn
    rw [hs _ (by simp) (by simp) (by simpa using hn)]
    exact h.rt i hi k' q'

lemma ins_call {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 a b : Sp ι β → ℕ} {q : Fin 4} {t : Bool}
    (h : Ins j k o u0 q t a) (hF : Fires (call (β := β) j k q t).2 (call j k q t).1 a b) :
    Dir j k o u0 (cp q t) b := by
  have hs : ∀ s, s ≠ tok (j+1) k (cp q t) → s ≠ tok j (Sum.inl (ci q)) (en t) → s ≠ ret (j+1) k q →
      b s = a s := fun s h1 h2 h3 => hF.same (by simp [call, h2, h3]) (by simp [call, h1])
  have e1 := hF (tok (j+1) k (cp q t))
  have e2 := hF (tok j (Sum.inl (ci q)) (en t))
  have e3 := hF (ret (j+1) k q)
  simp [call, cnt, dl] at e1 e2 e3
  have h1 := h.tk
  have h2 := h.tk0 (j+1) le_rfl k (cp q t) (by omega)
  have h3 := h.rt
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega, ?_, ?_⟩
  · intro i hi k'; rw [hs _ (by simp) (by simp) (by simp)]; exact h.rg i hi k'
  · intro i'; rw [hs _ (by simp) (by simp) (by simp)]; exact h.rg' i'
  · have := h.cnd
    rwa [← hs (reg j (Sum.inl 0)) (by simp) (by simp) (by simp),
      ← hs (reg j (Sum.inl 1)) (by simp) (by simp) (by simp),
      ← hs (reg j (Sum.inl 2)) (by simp) (by simp) (by simp),
      ← hs (reg j (Sum.inl 3)) (by simp) (by simp) (by simp),
      ← hs (reg (j+1) k) (by simp) (by simp) (by simp)] at this
  · intro s hl
    rw [← h.fr s hl]
    apply hs <;> rintro rfl <;> simp [low] at hl
  · intro i hi k' p' hn
    by_cases hh : tok i k' p' = (tok j (Sum.inl (ci q)) (en t) : Sp ι β)
    · rw [hh]; omega
    · rw [hs _ (by simpa using hn) hh (by simp)]
      exact h.tk0 i hi k' p' (by simpa using hh)
  · intro i hi k' q'
    by_cases hh : ret i k' q' = (ret (j+1) k q : Sp ι β)
    · rw [hh]; omega
    · rw [hs _ (by simp) (by simp) hh]
      exact h.rt0 i hi k' q' (by simpa using hh)

/-- A step that moves the token of the level from `p` to `p'` and changes only registers. -/
lemma dir_move {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 a b : Sp ι β → ℕ} {p p' : ℕ}
    (h : Dir j k o u0 p a)
    (hs : ∀ s, s ≠ tok (j+1) k p → s ≠ tok (j+1) k p' → (∀ r, s ≠ reg j (Sum.inl r)) →
      s ≠ reg (j+1) k → b s = a s)
    (h1 : b (tok (j+1) k p') = 1) (h2 : p ≠ p' → b (tok (j+1) k p) = 0)
    (hc : Cnd (2 ^ 2 ^ j) o p' (b (reg j (Sum.inl 0))) (b (reg j (Sum.inl 1))) (b (reg j (Sum.inl 2)))
    (b (reg j (Sum.inl 3))) (b (reg (j+1) k))) : Dir j k o u0 p' b := by
  refine ⟨⟨?_, ?_, hc, ?_⟩, h1, ?_, ?_⟩
  · intro i hi k'
    rw [hs _ (by simp) (by simp) (by intro r; simp; omega) (by simp; omega)]; exact h.rg i hi k'
  · intro i'; rw [hs _ (by simp) (by simp) (by simp) (by simp)]; exact h.rg' i'
  · intro s hl
    rw [← h.fr s hl]
    apply hs
    · rintro rfl; simp [low] at hl
    · rintro rfl; simp [low] at hl
    · rintro r rfl; simp [low] at hl
    · rintro rfl; simp [low] at hl
  · intro i hi k' p2 hn
    by_cases hh : tok i k' p2 = (tok (j+1) k p : Sp ι β)
    · rw [hh]; apply h2; rintro rfl; simp at hh; tauto
    · rw [hs _ hh (by simpa using hn) (by simp) (by simp)]
      exact h.tk0 i hi k' p2 (by simpa using hh)
  · intro i hi k' q'
    rw [hs _ (by simp) (by simp) (by simp) (by simp)]
    exact h.rt i hi k' q'

lemma dir_mvr {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 a b : Sp ι β → ℕ} {p : ℕ}
    (h : Dir j k o u0 p a) (hF : Fires (mvr (β := β) j k).1 (mvr j k).2 a b ∨
      Fires (mvr (β := β) j k).2 (mvr j k).1 a b) : ∃ p', Dir j k o u0 p' b := by
  have hc := h.cnd
  have ht := h.tk
  rcases hF with hF | hF
  · have hp : p = 1 := by
      by_contra hne
      have := hF.pos (s := tok (j+1) k 1) (by simp [mvr])
      have := h.tk0 (j+1) le_rfl k 1 (by tauto)
      omega
    subst hp
    have e1 := hF (tok (j+1) k 1)
    have e2 := hF (tok (j+1) k 2)
    have h2 := h.tk0 (j+1) le_rfl k 2 (by simp)
    have r0 := hF (reg j (Sum.inl 0))
    have r1 := hF (reg j (Sum.inl 1))
    have r2 := hF (reg j (Sum.inl 2))
    have r3 := hF (reg j (Sum.inl 3))
    have r4 := hF (reg (j+1) k)
    simp [mvr, cnt, dl] at e1 e2 r0 r1 r2 r3 r4
    refine ⟨2, dir_move h (fun s s1 s2 s3 s4 => hF.same (by simp [mvr, s1, s3]) (by simp [mvr, s2, s3]))
      (by omega) (by omega) ?_⟩
    rw [r0, r1, r4]
    simp only [Cnd] at hc ⊢
    simp at hc ⊢
    refine ⟨hc.1, hc.2.1, by omega, ?_⟩
    have : b (reg j (Sum.inl 3)) = a (reg j (Sum.inl 3)) + 1 := by omega
    rw [this, hc.2.2.2]; push_cast; ring
  · have hp : p = 2 := by
      by_contra hne
      have := hF.pos (s := tok (j+1) k 2) (by simp [mvr])
      have := h.tk0 (j+1) le_rfl k 2 (by tauto)
      omega
    subst hp
    have e1 := hF (tok (j+1) k 1)
    have e2 := hF (tok (j+1) k 2)
    have h2 := h.tk0 (j+1) le_rfl k 1 (by simp)
    have r0 := hF (reg j (Sum.inl 0))
    have r1 := hF (reg j (Sum.inl 1))
    have r2 := hF (reg j (Sum.inl 2))
    have r3 := hF (reg j (Sum.inl 3))
    have r4 := hF (reg (j+1) k)
    simp [mvr, cnt, dl] at e1 e2 r0 r1 r2 r3 r4
    refine ⟨1, dir_move h (fun s s1 s2 s3 s4 => hF.same (by simp [mvr, s1, s3]) (by simp [mvr, s2, s3]))
      (by omega) (by omega) ?_⟩
    rw [r0, r1, r4]
    simp only [Cnd] at hc ⊢
    simp at hc ⊢
    refine ⟨hc.1, hc.2.1, by omega, ?_⟩
    have : a (reg j (Sum.inl 3)) = b (reg j (Sum.inl 3)) + 1 := by omega
    have h3 := hc.2.2.2
    rw [this] at h3; push_cast at h3; linarith

lemma dir_lpr {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 a b : Sp ι β → ℕ} {p : ℕ}
    (h : Dir j k o u0 p a) (hF : Fires (lpr (β := β) j k).1 (lpr j k).2 a b ∨
      Fires (lpr (β := β) j k).2 (lpr j k).1 a b) : ∃ p', Dir j k o u0 p' b := by
  have hc := h.cnd
  have ht := h.tk
  have hp : p = 3 := by
    by_contra hne
    have := h.tk0 (j+1) le_rfl k 3 (by tauto)
    rcases hF with hF | hF
    · have := hF.pos (s := tok (j+1) k 3) (by simp [lpr])
      omega
    · have := hF.pos (s := tok (j+1) k 3) (by simp [lpr])
      omega
  subst hp
  rcases hF with hF | hF
  all_goals
    have e1 := hF (tok (j+1) k 3)
    have r0 := hF (reg j (Sum.inl 0))
    have r1 := hF (reg j (Sum.inl 1))
    have r2 := hF (reg j (Sum.inl 2))
    have r3 := hF (reg j (Sum.inl 3))
    have r4 := hF (reg (j+1) k)
    simp [lpr, cnt, dl] at e1 r0 r1 r2 r3 r4
    refine ⟨3, dir_move h (fun s s1 s2 s3 s4 => hF.same (by simp [lpr, s1, s3, s4]) (by simp [lpr, s2, s3, s4]))
      (by omega) (by omega) ?_⟩
    rw [r2, r3]
    simp only [Cnd] at hc ⊢
    simp at hc ⊢
    refine ⟨by omega, by omega, ?_⟩
    have h3 := hc.2.2
    push_cast [← @Nat.cast_inj ℤ] at r1 r4
    linarith [r1, r4]

lemma cnd_call {M : ℕ} {o : ℤ} {q : Fin 4} {t t' : Bool} {r r' : Fin 4 → ℕ} {O : ℕ}
    (h : Cnd M o (cp q t) (r 0) (r 1) (r 2) (r 3) O) (hr : ∀ i, i ≠ ci q → r' i = r i)
    (he : r' (ci q) + (if t then M else 0) = r (ci q) + (if t' then M else 0)) :
    Cnd M o (cp q t') (r' 0) (r' 1) (r' 2) (r' 3) O := by
  by_cases htt : t = t'
  · subst htt
    have : r' = r := by
      funext i
      by_cases hi : i = ci q
      · subst hi; omega
      · exact hr i hi
    rwa [this]
  · have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    have h3 := hr 3
    fin_cases q <;> cases t <;> cases t' <;> simp [ci] at h0 h1 h2 h3 he htt <;>
      simp [Cnd, cp] at h ⊢
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have : r' 3 = 0 := by omega
      rw [this, h.2.2.2.2]; simp
    · have h5 : r 3 = 0 := by omega
      rw [h5] at h
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      simpa using h.2.2.2
    · refine ⟨by omega, by omega, ?_⟩
      have h5 : r' 1 = 0 := by omega
      rw [h5, h3]; simpa using h.2.2.2
    · have h5 : r 1 = 0 := by omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [h5] at h; rw [h3]; simpa using h.2.2
    · refine ⟨by omega, by omega, ?_⟩
      have h5 : r' 1 = M := by omega
      rw [h5, h3, h.2.2.2]
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have h5 : r 1 = M := by omega
      have := h.2.2
      rw [h5] at this; rw [h3]; linarith
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have h5 : r' 3 = M := by omega
      rw [h5, h.2.2.2.2]
    · refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have h5 : r 3 = M := by omega
      have := h.2.2.2
      rwa [h5] at this

end HB
end CH

namespace CH
section HC
open Sp
variable {ι β : Type}

lemma Ins.cfg {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 v : Sp ι β → ℕ} {q : Fin 4} {t : Bool}
    (h : Ins j k o u0 q t v) : Cfg j (Sum.inl (ci q)) t v :=
  ⟨h.tk, fun i hi k' p hn => h.tk0 i (by omega) k' p hn,
    fun i hi k' q' => h.rt0 i (by omega) k' q' (by omega), h.rg⟩

lemma ins_trans {j : ℕ} {k : Fin 4 ⊕ ι} {o : ℤ} {u0 w a : Sp ι β → ℕ} {q : Fin 4} {t t' : Bool}
    (h : Ins j k o u0 q t w) (hf : ∀ s, ¬ low j (Sum.inl (ci q)) s → a s = w s)
    (hc : Cfg j (Sum.inl (ci q)) t' a)
    (hv : a (reg j (Sum.inl (ci q))) + val j t = w (reg j (Sum.inl (ci q))) + val j t') :
    Ins j k o u0 q t' a := by
  refine ⟨⟨hc.rg, ?_, ?_, ?_⟩, hc.tk, ?_, ?_, ?_⟩
  · intro i'; rw [hf _ (by simp [low])]; exact h.rg' i'
  · rw [hf (reg (j+1) k) (by simp [low])]
    refine cnd_call (r := fun i => w (reg j (Sum.inl i))) (r' := fun i => a (reg j (Sum.inl i))) h.cnd ?_ hv
    intro i hi
    exact hf _ (by simp [low, hi])
  · intro s hs
    rw [← h.fr s hs]
    apply hf
    cases s <;> simp [low] at hs ⊢ <;> try omega
  · intro i hi k' p' hn
    by_cases hij : i ≤ j
    · exact hc.tk0 i hij k' p' hn
    · rw [hf _ (by simp [low]; omega)]
      exact h.tk0 i hi k' p' (by omega)
  · rw [hf _ (by simp [low])]; exact h.rt
  · intro i hi k' q' hn
    by_cases hij : i ≤ j
    · exact hc.rt i hij k' q'
    · rw [hf _ (by simp [low]; omega)]
      exact h.rt0 i hi k' q' hn

lemma spec_succ (K : ℕ → (Fin 4 ⊕ ι) → Prop) (j : ℕ) (IH : Spec K β j) : Spec K β (j+1) := by
  intro k t u v hu h
  set o : ℤ := (u (reg (j+1) k) : ℤ) - val (j+1) t with ho
  have key : (∃ p, Dir j k o u p v) ∨
      ∃ q t' w, Ins j k o u q t' w ∧ Relation.ReflTransGen (GS K j) w v := by
    induction h with
    | refl =>
      refine Or.inl ⟨en t, ⟨⟨fun i hi => hu.rg i (by omega), fun _ => hu.rg j (by omega) _, ?_,
        fun _ _ => rfl⟩, hu.tk, hu.tk0, hu.rt⟩⟩
      rw [hu.rg j (by omega), hu.rg j (by omega), hu.rg j (by omega), hu.rg j (by omega)]
      cases t
      · simp [Cnd, en, ho, val]
      · simp [Cnd, en, ho, val, pow_succ, pow_mul]
    | @tail a b hua hs ih =>
      obtain ⟨i, hi, k', hK, p, hp, hF⟩ := hs
      have hst := side_tok hp
      by_cases hij : i ≤ j
      · rcases ih with ⟨p', hD⟩ | ⟨q, t', w, hI, hw⟩
        · exfalso
          have : ∃ i' ≤ i, ∃ k' p', 1 ≤ a (tok i' k' p') := by
            rcases hF with hF | hF
            · obtain ⟨i', h1, k2, p2, h2⟩ := hst.1
              exact ⟨i', h1, k2, p2, hF.pos h2⟩
            · obtain ⟨i', h1, k2, p2, h2⟩ := hst.2
              exact ⟨i', h1, k2, p2, hF.pos h2⟩
          obtain ⟨i', h1, k2, p2, h2⟩ := this
          have := hD.tk0 i' (by omega) k2 p2 (by omega)
          omega
        · exact Or.inr ⟨q, t', w, hI, hw.tail ⟨i, hij, k', hK, p, hp, hF⟩⟩
      · obtain rfl : i = j+1 := by omega
        rcases ih with ⟨p', hD⟩ | ⟨q, t', w, hI, hw⟩
        · have htk : ∀ p2, 1 ≤ a (tok (j+1) k' p2) → k' = k ∧ p2 = p' := by
            intro p2 h2
            by_contra hne
            have := hD.tk0 (j+1) le_rfl k' p2 (by tauto)
            omega
          rcases rules_succ.1 hp with ⟨q, t2, rfl⟩ | rfl | rfl
          · rcases hF with hF | hF
            · obtain ⟨rfl, rfl⟩ := htk _ (hF.pos (s := tok (j+1) k' (cp q t2)) (by simp [call]))
              exact Or.inr ⟨q, t2, b, dir_call hD hF, .refl⟩
            · exfalso
              have := hF.pos (s := tok j (Sum.inl (ci q)) (en t2)) (by simp [call])
              have := hD.tk0 j (by omega) (Sum.inl (ci q)) (en t2) (by omega)
              omega
          · obtain ⟨rfl, -⟩ : k' = k ∧ True := by
              rcases hF with hF | hF
              · exact ⟨(htk 1 (hF.pos (by simp [mvr]))).1, trivial⟩
              · exact ⟨(htk 2 (hF.pos (by simp [mvr]))).1, trivial⟩
            exact Or.inl (dir_mvr hD hF)
          · obtain ⟨rfl, -⟩ : k' = k ∧ True := by
              rcases hF with hF | hF
              · exact ⟨(htk 3 (hF.pos (by simp [lpr]))).1, trivial⟩
              · exact ⟨(htk 3 (hF.pos (by simp [lpr]))).1, trivial⟩
            exact Or.inl (dir_lpr hD hF)
        · obtain ⟨hf, hg⟩ := IH _ _ _ _ hI.cfg hw
          have hno : ∀ k2 p2, a (tok (j+1) k2 p2) = 0 := by
            intro k2 p2
            rw [hf _ (by simp [low])]
            exact hI.tk0 (j+1) le_rfl k2 p2 (by omega)
          have hno' : ∀ k2 p2, ¬ 1 ≤ a (tok (j+1) k2 p2) := fun k2 p2 => by rw [hno]; omega
          rcases rules_succ.1 hp with ⟨q', t2, rfl⟩ | rfl | rfl
          · rcases hF with hF | hF
            · exact absurd (hF.pos (by simp [call])) (hno' k' (cp q' t2))
            · have h1 := hF.pos (s := ret (j+1) k' q') (by simp [call])
              have h2 := hF.pos (s := tok j (Sum.inl (ci q')) (en t2)) (by simp [call])
              rw [hf _ (by simp [low])] at h1
              obtain ⟨rfl, rfl⟩ : k' = k ∧ q' = q := by
                by_contra hne
                have := hI.rt0 (j+1) le_rfl k' q' (by tauto)
                omega
              obtain ⟨-, hc, hv⟩ := hg _ _ h2
              exact Or.inl ⟨_, ins_call (ins_trans hI hf hc hv) hF⟩
          · rcases hF with hF | hF
            · exact absurd (hF.pos (by simp [mvr])) (hno' k' 1)
            · exact absurd (hF.pos (by simp [mvr])) (hno' k' 2)
          · rcases hF with hF | hF
            · exact absurd (hF.pos (by simp [lpr])) (hno' k' 3)
            · exact absurd (hF.pos (by simp [lpr])) (hno' k' 3)
  rcases key with ⟨p, hD⟩ | ⟨q, t', w, hI, hw⟩
  · refine ⟨hD.fr, fun k' t' h' => ?_⟩
    obtain ⟨rfl, rfl⟩ : k' = k ∧ en t' = p := by
      by_contra hne
      have := hD.tk0 (j+1) le_rfl k' (en t') (by tauto)
      omega
    have hc := hD.cnd
    have hz : v (reg j (Sum.inl 0)) = 0 ∧ v (reg j (Sum.inl 1)) = 0 ∧ v (reg j (Sum.inl 2)) = 0 ∧
        v (reg j (Sum.inl 3)) = 0 ∧ (v (reg (j+1) k') : ℤ) = o + val (j+1) t' := by
      cases t'
      · simpa [Cnd, en, val] using hc
      · simp [Cnd, en, val, pow_succ, pow_mul] at hc ⊢
        refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
        rw [hc.2.2.2.2]
    refine ⟨rfl, ⟨hD.tk, hD.tk0, hD.rt, ?_⟩, by omega⟩
    intro i hi k2
    by_cases hij : i < j
    · exact hD.rg i hij k2
    · obtain rfl : i = j := by omega
      rcases k2 with k2 | k2
      · fin_cases k2
        · exact hz.1
        · exact hz.2.1
        · exact hz.2.2.1
        · exact hz.2.2.2.1
      · exact hD.rg' k2
  · obtain ⟨hf, hg⟩ := IH _ _ _ _ hI.cfg hw
    refine ⟨fun s hs => ?_, fun k' t'' h' => ?_⟩
    · rw [← hI.fr s hs]
      apply hf
      cases s <;> simp [low] at hs ⊢ <;> try omega
    · exfalso
      rw [hf _ (by simp [low])] at h'
      have := hI.tk0 (j+1) le_rfl k' (en t'') (by omega)
      omega

lemma spec_all (K : ℕ → (Fin 4 ⊕ ι) → Prop) (j : ℕ) : Spec K β j := by
  induction j with
  | zero => exact spec_zero K
  | succ j ih => exact spec_succ K j ih

/-! Completeness -/

lemma fires_add {α : Type} (l r : List α) (w : α → ℕ) : Fires l r (cnt l + w) (cnt r + w) := by
  intro s; simp only [Pi.add_apply]; omega

lemma GS.symm {K : ℕ → (Fin 4 ⊕ ι) → Prop} {j : ℕ} {u v : Sp ι β → ℕ} (h : GS K j u v) : GS K j v u := by
  obtain ⟨i, hi, k, hk, p, hp, hF⟩ := h
  refine ⟨i, hi, k, hk, p, hp, ?_⟩
  have : ∀ l r : List (Sp ι β), Fires l r u v → Fires r l v u := fun l r h s => by
    have := h s; omega
  exact hF.symm.imp (this _ _) (this _ _)

abbrev GR (K : ℕ → (Fin 4 ⊕ ι) → Prop) (j : ℕ) : (Sp ι β → ℕ) → (Sp ι β → ℕ) → Prop :=
  Relation.ReflTransGen (GS K j)

lemma GR.symm {K : ℕ → (Fin 4 ⊕ ι) → Prop} {j : ℕ} {u v : Sp ι β → ℕ} (h : GR K j u v) : GR K j v u :=
  by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single h.symm).trans ih

lemma GR.mono {K : ℕ → (Fin 4 ⊕ ι) → Prop} {j j' : ℕ} (hj : j ≤ j') {u v : Sp ι β → ℕ} (h : GR K j u v) :
    GR K j' u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨i, hi, r⟩ := h
    exact ih.tail ⟨i, by omega, r⟩

lemma GR.rule {K : ℕ → (Fin 4 ⊕ ι) → Prop} {j : ℕ} {k : Fin 4 ⊕ ι} (hk : K j k)
    {p : List (Sp ι β) × List (Sp ι β)} (hp : p ∈ rules j k) {u v : Sp ι β → ℕ} (w : Sp ι β → ℕ)
    (hu : u = cnt p.1 + w) (hv : v = cnt p.2 + w) : GR K j u v := by
  subst hu hv
  exact .single ⟨j, le_rfl, k, hk, p, hp, Or.inl (fires_add _ _ _)⟩

lemma gen_complete (K : ℕ → (Fin 4 ⊕ ι) → Prop) (j : ℕ) (k : Fin 4 ⊕ ι)
    (hK : ∀ i < j, ∀ q, K i (Sum.inl q)) (hk : K j k) (w : Sp ι β → ℕ) :
    GR K j (dl (tok j k 0) + w) (dl (tok j k 4) + (2 ^ 2 ^ j) • dl (reg j k) + w) := by
  induction j generalizing k w with
  | zero =>
    refine GR.rule hk (p := base k) (by simp [rules]) w (by simp [base, cnt]) ?_
    simp only [base, cnt]; funext s; simp; ring
  | succ j ih =>
    have IH := fun q w => (ih (Sum.inl q) (fun i hi => hK i (by omega)) (hK j (by omega) q) w).mono
      (Nat.le_succ j)
    have hcall : ∀ q t, call (β := β) j k q t ∈ rules (j+1) k := fun q t =>
      rules_succ.2 (Or.inl ⟨q, t, rfl⟩)
    set M := 2 ^ 2 ^ j with hM
    have hM2 : 2 ^ 2 ^ (j+1) = M * M := by rw [hM]; ring
    set T : ℕ → Sp ι β → ℕ := fun p => dl (tok (j+1) k p)
    set A : Sp ι β → ℕ := dl (reg j (Sum.inl 0)) with hA
    set V : Sp ι β → ℕ := dl (reg j (Sum.inl 1)) with hV
    set U : Sp ι β → ℕ := dl (reg j (Sum.inl 2)) with hU
    set W : Sp ι β → ℕ := dl (reg j (Sum.inl 3)) with hW
    set O : Sp ι β → ℕ := dl (reg (j+1) k) with hO
    -- a call from start to end
    have up : ∀ (q : Fin 4) (w : Sp ι β → ℕ), GR K (j+1) (T (cp q false) + w) (T (cp q true) + M • dl (reg j (Sum.inl (ci q))) + w) := by
      intro q w
      set X : Sp ι β → ℕ := dl (reg j (Sum.inl (ci q))) with hX
      refine (GR.rule hk (hcall q false) w (by simp [call, cnt, T]) rfl).trans ?_
      have h1 := IH (ci q) (dl (ret (j+1) k q) + w)
      refine Relation.ReflTransGen.trans (b := dl (tok j (Sum.inl (ci q)) 0) + (dl (ret (j+1) k q) + w)) ?_
        (h1.trans ?_)
      · have : cnt (call (β := β) j k q false).2 + w = dl (tok j (Sum.inl (ci q)) 0) + (dl (ret (j+1) k q) + w) := by
          simp [call, cnt, en, add_assoc]
        rw [this]
      · refine GR.symm (GR.rule hk (hcall q true) (M • X + w) ?_ ?_)
        · simp [call, cnt, T, add_assoc]
        · simp only [call, cnt, en]; funext s; simp; ring
    have loop : ∀ (n : ℕ) (w : Sp ι β → ℕ), GR K (j+1) (T 3 + n • A + w) (T 3 + n • V + n • O + w) := by
      intro n
      induction n with
      | zero => intro w; simp; exact .refl
      | succ n ihn =>
        intro w
        refine (GR.rule hk (rules_succ.2 (Or.inr (Or.inr rfl))) (n • A + w) ?_ rfl).trans ?_
        · simp only [lpr, cnt, T, hA]; funext s; simp; ring
        · have := ihn (V + O + w)
          convert this using 1
          · simp only [lpr, cnt, T, hA, hV, hO]; funext s; simp; ring
          · funext s; simp; ring
    have round : ∀ (w : Sp ι β → ℕ), GR K (j+1) (T 1 + U + w) (T 1 + W + M • O + w) := by
      intro w
      refine (GR.rule hk (rules_succ.2 (Or.inr (Or.inl rfl))) w ?_ rfl).trans ?_
      · simp only [mvr, cnt, T, hU]; funext s; simp
      · have h1 := up 1 (W + w)
        have h2 := loop M (W + w)
        have h3 := (up 2 (W + M • O + w)).symm
        have e : cnt (mvr (β := β) j k).2 + w = T (cp 1 false) + (W + w) := by
          simp only [mvr, cnt, T, hW, cp]; funext s; simp; ring
        rw [e]
        refine h1.trans (Relation.ReflTransGen.trans (b := T 3 + M • A + (W + w)) ?_ (h2.trans ?_))
        · simp [cp, ci, hA]; exact .refl
        · convert h3 using 1
          · simp [cp, ci, hV]; funext s; simp; ring
          · simp [cp]; funext s; simp; ring
    have rounds : ∀ (n : ℕ) (w : Sp ι β → ℕ), GR K (j+1) (T 1 + n • U + w) (T 1 + n • W + (n * M) • O + w) := by
      intro n
      induction n with
      | zero => intro w; simp; exact .refl
      | succ n ihn =>
        intro w
        have h1 := round (n • U + w)
        have h2 := ihn (W + M • O + w)
        convert h1.trans (Relation.ReflTransGen.trans (b := T 1 + n • U + (W + M • O + w)) ?_ h2) using 1
        · funext s; simp; ring
        · funext s; simp; ring
        · have : T 1 + W + M • O + (n • U + w) = T 1 + n • U + (W + M • O + w) := by
            funext s; simp; ring
          rw [this]
    have a1 := up 0 w
    have a2 := rounds M w
    have a3 := (up 3 ((M * M) • O + w)).symm
    refine Relation.ReflTransGen.trans (b := T (cp 0 false) + w) (by simp [cp, T]; exact .refl)
      (a1.trans (Relation.ReflTransGen.trans (b := T 1 + M • U + w) (by simp [cp, ci, hU]; exact .refl)
      (a2.trans ?_)))
    convert a3 using 1
    · simp [cp, ci, hW]; funext s; simp; ring
    · rw [hM2]; simp [cp, T]; funext s; simp; ring

end HC
end CH

namespace CH
section HD
open Sp

/-- Regular programs on bounded counters. -/
inductive Prog (ι : Type) : Type
  | inc : ι → Prog ι
  | dec : ι → Prog ι
  | zr : ι → Prog ι
  | sk : Prog ι
  | seq : Prog ι → Prog ι → Prog ι
  | alt : Prog ι → Prog ι → Prog ι
  | rep : Prog ι → Prog ι

variable {ι : Type}

open Classical in
/-- Pointwise update. -/
noncomputable def up (ρ : ι → ℕ) (i : ι) (a : ℕ) : ι → ℕ := fun j => if j = i then a else ρ j

namespace Prog
def ex (M : ℕ) : Prog ι → (ι → ℕ) → (ι → ℕ) → Prop
  | inc i => fun ρ ρ' => ρ i < M ∧ ρ' = up ρ i (ρ i + 1)
  | dec i => fun ρ ρ' => 0 < ρ i ∧ ρ' = up ρ i (ρ i - 1)
  | zr i => fun ρ ρ' => ρ i = 0 ∧ ρ' = ρ
  | sk => fun ρ ρ' => ρ' = ρ
  | seq p q => fun ρ ρ' => ∃ σ, ex M p ρ σ ∧ ex M q σ ρ'
  | alt p q => fun ρ ρ' => ex M p ρ ρ' ∨ ex M q ρ ρ'
  | rep p => Relation.ReflTransGen (ex M p)

def size : Prog ι → ℕ
  | inc _ => 1
  | dec _ => 1
  | zr _ => 1
  | sk => 1
  | seq p q => p.size + q.size + 1
  | alt p q => p.size + q.size + 1
  | rep p => p.size + 1

def regs : Prog ι → List ι
  | inc i => [i]
  | dec i => [i]
  | zr i => [i]
  | sk => []
  | seq p q => p.regs ++ q.regs
  | alt p q => p.regs ++ q.regs
  | rep p => p.regs

lemma regs_le (p : Prog ι) : p.regs.length ≤ p.size := by
  induction p <;> simp [regs, size] <;> omega
end Prog
open Prog

inductive Op (ι : Type) : Type
  | oi : ι → Op ι
  | od : ι → Op ι
  | oz : ι → Op ι
  | on : Op ι

def opx (M : ℕ) : Op ι → (ι → ℕ) → (ι → ℕ) → Prop
  | .oi i => fun ρ ρ' => ρ i < M ∧ ρ' = up ρ i (ρ i + 1)
  | .od i => fun ρ ρ' => 0 < ρ i ∧ ρ' = up ρ i (ρ i - 1)
  | .oz i => fun ρ ρ' => ρ i = 0 ∧ ρ' = ρ
  | .on => fun ρ ρ' => ρ' = ρ

def exK (M : ℕ) : List (Prog ι) → (ι → ℕ) → (ι → ℕ) → Prop
  | [] => fun ρ ρ' => ρ' = ρ
  | p :: K => fun ρ ρ' => ∃ σ, ex M p ρ σ ∧ exK M K σ ρ'

abbrev Ins3 (ι : Type) := List (Prog ι) × Op ι × List (Prog ι)

def instrs : Prog ι → List (Prog ι) → List (Ins3 ι)
  | inc i, K => [(inc i :: K, .oi i, K)]
  | dec i, K => [(dec i :: K, .od i, K)]
  | zr i, K => [(zr i :: K, .oz i, K)]
  | sk, K => [(sk :: K, .on, K)]
  | seq p q, K => (seq p q :: K, .on, p :: q :: K) :: (instrs p (q :: K) ++ instrs q K)
  | alt p q, K => (alt p q :: K, .on, p :: K) :: (alt p q :: K, .on, q :: K) :: (instrs p K ++ instrs q K)
  | rep p, K => (rep p :: K, .on, K) :: (rep p :: K, .on, p :: rep p :: K) :: instrs p (rep p :: K)

lemma instrs_len (p : Prog ι) : ∀ K, (instrs p K).length ≤ 2 * p.size := by
  induction p with
  | seq p q hp hq => intro K; have := hp (q :: K); have := hq K; simp [instrs, size]; omega
  | alt p q hp hq => intro K; have := hp K; have := hq K; simp [instrs, size]; omega
  | rep p hp => intro K; have := hp (rep p :: K); simp [instrs, size]; omega
  | _ => intro K; simp [instrs, size]

lemma instrs_sound (M : ℕ) (p : Prog ι) : ∀ K A op B, (A, op, B) ∈ instrs p K → ∀ ρ σ τ,
    opx M op ρ σ → exK M B σ τ → exK M A ρ τ := by
  induction p with
  | inc i | dec i | zr i | sk =>
    intro K A op B h ρ σ τ h1 h2
    simp only [instrs, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨σ, h1, h2⟩
  | seq p q hp hq =>
    intro K A op B h ρ σ τ h1 h2
    simp only [instrs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h | h
    · obtain rfl : σ = ρ := h1
      obtain ⟨a, ha, b, hb, hc⟩ := h2
      exact ⟨b, ⟨a, ha, hb⟩, hc⟩
    · exact hp _ _ _ _ h _ _ _ h1 h2
    · exact hq _ _ _ _ h _ _ _ h1 h2
  | alt p q hp hq =>
    intro K A op B h ρ σ τ h1 h2
    simp only [instrs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h | h
    · obtain rfl : σ = ρ := h1
      obtain ⟨a, ha, hc⟩ := h2
      exact ⟨a, Or.inl ha, hc⟩
    · obtain rfl : σ = ρ := h1
      obtain ⟨a, ha, hc⟩ := h2
      exact ⟨a, Or.inr ha, hc⟩
    · exact hp _ _ _ _ h _ _ _ h1 h2
    · exact hq _ _ _ _ h _ _ _ h1 h2
  | rep p hp =>
    intro K A op B h ρ σ τ h1 h2
    simp only [instrs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · obtain rfl : σ = ρ := h1
      exact ⟨σ, .refl, h2⟩
    · obtain rfl : σ = ρ := h1
      obtain ⟨a, ha, b, hb, hc⟩ := h2
      exact ⟨b, Relation.ReflTransGen.head ha hb, hc⟩
    · exact hp _ _ _ _ h _ _ _ h1 h2

/-- Machine step. -/
def MS (M : ℕ) (L : List (Ins3 ι)) (a b : List (Prog ι) × (ι → ℕ)) : Prop :=
  ∃ op, (a.1, op, b.1) ∈ L ∧ opx M op a.2 b.2

lemma MS.mono {M : ℕ} {L L' : List (Ins3 ι)} (h : ∀ x ∈ L, x ∈ L') {a b : List (Prog ι) × (ι → ℕ)}
    (hs : Relation.ReflTransGen (MS M L) a b) : Relation.ReflTransGen (MS M L') a b := by
  induction hs with
  | refl => exact .refl
  | tail _ hs ih => obtain ⟨op, h1, h2⟩ := hs; exact ih.tail ⟨op, h _ h1, h2⟩

lemma instrs_complete (M : ℕ) (p : Prog ι) : ∀ K ρ ρ', ex M p ρ ρ' →
    Relation.ReflTransGen (MS M (instrs p K)) (p :: K, ρ) (K, ρ') := by
  induction p with
  | inc i => intro K ρ ρ' h; exact .single ⟨.oi i, by simp [instrs], h⟩
  | dec i => intro K ρ ρ' h; exact .single ⟨.od i, by simp [instrs], h⟩
  | zr i => intro K ρ ρ' h; exact .single ⟨.oz i, by simp [instrs], h⟩
  | sk => intro K ρ ρ' h; exact .single ⟨.on, by simp [instrs], h⟩
  | seq p q hp hq =>
    intro K ρ ρ' h
    obtain ⟨σ, h1, h2⟩ := h
    refine Relation.ReflTransGen.head (b := (p :: q :: K, ρ)) ⟨.on, by simp [instrs], rfl⟩ ?_
    exact (MS.mono (by simp [instrs]; tauto) (hp (q :: K) _ _ h1)).trans
      (MS.mono (by simp [instrs]; tauto) (hq K _ _ h2))
  | alt p q hp hq =>
    intro K ρ ρ' h
    rcases h with h | h
    · refine Relation.ReflTransGen.head (b := (p :: K, ρ)) ⟨.on, by simp [instrs], rfl⟩ ?_
      exact MS.mono (by simp [instrs]; tauto) (hp K _ _ h)
    · refine Relation.ReflTransGen.head (b := (q :: K, ρ)) ⟨.on, by simp [instrs], rfl⟩ ?_
      exact MS.mono (by simp [instrs]; tauto) (hq K _ _ h)
  | rep p hp =>
    intro K ρ ρ' h
    have key : Relation.ReflTransGen (MS M (instrs (rep p) K)) (rep p :: K, ρ) (rep p :: K, ρ') := by
      induction h with
      | refl => exact .refl
      | tail _ h ih =>
        refine ih.trans ?_
        rename_i a b _
        refine Relation.ReflTransGen.head (b := (p :: rep p :: K, a)) ⟨.on, by simp [instrs], rfl⟩ ?_
        exact MS.mono (by simp [instrs]; tauto) (hp (rep p :: K) _ _ h)
    exact key.tail ⟨.on, by simp [instrs], rfl⟩

lemma instrs_reg (p : Prog ι) : ∀ K A op B, (A, op, B) ∈ instrs p K → ∀ i,
    (op = .oi i ∨ op = .od i ∨ op = .oz i) → i ∈ p.regs := by
  induction p with
  | inc i | dec i | zr i | sk =>
    intro K A op B h j hj
    simp only [instrs, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp at hj <;> simp [regs, *]
  | seq p q hp hq =>
    intro K A op B h j hj
    simp only [instrs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    simp only [regs, List.mem_append]
    rcases h with ⟨rfl, rfl, rfl⟩ | h | h
    · simp at hj
    · exact Or.inl (hp _ _ _ _ h _ hj)
    · exact Or.inr (hq _ _ _ _ h _ hj)
  | alt p q hp hq =>
    intro K A op B h j hj
    simp only [instrs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    simp only [regs, List.mem_append]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h | h
    · simp at hj
    · simp at hj
    · exact Or.inl (hp _ _ _ _ h _ hj)
    · exact Or.inr (hq _ _ _ _ h _ hj)
  | rep p hp =>
    intro K A op B h j hj
    simp only [instrs, List.mem_cons, Prod.mk.injEq] at h
    simp only [regs]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · simp at hj
    · simp at hj
    · exact hp _ _ _ _ h _ hj

/-- Outer species of the final network. -/
inductive Out (ι : Type) : Type
  | x : ι → Out ι
  | pt : List (Prog ι) → Out ι
  | ra : ι → List (Prog ι) → List (Prog ι) → Out ι
  | rb : ι → List (Prog ι) → List (Prog ι) → Out ι
  | ini : List ι → Out ι
  | rin : List ι → Out ι
  | fin : Out ι
open Out

abbrev S (ι : Type) := Sp ι (Out ι)
abbrev T (n : ℕ) (i : ι) (t : Bool) : S ι := tok n (Sum.inr i) (en t)
abbrev R (n : ℕ) (i : ι) : S ι := reg n (Sum.inr i)

/-- The directed reactions. -/
inductive DR (n : ℕ) (P : Prog ι) (I : List ι) : List (S ι) → List (S ι) → Prop
  | i1 (pre : List ι) (i : ι) (l : List ι) : I = pre ++ i :: l →
      DR n P I [o (ini (i :: l))] [T n i false, o (rin (i :: l))]
  | i2 (pre : List ι) (i : ι) (l : List ι) : I = pre ++ i :: l →
      DR n P I [T n i true, o (rin (i :: l))] [o (ini l)]
  | i3 : DR n P I [o (ini [])] [o (pt [P])]
  | inc (A B : List (Prog ι)) (i : ι) : (A, Op.oi i, B) ∈ instrs P [] →
      DR n P I [o (pt A), R n i] [o (pt B), o (x i)]
  | dec (A B : List (Prog ι)) (i : ι) : (A, Op.od i, B) ∈ instrs P [] →
      DR n P I [o (pt A), o (x i)] [o (pt B), R n i]
  | nop (A B : List (Prog ι)) : (A, Op.on, B) ∈ instrs P [] → DR n P I [o (pt A)] [o (pt B)]
  | z1 (A B : List (Prog ι)) (i : ι) : (A, Op.oz i, B) ∈ instrs P [] →
      DR n P I [o (pt A)] [T n i true, o (ra i A B)]
  | z2 (A B : List (Prog ι)) (i : ι) : (A, Op.oz i, B) ∈ instrs P [] →
      DR n P I [T n i true, o (ra i A B)] [o (pt [P])]
  | z3 (A B : List (Prog ι)) (i : ι) : (A, Op.oz i, B) ∈ instrs P [] →
      DR n P I [T n i false, o (ra i A B)] [T n i false, o (rb i A B)]
  | z4 (A B : List (Prog ι)) (i : ι) : (A, Op.oz i, B) ∈ instrs P [] →
      DR n P I [T n i true, o (rb i A B)] [o (pt B)]
  | ab (A B : List (Prog ι)) (op : Op ι) : (A, op, B) ∈ instrs P [] → DR n P I [o (pt B)] [o (pt [P])]
  | fi : DR n P I [o (pt [])] [o fin]

def Kv (n : ℕ) (I : List ι) (j : ℕ) (k : Fin 4 ⊕ ι) : Prop :=
  (j < n ∧ ∃ q, k = Sum.inl q) ∨ (j = n ∧ ∃ i ∈ I, k = Sum.inr i)

def TS (n : ℕ) (P : Prog ι) (I : List ι) (u v : S ι → ℕ) : Prop :=
  GS (Kv n I) n u v ∨ ∃ l r, DR n P I l r ∧ Fires l r u v

open Classical in
/-- Registers and their complements. -/
noncomputable def Cs (n : ℕ) (I : List ι) (ρ : ι → ℕ) : S ι → ℕ
  | o (x i) => ρ i
  | reg j (Sum.inr i) => if j = n ∧ i ∈ I then 2 ^ 2 ^ n - ρ i else 0
  | _ => 0

/-- No tokens, and registers only at level `n`. -/
structure Quiet (n : ℕ) (w : S ι → ℕ) : Prop where
  tk : ∀ i k p, w (tok i k p) = 0
  rt : ∀ i k q, w (ret i k q) = 0
  rg : ∀ i < n, ∀ k, w (reg i k) = 0

lemma quiet_o {n : ℕ} {w : S ι → ℕ} (h : Quiet n w) (z : Out ι) : Quiet n (dl (o z) + w) :=
  ⟨fun i k p => by simp [dl, h.tk], fun i k p => by simp [dl, h.rt], fun i hi k => by simp [dl, h.rg i hi]⟩

lemma quiet_Cs (n : ℕ) (I : List ι) (ρ : ι → ℕ) : Quiet n (Cs n I ρ) := by
  refine ⟨fun i k p => rfl, fun i k q => rfl, fun i hi k => ?_⟩
  rcases k with k | k
  · rfl
  · simp only [Cs]; rw [if_neg (by omega)]

open Classical in
/-- What a run of the generator can do to a quiet state. -/
lemma exit {n : ℕ} {I : List ι} {i : ι} {t : Bool} {w v : S ι → ℕ} (hw : Quiet n w)
    (h : GR (Kv n I) n (dl (T n i t) + w) v) :
    (∀ z, v (o z) = w (o z)) ∧ ∀ i' t', 1 ≤ v (T n i' t') → i' = i ∧ ∃ w', v = dl (T n i t') + w' ∧
      (∀ s, s ≠ R n i → w' s = w s) ∧ w' (R n i) + val n t = w (R n i) + val n t' := by
  have hc : Cfg n (Sum.inr i) t (dl (T n i t) + w) := by
    refine ⟨by simp [dl, hw.tk], ?_, ?_, ?_⟩
    · intro j hj k p hn
      simp [dl, hw.tk]; tauto
    · intro j hj k q; simp [dl, hw.rt]
    · intro j hj k; simp [dl, hw.rg j hj]
  obtain ⟨hf, hg⟩ := spec_all _ _ _ _ _ _ hc h
  refine ⟨fun z => by rw [hf _ (by simp [low])]; simp [dl], fun i' t' h' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg _ _ h'
  obtain rfl : i' = i := by simpa using h1
  refine ⟨rfl, fun s => if s = T n i' t' then 0 else v s, ?_, ?_, ?_⟩
  · funext s
    by_cases hs : s = T n i' t'
    · subst hs; simp [dl]; exact h2.tk
    · simp [dl, hs]
  · intro s hs
    by_cases hs' : s = T n i' t'
    · subst hs'; simp [hw.tk]
    · simp only [if_neg hs']
      by_cases hl : low n (Sum.inr i') s
      · cases s with
        | tok a b c =>
          rw [hw.tk]; apply h2.tk0 a hl
          rintro ⟨rfl, rfl, rfl⟩; exact hs' rfl
        | ret a b c => rw [hw.rt, h2.rt a hl]
        | reg a b =>
          rcases hl with hl | ⟨rfl, rfl⟩
          · rw [hw.rg a hl, h2.rg a hl]
          · exact absurd rfl hs
        | o z => exact absurd hl (by simp [low])
      · rw [hf s hl]
        have : s ≠ T n i' t := by rintro rfl; simp [low] at hl
        simp [dl, this]
  · simp [dl] at h3 ⊢; exact h3

end HD
end CH

namespace CH
section HE
open Sp Out Prog
variable {ι : Type}

lemma up_same (ρ : ι → ℕ) (i : ι) (a : ℕ) : up ρ i a i = a := by simp [up]
lemma up_ne (ρ : ι → ℕ) {i j : ι} (a : ℕ) (h : j ≠ i) : up ρ i a j = ρ j := by simp [up, h]

/-- Bounded registers, supported in `I`. -/
def OKr (n : ℕ) (I : List ι) (ρ : ι → ℕ) : Prop := (∀ i, ρ i ≤ 2 ^ 2 ^ n) ∧ ∀ i, i ∉ I → ρ i = 0

/-- Control stack `A` with registers `ρ` still computes a run of `P`. -/
def Good (n : ℕ) (P : Prog ι) (I : List ι) (A : List (Prog ι)) (ρ : ι → ℕ) : Prop :=
  OKr n I ρ ∧ (A = [P] ∨ ∃ A' op, (A', op, A) ∈ instrs P []) ∧
  ∃ ρ0, OKr n I ρ0 ∧ ∀ τ, exK (2 ^ 2 ^ n) A ρ τ → ex (2 ^ 2 ^ n) P ρ0 τ

lemma good_start {n : ℕ} {P : Prog ι} {I : List ι} {ρ : ι → ℕ} (h : OKr n I ρ) : Good n P I [P] ρ :=
  ⟨h, Or.inl rfl, ρ, h, fun τ ⟨σ, h1, h2⟩ => by obtain rfl : τ = σ := h2; exact h1⟩

lemma okr_op {n : ℕ} {P : Prog ι} {I : List ι} (hI : ∀ i ∈ P.regs, i ∈ I) {A B : List (Prog ι)}
    {op : Op ι} {ρ σ : ι → ℕ} (h : OKr n I ρ) (hi : (A, op, B) ∈ instrs P [])
    (ho : opx (2 ^ 2 ^ n) op ρ σ) : OKr n I σ := by
  cases op with
  | oi i =>
    obtain ⟨h1, rfl⟩ := ho
    have := hI i (instrs_reg P _ _ _ _ hi i (by simp))
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hh : j = i
      · subst hh; rw [up_same]; omega
      · rw [up_ne _ _ hh]; exact h.1 j
    · rw [up_ne _ _ (by rintro rfl; exact hj this)]; exact h.2 j hj
  | od i =>
    obtain ⟨h1, rfl⟩ := ho
    have := hI i (instrs_reg P _ _ _ _ hi i (by simp))
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hh : j = i
      · subst hh; rw [up_same]; have := h.1 j; omega
      · rw [up_ne _ _ hh]; exact h.1 j
    · rw [up_ne _ _ (by rintro rfl; exact hj this)]; exact h.2 j hj
  | oz i => obtain ⟨h1, rfl⟩ := ho; exact h
  | on => obtain rfl : σ = ρ := ho; exact h

lemma good_op {n : ℕ} {P : Prog ι} {I : List ι} (hI : ∀ i ∈ P.regs, i ∈ I) {A B : List (Prog ι)}
    {op : Op ι} {ρ σ : ι → ℕ} (h : Good n P I A ρ) (hi : (A, op, B) ∈ instrs P [])
    (ho : opx (2 ^ 2 ^ n) op ρ σ) : Good n P I B σ := by
  obtain ⟨h1, h2, ρ0, h3, h4⟩ := h
  exact ⟨okr_op hI h1 hi ho, Or.inr ⟨A, op, hi⟩, ρ0, h3,
    fun τ hτ => h4 τ (instrs_sound _ _ _ _ _ _ hi _ _ _ ho hτ)⟩

open Classical in
/-- Complements of the registers in `pre` are filled. -/
noncomputable def Bs (n : ℕ) (pre : List ι) : S ι → ℕ
  | reg j (Sum.inr i) => if j = n ∧ i ∈ pre then 2 ^ 2 ^ n else 0
  | _ => 0

lemma quiet_Bs (n : ℕ) (I : List ι) : Quiet n (Bs n I) := by
  refine ⟨fun i k p => rfl, fun i k q => rfl, fun i hi k => ?_⟩
  rcases k with k | k
  · rfl
  · simp only [Bs]; rw [if_neg (by omega)]

lemma Bs_all (n : ℕ) (I : List ι) : Bs n I = Cs n I (fun _ => 0) := by
  funext s; rcases s with _ | _ | ⟨j, k | k⟩ | (_ | _ | _ | _ | _ | _ | _) <;> simp [Bs, Cs]

open Classical in
/-- `Cs` with the complement of `i` removed. -/
noncomputable def Ds (n : ℕ) (I : List ι) (ρ : ι → ℕ) (i : ι) : S ι → ℕ :=
  fun s => if s = R n i then 0 else Cs n I ρ s

lemma quiet_Ds (n : ℕ) (I : List ι) (ρ : ι → ℕ) (i : ι) : Quiet n (Ds n I ρ i) := by
  have h := quiet_Cs n I ρ
  refine ⟨fun a k p => ?_, fun a k q => ?_, fun a hi k => ?_⟩
  · simp [Ds, h.tk]
  · simp [Ds, h.rt]
  · simp [Ds, h.rg a hi]

/-- Reachable states of the final network. -/
inductive Inv (n : ℕ) (P : Prog ι) (I : List ι) (y : ι) (x : ℕ) : (S ι → ℕ) → Prop
  | ini (pre l : List ι) : I = pre ++ l → Inv n P I y x (dl (o (ini l)) + Bs n pre)
  | inz (pre : List ι) (i : ι) (l : List ι) (v : S ι → ℕ) : I = pre ++ i :: l →
      GR (Kv n I) n (dl (T n i false) + (dl (o (rin (i :: l))) + Bs n pre)) v → Inv n P I y x v
  | run (A : List (Prog ι)) (ρ : ι → ℕ) : Good n P I A ρ → Inv n P I y x (dl (o (pt A)) + Cs n I ρ)
  | za (A B : List (Prog ι)) (i : ι) (ρ : ι → ℕ) (v : S ι → ℕ) : (A, Op.oz i, B) ∈ instrs P [] →
      Good n P I A ρ → GR (Kv n I) n (dl (T n i true) + (dl (o (ra i A B)) + Cs n I ρ)) v →
      Inv n P I y x v
  | zb (A B : List (Prog ι)) (i : ι) (ρ : ι → ℕ) (v : S ι → ℕ) : (A, Op.oz i, B) ∈ instrs P [] →
      Good n P I B ρ → ρ i = 0 →
      GR (Kv n I) n (dl (T n i false) + (dl (o (rb i A B)) + Ds n I ρ i)) v → Inv n P I y x v
  | fi (ρ : ι → ℕ) : ρ y = x → Inv n P I y x (dl (o fin) + Cs n I ρ)

lemma no_gs {K : ℕ → (Fin 4 ⊕ ι) → Prop} {n : ℕ} {u v : S ι → ℕ} (h : ∀ i k p, u (tok i k p) = 0) :
    ¬ GS K n u v := by
  rintro ⟨i, hi, k, hK, p, hp, hF⟩
  obtain ⟨⟨i1, -, k1, p1, h1⟩, ⟨i2, -, k2, p2, h2⟩⟩ := side_tok hp
  rcases hF with hF | hF
  · have := hF.pos h1; rw [h] at this; omega
  · have := hF.pos h2; rw [h] at this; omega

lemma fires_eq {α : Type} {l r : List α} {u v w : α → ℕ} (h : Fires l r u v) (hu : u = cnt l + w) :
    v = cnt r + w := by
  funext s
  have := h s
  rw [hu] at this
  simp only [Pi.add_apply] at this ⊢
  omega

lemma dl_same {α : Type} (a : α) : dl a a = 1 := by simp [dl]
lemma dl_ne {α : Type} {a b : α} (h : b ≠ a) : dl a b = 0 := by simp [dl, h]

lemma Cs_o (n : ℕ) (I : List ι) (ρ : ι → ℕ) (z : Out ι) (h : ∀ i, z ≠ x i) : Cs n I ρ (o z) = 0 := by
  cases z <;> simp [Cs] at h ⊢

lemma add_l {α : Type} (a : α) (w : α → ℕ) : dl a + w = cnt [a] + w := by simp [cnt]

/-- Outer tokens that can fire without the generator. -/
def hd : Out ι → Prop
  | pt _ => True
  | ini _ => True
  | _ => False

lemma dr_shape {n : ℕ} {P : Prog ι} {I : List ι} {l r : List (S ι)} (h : DR n P I l r) :
    (∃ z l', hd z ∧ l = o z :: l') ∨ (∃ i t z, (∀ i, z ≠ x i) ∧ l = [T n i t, o z]) := by
  cases h
  case i2 => exact Or.inr ⟨_, _, _, by simp, rfl⟩
  case z2 => exact Or.inr ⟨_, _, _, by simp, rfl⟩
  case z3 => exact Or.inr ⟨_, _, _, by simp, rfl⟩
  case z4 => exact Or.inr ⟨_, _, _, by simp, rfl⟩
  all_goals (refine Or.inl ⟨_, _, ?_, rfl⟩; exact True.intro)

lemma hd_ne {z : Out ι} (h : hd z) : ∀ i, z ≠ x i := by
  rintro i rfl; exact h

/-- A quiet state with one outer control token fires only the reactions of that token. -/
lemma quiet_step {n : ℕ} {P : Prog ι} {I : List ι} {z : Out ι} {w v : S ι → ℕ} (hw : Quiet n w)
    (ho : ∀ z, (∀ i, z ≠ x i) → w (o z) = 0)
    (h : TS n P I (dl (o z) + w) v) :
    ∃ l r, DR n P I l r ∧ Fires l r (dl (o z) + w) v ∧ hd z ∧ (∃ l', l = o z :: l') := by
  have hq := quiet_o hw z
  rcases h with h | ⟨l, r, hD, hF⟩
  · exact absurd h (no_gs hq.tk)
  · refine ⟨l, r, hD, hF, ?_⟩
    rcases dr_shape hD with ⟨z', l', h1, rfl⟩ | ⟨i, t, z', -, rfl⟩
    · have h2 := hF.pos (s := o z') (by simp)
      have : z' = z := by
        by_contra hne
        simp [dl, ho z' (hd_ne h1), hne] at h2
      subst this
      exact ⟨h1, l', rfl⟩
    · have := hF.pos (s := T n i t) (by simp)
      rw [hq.tk] at this; omega

/-- In a run of the generator, only the matching exits fire. -/
lemma gen_step {n : ℕ} {P : Prog ι} {I : List ι} {i : ι} {t : Bool} {z : Out ι} {w u v : S ι → ℕ}
    (hw : Quiet n w) (ho : ∀ z, (∀ i, z ≠ x i) → w (o z) = 0) (hz : ¬ hd z)
    (hu : GR (Kv n I) n (dl (T n i t) + (dl (o z) + w)) u) (h : TS n P I u v) :
    GR (Kv n I) n (dl (T n i t) + (dl (o z) + w)) v ∨
    ∃ t' l r w', l = [T n i t', o z] ∧ DR n P I l r ∧ v = cnt r + w' ∧ (∀ s, s ≠ R n i → w' s = w s) ∧
      w' (R n i) + val n t = w (R n i) + val n t' := by
  rcases h with h | ⟨l, r, hD, hF⟩
  · exact Or.inl (hu.tail h)
  right
  obtain ⟨h1, h2⟩ := exit (quiet_o hw z) hu
  have h3 : ∀ z', (∀ i, z' ≠ x i) → 1 ≤ u (o z') → z' = z := by
    intro z' h4 h5
    rw [h1] at h5
    by_contra hne
    simp [dl, ho z' h4, hne] at h5
  rcases dr_shape hD with ⟨z', l', h4, rfl⟩ | ⟨i', t', z', hz', rfl⟩
  · have := h3 z' (hd_ne h4) (hF.pos (by simp))
    subst this; exact absurd h4 hz
  · obtain rfl := h3 z' hz' (hF.pos (by simp))
    obtain ⟨rfl, w', h4, h5, h6⟩ := h2 i' t' (hF.pos (by simp))
    have hle : ∀ s, dl (o z') s ≤ w' s := by
      intro s
      by_cases hs : s = R n i'
      · subst hs; simp [dl]
      · rw [h5 s hs]; simp
    refine ⟨t', _, r, fun s => w' s - dl (o z') s, rfl, hD, fires_eq hF ?_, ?_, ?_⟩
    · rw [h4]; funext s
      have := hle s
      simp only [cnt, Pi.add_apply, Pi.zero_apply]; omega
    · intro s hs
      show w' s - _ = _
      rw [h5 s hs]; simp
    · simp [dl] at h6 ⊢; exact h6

lemma val_t (n : ℕ) : val n true = 2 ^ 2 ^ n := rfl
lemma val_f (n : ℕ) : val n false = 0 := rfl

lemma Bs_o (n : ℕ) (I : List ι) (z : Out ι) : Bs n I (o z) = 0 := rfl

lemma Ds_o (n : ℕ) (I : List ι) (ρ : ι → ℕ) (i : ι) (z : Out ι) (h : ∀ i, z ≠ x i) :
    Ds n I ρ i (o z) = 0 := by simp [Ds, Cs_o n I ρ z h]

lemma okr_zero (n : ℕ) (I : List ι) : OKr n I (fun _ => 0) := ⟨fun _ => Nat.zero_le _, fun _ _ => rfl⟩

lemma inv_step {n : ℕ} {P : Prog ι} {I : List ι} {y : ι} {x0 : ℕ} (hI : ∀ i ∈ P.regs, i ∈ I)
    (hnd : I.Nodup) (hs : ∀ ρ ρ', OKr n I ρ → ex (2 ^ 2 ^ n) P ρ ρ' → ρ' y = x0)
    {u v : S ι → ℕ} (hu : Inv n P I y x0 u) (h : TS n P I u v) : Inv n P I y x0 v := by
  have hM : 0 < 2 ^ 2 ^ n := by positivity
  cases hu with
  | ini pre l hl =>
    obtain ⟨l1, r, hD, hF, -, l', rfl⟩ := quiet_step (quiet_Bs n pre) (fun z _ => rfl) h
    generalize hl1 : o (ini l) :: l' = l1 at hD hF
    cases hD <;> simp at hl1
    case i1 pre' i l2 hl2 =>
      obtain ⟨rfl, rfl⟩ := hl1
      have := List.append_cancel_right (hl2.symm.trans hl)
      subst this
      refine Inv.inz pre' i l2 v hl2 ?_
      rw [fires_eq hF (add_l _ _)]
      simp only [cnt, add_zero, add_assoc]; exact .refl
    case i3 =>
      obtain ⟨rfl, rfl⟩ := hl1
      rw [fires_eq hF (add_l _ _), ← add_l]
      have : pre = I := by simpa using hl.symm
      rw [this, Bs_all]
      exact Inv.run _ _ (good_start (okr_zero n I))
  | inz pre i l _ hl hu =>
    rcases gen_step (quiet_Bs n pre) (fun z _ => rfl) (by simp [hd]) hu h with h | ⟨t', l1, r, w', hl1, hD, rfl, h1, h2⟩
    · exact Inv.inz pre i l v hl h
    · cases hD <;> simp at hl1
      case i2 pre' i' l' hl' =>
        obtain ⟨⟨rfl, ht⟩, -, rfl⟩ := hl1
        obtain rfl := en_inj ht
        have : cnt [o (ini l')] + w' = dl (o (ini l')) + Bs n (pre ++ [i']) := by
          simp only [cnt, add_zero]
          congr 1
          funext s
          have hni : i' ∉ pre := by
            rw [hl] at hnd
            have := List.nodup_append.1 hnd
            intro hm; exact this.2.2 i' hm i' (by simp) rfl
          by_cases hs : s = R n i'
          · subst hs
            rw [val_t, val_f] at h2
            simp [Bs, hni] at h2 ⊢; omega
          · rw [h1 s hs]
            rcases s with _ | _ | ⟨j, k | k⟩ | _ <;> simp [Bs]
            congr 1; simp at hs ⊢; tauto
        rw [this]
        exact Inv.ini _ _ (by simp [hl])
  | run A ρ hG =>
    obtain ⟨l1, r, hD, hF, -, l', rfl⟩ := quiet_step (quiet_Cs n I ρ) (Cs_o n I ρ) h
    generalize hl1 : o (pt A) :: l' = l1 at hD hF
    have hrun : ∀ B σ, Good n P I B σ → v = dl (o (pt B)) + Cs n I σ → Inv n P I y x0 v := by
      rintro B σ h1 rfl; exact Inv.run _ _ h1
    cases hD <;> simp at hl1
    case inc A' B i hi =>
      obtain ⟨rfl, rfl⟩ := hl1
      have hii := hI i (instrs_reg P _ _ _ _ hi i (by simp))
      have h1 := hF (R n i)
      simp [cnt, dl, Cs, hii] at h1
      have hG2 := good_op hI hG hi (σ := up ρ i (ρ i + 1)) ⟨by omega, rfl⟩
      refine hrun _ _ hG2 ?_
      funext s
      have h2 := hF s
      rcases s with _ | _ | ⟨j, k | k⟩ | (j | _ | _ | _ | _ | _ | _)
      all_goals simp [cnt, dl, Cs] at h2 ⊢
      all_goals try omega
      · by_cases hk : j = n ∧ k = i
        · obtain ⟨rfl, rfl⟩ := hk
          simp [hii, up] at h2 ⊢; omega
        · by_cases hki : k = i
          · subst hki
            have : j ≠ n := by tauto
            simp [this] at h2 ⊢; exact h2
          · simp [hki, up] at h2 ⊢; exact h2
      · by_cases hk : j = i
        · subst hk; simp [up] at h2 ⊢; omega
        · simp [hk, up] at h2 ⊢; exact h2
    case dec A' B i hi =>
      obtain ⟨rfl, rfl⟩ := hl1
      have hii := hI i (instrs_reg P _ _ _ _ hi i (by simp))
      have h1 := hF (o (x i))
      simp [cnt, dl, Cs] at h1
      have hG2 := good_op hI hG hi (σ := up ρ i (ρ i - 1)) ⟨by omega, rfl⟩
      refine hrun _ _ hG2 ?_
      have hb := hG.1.1 i
      funext s
      have h2 := hF s
      rcases s with _ | _ | ⟨j, k | k⟩ | (j | _ | _ | _ | _ | _ | _)
      all_goals simp [cnt, dl, Cs] at h2 ⊢
      all_goals try omega
      · by_cases hk : j = n ∧ k = i
        · obtain ⟨rfl, rfl⟩ := hk
          simp [hii, up] at h2 ⊢; omega
        · by_cases hki : k = i
          · subst hki
            have : j ≠ n := by tauto
            simp [this] at h2 ⊢; exact h2
          · simp [hki, up] at h2 ⊢; exact h2
      · by_cases hk : j = i
        · subst hk; simp [up] at h2 ⊢; omega
        · simp [hk, up] at h2 ⊢; exact h2
    case nop A' B hi =>
      obtain ⟨rfl, rfl⟩ := hl1
      refine hrun _ _ (good_op hI hG hi (σ := ρ) rfl) ?_
      rw [fires_eq hF (add_l _ _), add_l]
    case z1 A' B i hi =>
      obtain ⟨rfl, rfl⟩ := hl1
      refine Inv.za _ B i ρ v hi hG ?_
      rw [fires_eq hF (add_l _ _)]
      simp only [cnt, add_zero, add_assoc]; exact .refl
    case ab A' B op hi =>
      obtain ⟨rfl, rfl⟩ := hl1
      refine hrun _ _ (good_start hG.1) ?_
      rw [fires_eq hF (add_l _ _), add_l]
    case fi =>
      obtain ⟨rfl, rfl⟩ := hl1
      rw [fires_eq hF (add_l _ _), ← add_l]
      obtain ⟨-, -, ρ0, h1, h2⟩ := hG
      exact Inv.fi _ (hs _ _ h1 (h2 ρ rfl))
  | za A B i ρ _ hi hG hu =>
    rcases gen_step (quiet_Cs n I ρ) (Cs_o n I ρ) (by simp [hd]) hu h with h | ⟨t', l1, r, w', hl1, hD, rfl, h1, h2⟩
    · exact Inv.za A B i ρ v hi hG h
    · cases hD <;> simp at hl1
      case z2 A' B' i' hi' =>
        obtain ⟨⟨rfl, ht⟩, -, rfl, rfl⟩ := hl1
        obtain rfl := en_inj ht
        have : w' = Cs n I ρ := by
          funext s
          by_cases hs : s = R n i'
          · subst hs; omega
          · exact h1 s hs
        rw [this, ← add_l]
        exact Inv.run _ _ (good_start hG.1)
      case z3 A' B' i' hi' =>
        obtain ⟨⟨rfl, ht⟩, -, rfl, rfl⟩ := hl1
        obtain rfl := en_inj ht
        have hii := hI i' (instrs_reg P _ _ _ _ hi i' (by simp))
        have hb := hG.1.1 i'
        rw [val_t, val_f] at h2
        simp [Cs, hii] at h2
        have h0 : ρ i' = 0 := by omega
        refine Inv.zb _ _ i' ρ _ hi (good_op hI hG hi (σ := ρ) ⟨h0, rfl⟩) h0 ?_
        have : w' = Ds n I ρ i' := by
          funext s
          by_cases hs : s = R n i'
          · subst hs; simp [Ds]; omega
          · rw [h1 s hs]; simp [Ds, hs]
        rw [this]
        simp only [cnt, add_zero, add_assoc]; exact .refl
  | zb A B i ρ _ hi hG h0 hu =>
    rcases gen_step (quiet_Ds n I ρ i) (Ds_o n I ρ i) (by simp [hd]) hu h with h | ⟨t', l1, r, w', hl1, hD, rfl, h1, h2⟩
    · exact Inv.zb A B i ρ v hi hG h0 h
    · cases hD <;> simp at hl1
      case z4 A' B' i' hi' =>
        obtain ⟨⟨rfl, ht⟩, -, rfl, rfl⟩ := hl1
        obtain rfl := en_inj ht
        have hii := hI i' (instrs_reg P _ _ _ _ hi i' (by simp))
        have : w' = Cs n I ρ := by
          funext s
          by_cases hs : s = R n i'
          · subst hs
            rw [val_t, val_f] at h2
            simp [Ds] at h2
            simp [Cs, hii, h0]; omega
          · rw [h1 s hs]; simp [Ds, hs]
        rw [this, ← add_l]
        exact Inv.run _ _ hG
  | fi ρ hy =>
    obtain ⟨l1, r, hD, hF, h1, -⟩ := quiet_step (quiet_Cs n I ρ) (Cs_o n I ρ) h
    exact absurd h1 (by simp [hd])

end HE
end CH

namespace CH
section HF
open Sp Out Prog
variable {ι : Type}

abbrev TR (n : ℕ) (P : Prog ι) (I : List ι) : (S ι → ℕ) → (S ι → ℕ) → Prop :=
  Relation.ReflTransGen (TS n P I)

lemma GR.lift {n : ℕ} {P : Prog ι} {I : List ι} {u v : S ι → ℕ} (h : GR (Kv n I) n u v) : TR n P I u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (Or.inl h)

lemma DR.go {n : ℕ} {P : Prog ι} {I : List ι} {l r : List (S ι)} (h : DR n P I l r) {u v : S ι → ℕ}
    (w : S ι → ℕ) (hu : u = cnt l + w) (hv : v = cnt r + w) : TR n P I u v := by
  subst hu hv; exact .single (Or.inr ⟨l, r, h, fires_add _ _ _⟩)

lemma gen_up {n : ℕ} {I : List ι} {i : ι} (hi : i ∈ I) (w : S ι → ℕ) :
    GR (Kv n I) n (dl (T n i false) + w) (dl (T n i true) + (2 ^ 2 ^ n) • dl (R n i) + w) :=
  gen_complete (Kv n I) n (Sum.inr i) (fun j hj q => Or.inl ⟨hj, q, rfl⟩) (Or.inr ⟨rfl, i, hi, rfl⟩) w

lemma Cs_split {n : ℕ} {I : List ι} {ρ : ι → ℕ} {i : ι} (hi : i ∈ I) (h : ρ i = 0) :
    Cs n I ρ = (2 ^ 2 ^ n) • dl (R n i) + Ds n I ρ i := by
  funext s
  by_cases hs : s = R n i
  · subst hs; simp [Cs, Ds, hi, h, dl]
  · simp [Ds, hs, dl]

/-- The second half of a zero test. -/
lemma zb_go {n : ℕ} {P : Prog ι} {I : List ι} (hI : ∀ i ∈ P.regs, i ∈ I) {A B : List (Prog ι)} {i : ι}
    {ρ : ι → ℕ} (hi : (A, Op.oz i, B) ∈ instrs P []) (h : ρ i = 0) :
    TR n P I (dl (T n i false) + (dl (o (rb i A B)) + Ds n I ρ i)) (dl (o (pt B)) + Cs n I ρ) := by
  have hii := hI i (instrs_reg P _ _ _ _ hi i (by simp))
  refine (GR.lift (gen_up hii _)).trans ((DR.z4 A B i hi).go (Cs n I ρ) ?_ ?_)
  · rw [Cs_split hii h]; simp only [cnt]; funext s; simp; ring
  · simp [cnt]

lemma ms_go {n : ℕ} {P : Prog ι} {I : List ι} (hI : ∀ i ∈ P.regs, i ∈ I) {A B : List (Prog ι)} {op : Op ι}
    {ρ σ : ι → ℕ} (hr : OKr n I ρ) (hi : (A, op, B) ∈ instrs P []) (ho : opx (2 ^ 2 ^ n) op ρ σ) :
    TR n P I (dl (o (pt A)) + Cs n I ρ) (dl (o (pt B)) + Cs n I σ) := by
  cases op with
  | oi i =>
    obtain ⟨h1, rfl⟩ := ho
    have hii := hI i (instrs_reg P _ _ _ _ hi i (by simp))
    refine .single (Or.inr ⟨_, _, DR.inc A B i hi, ?_⟩)
    intro s
    rcases s with _ | _ | ⟨j, k | k⟩ | (j | _ | _ | _ | _ | _ | _)
    all_goals simp [cnt, dl, Cs]
    all_goals try omega
    · by_cases hk : j = n ∧ k = i
      · obtain ⟨rfl, rfl⟩ := hk
        simp [hii, up]; omega
      · by_cases hki : k = i
        · subst hki
          have : j ≠ n := by tauto
          simp [this]
        · simp [hki, up]
    · by_cases hk : j = i
      · subst hk; simp [up]; try omega
      · simp [hk, up]
  | od i =>
    obtain ⟨h1, rfl⟩ := ho
    have hii := hI i (instrs_reg P _ _ _ _ hi i (by simp))
    have hb := hr.1 i
    refine .single (Or.inr ⟨_, _, DR.dec A B i hi, ?_⟩)
    intro s
    rcases s with _ | _ | ⟨j, k | k⟩ | (j | _ | _ | _ | _ | _ | _)
    all_goals simp [cnt, dl, Cs]
    all_goals try omega
    · by_cases hk : j = n ∧ k = i
      · obtain ⟨rfl, rfl⟩ := hk
        simp [hii, up]; omega
      · by_cases hki : k = i
        · subst hki
          have : j ≠ n := by tauto
          simp [this]
        · simp [hki, up]
    · by_cases hk : j = i
      · subst hk; simp [up]; omega
      · simp [hk, up]
  | oz i =>
    obtain ⟨h1, rfl⟩ := ho
    have hii := hI i (instrs_reg P _ _ _ _ hi i (by simp))
    refine Relation.ReflTransGen.trans ?_ (zb_go hI hi h1)
    refine ((DR.z1 A B i hi).go (Cs n I σ) (by simp [cnt]) rfl).trans ?_
    refine Relation.ReflTransGen.trans (b := dl (T n i false) + (dl (o (ra i A B)) + Ds n I σ i)) ?_ ?_
    · have := (GR.lift (P := P) (GR.symm (gen_up (n := n) hii (dl (o (ra i A B)) + Ds n I σ i))))
      convert this using 1
      rw [Cs_split hii h1]; simp only [cnt]; funext s; simp; ring
    · exact (DR.z3 A B i hi).go (Ds n I σ i) (by simp [cnt, add_assoc]) (by simp [cnt, add_assoc])
  | on =>
    obtain rfl : σ = ρ := ho
    exact (DR.nop A B hi).go (Cs n I σ) (by simp [cnt]) (by simp [cnt])

lemma ini_go {n : ℕ} {P : Prog ι} {I : List ι} (hnd : I.Nodup) : ∀ (l pre : List ι), I = pre ++ l →
    TR n P I (dl (o (ini l)) + Bs n pre) (dl (o (pt [P])) + Cs n I (fun _ => 0)) := by
  intro l
  induction l with
  | nil =>
    intro pre h
    obtain rfl : I = pre := by simpa using h
    rw [Bs_all]
    exact DR.i3.go (Cs n I (fun _ => 0)) (by simp [cnt]) (by simp [cnt])
  | cons i l ih =>
    intro pre h
    refine Relation.ReflTransGen.trans ?_ (ih (pre ++ [i]) (by simp [h]))
    refine ((DR.i1 pre i l h).go (Bs n pre) (by simp [cnt]) rfl).trans ?_
    have := GR.lift (P := P) (gen_up (n := n) (I := I) (i := i) (by simp [h]) (dl (o (rin (i :: l))) + Bs n pre))
    refine Relation.ReflTransGen.trans (b := dl (T n i false) + (dl (o (rin (i :: l))) + Bs n pre)) ?_
      (this.trans ((DR.i2 pre i l h).go (Bs n (pre ++ [i])) ?_ (by simp [cnt])))
    · simp only [cnt, add_zero, add_assoc]; exact .refl
    · have hb : Bs n (pre ++ [i]) = (2 ^ 2 ^ n) • dl (R n i) + Bs n pre := by
        funext s
        have hni : i ∉ pre := by
          rw [h] at hnd
          have := List.nodup_append.1 hnd
          intro hm; exact this.2.2 i hm i (by simp) rfl
        by_cases hs : s = R n i
        · subst hs; simp [Bs, hni, dl]
        · rcases s with _ | _ | ⟨j, k | k⟩ | _ <;> simp [Bs, dl]
          simp at hs
          by_cases hk : k = i
          · subst hk
            have : j ≠ n := by tauto
            simp [this]
          · have hm : k ∈ pre ++ [i] ↔ k ∈ pre := by { simp [hk] }; split_ifs <;> simp_all
      rw [hb]; simp only [cnt]; funext s; simp; ring

lemma inv_go {n : ℕ} {P : Prog ι} {I : List ι} {y : ι} {x0 : ℕ} (hI : ∀ i ∈ P.regs, i ∈ I)
    (hnd : I.Nodup) (hc : ∀ ρ, OKr n I ρ → ∃ ρ', ex (2 ^ 2 ^ n) P ρ ρ')
    {u : S ι → ℕ} (hu : Inv n P I y x0 u) : ∃ v, TR n P I u v ∧ 0 < v (o fin) := by
  have start : ∀ ρ, OKr n I ρ → ∃ v, TR n P I (dl (o (pt [P])) + Cs n I ρ) v ∧ 0 < v (o fin) := by
    intro ρ hρ
    obtain ⟨ρ', h⟩ := hc ρ hρ
    have h1 := instrs_complete _ P [] ρ ρ' h
    have key : ∀ b, Relation.ReflTransGen (MS (2 ^ 2 ^ n) (instrs P [])) ([P], ρ) b →
        OKr n I b.2 ∧ TR n P I (dl (o (pt [P])) + Cs n I ρ) (dl (o (pt b.1)) + Cs n I b.2) := by
      intro b hb
      induction hb with
      | refl => exact ⟨hρ, .refl⟩
      | tail _ h ih =>
        obtain ⟨op, h2, h3⟩ := h
        exact ⟨okr_op hI ih.1 h2 h3, ih.2.trans (ms_go hI ih.1 h2 h3)⟩
    refine ⟨dl (o fin) + Cs n I ρ', (key _ h1).2.trans (DR.fi.go (Cs n I ρ') (by simp [cnt]) (by simp [cnt])), ?_⟩
    simp [dl]
  have run : ∀ A ρ, Good n P I A ρ → ∃ v, TR n P I (dl (o (pt A)) + Cs n I ρ) v ∧ 0 < v (o fin) := by
    intro A ρ hG
    obtain ⟨v, h1, h2⟩ := start ρ hG.1
    refine ⟨v, Relation.ReflTransGen.trans ?_ h1, h2⟩
    rcases hG.2.1 with rfl | ⟨A', op, h⟩
    · exact .refl
    · exact (DR.ab A' A op h).go (Cs n I ρ) (by simp [cnt]) (by simp [cnt])
  have init : ∀ pre l, I = pre ++ l → ∃ v, TR n P I (dl (o (ini l)) + Bs n pre) v ∧ 0 < v (o fin) := by
    intro pre l h
    obtain ⟨v, h1, h2⟩ := start _ (okr_zero n I)
    exact ⟨v, (ini_go hnd l pre h).trans h1, h2⟩
  cases hu with
  | ini pre l hl => exact init pre l hl
  | inz pre i l _ hl hu =>
    obtain ⟨v, h1, h2⟩ := init pre (i :: l) hl
    -- go back to the start of the call, then on
    obtain ⟨v, h1, h2⟩ := init (pre ++ [i]) l (by simp [hl])
    refine ⟨v, (GR.lift hu.symm).trans (Relation.ReflTransGen.trans ?_ h1), h2⟩
    have := GR.lift (P := P) (gen_up (n := n) (I := I) (i := i) (by simp [hl]) (dl (o (rin (i :: l))) + Bs n pre))
    refine this.trans ((DR.i2 pre i l hl).go (Bs n (pre ++ [i])) ?_ (by simp [cnt]))
    have hb : Bs n (pre ++ [i]) = (2 ^ 2 ^ n) • dl (R n i) + Bs n pre := by
      funext s
      have hni : i ∉ pre := by
        rw [hl] at hnd
        have := List.nodup_append.1 hnd
        intro hm; exact this.2.2 i hm i (by simp) rfl
      by_cases hs : s = R n i
      · subst hs; simp [Bs, hni, dl]
      · rcases s with _ | _ | ⟨j, k | k⟩ | _ <;> simp [Bs, dl]
        simp at hs
        by_cases hk : k = i
        · subst hk
          have : j ≠ n := by tauto
          simp [this]
        · have hm : k ∈ pre ++ [i] ↔ k ∈ pre := by { simp [hk] }; split_ifs <;> simp_all
    rw [hb]; simp only [cnt]; funext s; simp; ring
  | run A ρ hG => exact run A ρ hG
  | za A B i ρ _ hi hG hu =>
    obtain ⟨v, h1, h2⟩ := start ρ hG.1
    refine ⟨v, (GR.lift hu.symm).trans (Relation.ReflTransGen.trans ?_ h1), h2⟩
    exact (DR.z2 A B i hi).go (Cs n I ρ) (by simp [cnt, add_assoc]) (by simp [cnt])
  | zb A B i ρ _ hi hG h0 hu =>
    obtain ⟨v, h1, h2⟩ := run B ρ hG
    exact ⟨v, (GR.lift hu.symm).trans ((zb_go hI hi h0).trans h1), h2⟩
  | fi ρ hy => exact ⟨_, .refl, by simp [dl]⟩

/-! The finite list of reactions -/

abbrev RL (ι : Type) := List (List (S ι) × List (S ι))

def symR (l : RL ι) : RL ι := l ++ l.map Prod.swap

def genL (n : ℕ) (I : List ι) : RL ι :=
  symR ((List.range n).flatMap (fun j => (List.finRange 4).flatMap (fun q => rules j (Sum.inl q)))
    ++ I.flatMap (fun i => rules n (Sum.inr i)))

def iniL (n : ℕ) : List ι → RL ι
  | [] => []
  | i :: l => ([o (ini (i :: l))], [T n i false, o (rin (i :: l))]) ::
      ([T n i true, o (rin (i :: l))], [o (ini l)]) :: iniL n l

def insL (n : ℕ) (P : Prog ι) : Ins3 ι → RL ι
  | (A, .oi i, B) => [([o (pt A), R n i], [o (pt B), o (x i)]), ([o (pt B)], [o (pt [P])])]
  | (A, .od i, B) => [([o (pt A), o (x i)], [o (pt B), R n i]), ([o (pt B)], [o (pt [P])])]
  | (A, .on, B) => [([o (pt A)], [o (pt B)]), ([o (pt B)], [o (pt [P])])]
  | (A, .oz i, B) => [([o (pt A)], [T n i true, o (ra i A B)]), ([T n i true, o (ra i A B)], [o (pt [P])]),
      ([T n i false, o (ra i A B)], [T n i false, o (rb i A B)]), ([T n i true, o (rb i A B)], [o (pt B)]),
      ([o (pt B)], [o (pt [P])])]

def dirL (n : ℕ) (P : Prog ι) (I : List ι) : RL ι :=
  ([o (ini [])], [o (pt [P])]) :: ([o (pt [])], [o fin]) ::
    (iniL n I ++ (instrs P []).flatMap (insL n P))

lemma iniL_mem {n : ℕ} {P : Prog ι} {I : List ι} : ∀ l pre, I = pre ++ l → ∀ p ∈ iniL n l, DR n P I p.1 p.2 := by
  intro l
  induction l with
  | nil => intro pre h p hp; simp [iniL] at hp
  | cons i l ih =>
    intro pre h p hp
    simp only [iniL, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact DR.i1 pre i l h
    · exact DR.i2 pre i l h
    · exact ih (pre ++ [i]) (by simp [h]) p hp

lemma iniL_mem' {n : ℕ} : ∀ (pre : List ι) (i : ι) (l : List ι),
    ([o (ini (i :: l))], [T n i false, o (rin (i :: l))]) ∈ iniL n (pre ++ i :: l) ∧
    ([T n i true, o (rin (i :: l))], [o (ini l)]) ∈ iniL n (pre ++ i :: l) := by
  intro pre i l
  induction pre with
  | nil => simp [iniL]
  | cons a pre ih => simp only [List.cons_append, iniL, List.mem_cons]; tauto

lemma dirL_mem {n : ℕ} {P : Prog ι} {I : List ι} (l r : List (S ι)) :
    (l, r) ∈ dirL n P I ↔ DR n P I l r := by
  constructor
  · intro h
    simp only [dirL, List.mem_cons, List.mem_append, List.mem_flatMap] at h
    rcases h with h | h | h | ⟨⟨A, op, B⟩, h1, h2⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact DR.i3
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact DR.fi
    · exact iniL_mem I [] rfl _ h
    · cases op <;> simp only [insL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact DR.inc _ _ _ h1
        · exact DR.ab _ _ _ h1
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact DR.dec _ _ _ h1
        · exact DR.ab _ _ _ h1
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact DR.z1 _ _ _ h1
        · exact DR.z2 _ _ _ h1
        · exact DR.z3 _ _ _ h1
        · exact DR.z4 _ _ _ h1
        · exact DR.ab _ _ _ h1
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact DR.nop _ _ h1
        · exact DR.ab _ _ _ h1
  · intro h
    simp only [dirL, List.mem_cons, List.mem_append, List.mem_flatMap]
    cases h
    case i1 pre i l hl => subst hl; exact Or.inr (Or.inr (Or.inl (iniL_mem' _ _ _).1))
    case i2 pre i l hl => subst hl; exact Or.inr (Or.inr (Or.inl (iniL_mem' _ _ _).2))
    case i3 => exact Or.inl rfl
    case fi => exact Or.inr (Or.inl rfl)
    case ab A B op h => exact Or.inr (Or.inr (Or.inr ⟨_, h, by cases op <;> simp [insL]⟩))
    all_goals exact Or.inr (Or.inr (Or.inr ⟨_, by assumption, by simp [insL]⟩))

lemma TS_iff {n : ℕ} {P : Prog ι} {I : List ι} {u v : S ι → ℕ} :
    TS n P I u v ↔ ∃ p ∈ genL n I ++ dirL n P I, Fires p.1 p.2 u v := by
  have hg : ∀ p : List (S ι) × List (S ι), (∃ j ≤ n, ∃ k, Kv n I j k ∧ p ∈ rules j k) ↔
      p ∈ (List.range n).flatMap (fun j => (List.finRange 4).flatMap (fun q => rules j (Sum.inl q)))
    ++ I.flatMap (fun i => rules n (Sum.inr i)) := by
    intro p
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj, k, ⟨h1, q, rfl⟩ | ⟨rfl, i, hi, rfl⟩, h⟩
      · exact Or.inl ⟨j, h1, q, h⟩
      · exact Or.inr ⟨i, hi, h⟩
    · rintro (⟨j, h1, q, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨j, h1.le, _, Or.inl ⟨h1, q, rfl⟩, h⟩
      · exact ⟨n, le_rfl, _, Or.inr ⟨rfl, i, hi, rfl⟩, h⟩
  constructor
  · rintro (⟨j, hj, k, hk, p, hp, hF⟩ | ⟨l, r, hD, hF⟩)
    · have := (hg p).1 ⟨j, hj, k, hk, hp⟩
      rcases hF with hF | hF
      · exact ⟨p, List.mem_append_left _ (List.mem_append_left _ this), hF⟩
      · exact ⟨p.swap, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem this)), hF⟩
    · exact ⟨(l, r), List.mem_append_right _ ((dirL_mem l r).2 hD), hF⟩
  · rintro ⟨p, hp, hF⟩
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨j, hj, k, hk, h⟩ := (hg p).2 hp
        exact Or.inl ⟨j, hj, k, hk, p, h, Or.inl hF⟩
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        obtain ⟨j, hj, k, hk, h⟩ := (hg p').2 hp'
        exact Or.inl ⟨j, hj, k, hk, p', h, Or.inr hF⟩
    · exact Or.inr ⟨p.1, p.2, (dirL_mem _ _).1 hp, hF⟩

lemma rules_len (j : ℕ) (k : Fin 4 ⊕ ι) : (rules (β := Out ι) j k).length ≤ 10 := by
  cases j <;> simp [rules]

lemma flatMap_len {α β : Type} (l : List α) (f : α → List β) (c : ℕ) (h : ∀ a, (f a).length ≤ c) :
    (l.flatMap f).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := h a; nlinarith

lemma genL_len (n : ℕ) (I : List ι) : (genL n I).length ≤ 80 * n + 20 * I.length := by
  have h1 := flatMap_len (List.range n) (fun j => (List.finRange 4).flatMap (fun q => rules (ι := ι) (β := Out ι) j (Sum.inl q)))
    40 (fun j => (flatMap_len _ _ 10 (fun q => rules_len _ _)).trans (by simp))
  have h2 := flatMap_len I (fun i => rules (β := Out ι) n (Sum.inr i)) 10 (fun q => rules_len _ _)
  simp only [List.length_range] at h1
  simp only [genL, symR, List.length_append, List.length_map]
  omega

lemma dirL_len (n : ℕ) (P : Prog ι) (I : List ι) : (dirL n P I).length ≤ 2 + 2 * I.length + 10 * P.size := by
  have h1 : (iniL n I).length = 2 * I.length := by
    induction I with
    | nil => rfl
    | cons i l ih => simp [iniL, ih]; ring
  have h2 := flatMap_len (instrs P []) (insL n P) 5 (by rintro ⟨A, op | op | op | _, B⟩ <;> simp [insL])
  have h3 := instrs_len P []
  simp only [dirL, List.length_cons, List.length_append]
  omega

lemma small {n : ℕ} {P : Prog ι} {I : List ι} : ∀ p ∈ genL n I ++ dirL n P I, p.1.length ≤ 3 ∧ p.2.length ≤ 3 := by
  have hr : ∀ j k, ∀ p ∈ rules (ι := ι) (β := Out ι) j k, p.1.length ≤ 3 ∧ p.2.length ≤ 3 := by
    intro j k p hp
    cases j with
    | zero => simp [rules] at hp; subst hp; simp [base]
    | succ j =>
      rcases rules_succ.1 hp with ⟨q, t, rfl⟩ | rfl | rfl <;> simp [call, mvr, lpr]
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · simp only [genL, symR, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with (⟨j, -, q, -, h⟩ | ⟨i, -, h⟩) | ⟨p, (⟨j, -, q, -, h⟩ | ⟨i, -, h⟩), rfl⟩
    · exact hr _ _ _ h
    · exact hr _ _ _ h
    · exact (hr _ _ _ h).symm
    · exact (hr _ _ _ h).symm
  · have := (dirL_mem p.1 p.2).1 hp
    generalize p.1 = l at this ⊢
    generalize p.2 = r at this ⊢
    cases this <;> simp

end HF
end CH

namespace CH
section HG
open OMA.S_counting_molecules_halting_versus_stable
open scoped BigOperators

section Transfer
variable {α : Type} (Z : Finset α) (L : List (List α × List α)) (a Y : Z)

noncomputable def net : CRN Z.card where
  reactions := L.map (fun p => ⟨fun i => cnt p.1 (Z.equivFin.symm i : α), fun i => cnt p.2 (Z.equivFin.symm i : α)⟩)
  leader := Z.equivFin a
  Y := Z.equivFin Y

open Classical in
noncomputable def ext0 (c : Fin Z.card → ℕ) : α → ℕ := fun s => if h : s ∈ Z then c (Z.equivFin ⟨s, h⟩) else 0

lemma ext0_in (c : Fin Z.card → ℕ) (s : Z) : ext0 Z c s = c (Z.equivFin s) := by simp [ext0]
lemma ext0_out (c : Fin Z.card → ℕ) {s : α} (h : s ∉ Z) : ext0 Z c s = 0 := by simp [ext0, h]

def LS (u v : α → ℕ) : Prop := ∃ p ∈ L, Fires p.1 p.2 u v

variable {Z L a Y}

lemma step_to (hZ : ∀ p ∈ L, (∀ s ∈ p.1, s ∈ Z) ∧ ∀ s ∈ p.2, s ∈ Z) {c d : Fin Z.card → ℕ}
    (h : (net Z L a Y).Step c d) : LS L (ext0 Z c) (ext0 Z d) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hρ
  refine ⟨p, hp, fun s => ?_⟩
  by_cases hs : s ∈ Z
  · have e1 := h1 (Z.equivFin ⟨s, hs⟩)
    have e2 := congrFun h2 (Z.equivFin ⟨s, hs⟩)
    simp only [Pi.add_apply, Pi.sub_apply, Equiv.symm_apply_apply] at e1 e2
    have h3 := ext0_in Z c ⟨s, hs⟩
    have h4 := ext0_in Z d ⟨s, hs⟩
    simp only at h3 h4
    rw [h3, h4]; omega
  · rw [ext0_out Z c hs, ext0_out Z d hs, cnt_not_mem (fun h => hs ((hZ p hp).1 s h)),
      cnt_not_mem (fun h => hs ((hZ p hp).2 s h))]
    simp

lemma step_from (hZ : ∀ p ∈ L, (∀ s ∈ p.1, s ∈ Z) ∧ ∀ s ∈ p.2, s ∈ Z) {c : Fin Z.card → ℕ} {v : α → ℕ}
    (h : LS L (ext0 Z c) v) : ∃ d, v = ext0 Z d ∧ (net Z L a Y).Step c d := by
  obtain ⟨p, hp, hF⟩ := h
  refine ⟨fun i => v (Z.equivFin.symm i : α), ?_, _, List.mem_map_of_mem hp, ?_, ?_⟩
  · funext s
    by_cases hs : s ∈ Z
    · have := ext0_in Z (fun i => v (Z.equivFin.symm i : α)) ⟨s, hs⟩
      simp only [Equiv.symm_apply_apply] at this
      exact this.symm
    · have := (hF s).2
      rw [ext0_out Z c hs, cnt_not_mem (fun h => hs ((hZ p hp).1 s h)),
        cnt_not_mem (fun h => hs ((hZ p hp).2 s h))] at this
      rw [ext0_out Z _ hs]; omega
  · intro i
    have := (hF (Z.equivFin.symm i : α)).1
    rw [ext0_in] at this; simpa using this
  · funext i
    have := hF (Z.equivFin.symm i : α)
    rw [ext0_in] at this
    simp only [Pi.add_apply, Pi.sub_apply, Equiv.apply_symm_apply] at this ⊢
    omega

lemma reach_to (hZ : ∀ p ∈ L, (∀ s ∈ p.1, s ∈ Z) ∧ ∀ s ∈ p.2, s ∈ Z) {c d : Fin Z.card → ℕ}
    (h : (net Z L a Y).Reach c d) : Relation.ReflTransGen (LS L) (ext0 Z c) (ext0 Z d) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (step_to hZ h)

lemma reach_from (hZ : ∀ p ∈ L, (∀ s ∈ p.1, s ∈ Z) ∧ ∀ s ∈ p.2, s ∈ Z) {c : Fin Z.card → ℕ} {v : α → ℕ}
    (h : Relation.ReflTransGen (LS L) (ext0 Z c) v) : ∃ d, v = ext0 Z d ∧ (net Z L a Y).Reach c d := by
  induction h with
  | refl => exact ⟨c, rfl, .refl⟩
  | tail _ h ih =>
    obtain ⟨d, rfl, h1⟩ := ih
    obtain ⟨d', h2, h3⟩ := step_from (a := a) (Y := Y) hZ h
    exact ⟨d', h2, h1.tail h3⟩

lemma sum_cnt (l : List α) : ∑ i : Fin Z.card, cnt l (Z.equivFin.symm i : α) ≤ l.length := by
  induction l with
  | nil => simp [cnt]
  | cons b l ih =>
    simp only [cnt, Pi.add_apply, Finset.sum_add_distrib, List.length_cons]
    have : ∑ i : Fin Z.card, dl b (Z.equivFin.symm i : α) ≤ 1 := by
      by_cases hb : b ∈ Z
      · rw [Finset.sum_eq_single (Z.equivFin ⟨b, hb⟩)]
        · simp [dl]
        · intro i _ hi
          apply dl_ne
          intro h
          apply hi
          exact (Equiv.symm_apply_eq _).1 (Subtype.ext h)
        · simp
      · rw [Finset.sum_eq_zero]
        · omega
        · intro i _
          apply dl_ne
          rintro h
          exact hb (h ▸ (Z.equivFin.symm i).2)
    omega

end Transfer

theorem transfer {α : Type} (L : List (List α × List α)) (a Y F : α) (x : ℕ)
    (hsm : ∀ p ∈ L, p.1.length ≤ 3 ∧ p.2.length ≤ 3)
    (h1 : ∀ u, Relation.ReflTransGen (LS L) (dl a) u → 0 < u F → u Y = x ∧ ∀ v, ¬ LS L u v)
    (h2 : ∀ u, Relation.ReflTransGen (LS L) (dl a) u → ∃ v, Relation.ReflTransGen (LS L) u v ∧ 0 < v F) :
    ∃ (s : ℕ) (N : CRN s), N.Small ∧ N.HaltinglyGenerates x ∧ N.reactions.length = L.length := by
  classical
  let Z : Finset α := {a, Y, F} ∪ (L.flatMap (fun p => p.1 ++ p.2)).toFinset
  have ha : a ∈ Z := by simp [Z]
  have hY : Y ∈ Z := by simp [Z]
  have hF : F ∈ Z := by simp [Z]
  have hZ : ∀ p ∈ L, (∀ s ∈ p.1, s ∈ Z) ∧ ∀ s ∈ p.2, s ∈ Z := by
    intro p hp
    constructor <;> intro s hs <;>
      exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨p, hp, by simp [hs]⟩))
  let N := net Z L ⟨a, ha⟩ ⟨Y, hY⟩
  have hst : ext0 Z N.start = dl a := by
    funext s
    by_cases hs : s ∈ Z
    · have := ext0_in Z N.start ⟨s, hs⟩
      simp only at this
      rw [this]; simp [N, net, CRN.start, dl]
    · rw [ext0_out Z _ hs, dl_ne]; rintro rfl; exact hs ha
  have evF : ∀ c, ext0 Z c F = c (Z.equivFin ⟨F, hF⟩) := fun c => ext0_in Z c ⟨F, hF⟩
  have evY : ∀ c, ext0 Z c Y = c N.Y := fun c => ext0_in Z c ⟨Y, hY⟩
  have reach : ∀ c, N.Reach N.start c → Relation.ReflTransGen (LS L) (dl a) (ext0 Z c) := by
    intro c hc; rw [← hst]; exact reach_to hZ hc
  have go : ∀ c, N.Reach N.start c → ∃ d, N.Reach c d ∧ 0 < d (Z.equivFin ⟨F, hF⟩) := by
    intro c hc
    obtain ⟨v, h3, h4⟩ := h2 _ (reach c hc)
    obtain ⟨d, rfl, h5⟩ := reach_from (a := ⟨a, ha⟩) (Y := ⟨Y, hY⟩) hZ h3
    exact ⟨d, h5, by rw [evF] at h4; exact h4⟩
  have stop : ∀ c, N.Reach N.start c → 0 < c (Z.equivFin ⟨F, hF⟩) → c N.Y = x ∧ ∀ e, N.Reach c e → e = c := by
    intro c hc hp
    obtain ⟨h3, h4⟩ := h1 _ (reach c hc) (by rwa [evF])
    refine ⟨by rw [evY] at h3; exact h3, fun e he => ?_⟩
    rcases Relation.ReflTransGen.cases_head he with h | ⟨d, h, -⟩
    · exact h.symm
    · exact absurd (step_to hZ h) (h4 _)
  refine ⟨Z.card, N, ?_, ⟨?_, Z.equivFin ⟨F, hF⟩, ?_, go⟩, by simp [N, net]⟩
  · intro ρ hρ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hρ
    exact ⟨(sum_cnt p.1).trans (hsm p hp).1, (sum_cnt p.2).trans (hsm p hp).2⟩
  · intro c hc
    obtain ⟨d, h3, h4⟩ := go c hc
    obtain ⟨h5, h6⟩ := stop d (hc.trans h3) h4
    exact ⟨d, h3, fun e he => by rw [h6 e he]; exact h5⟩
  · intro c hc hp
    obtain ⟨h5, h6⟩ := stop c hc hp
    exact ⟨fun e he => by rw [h6 e he]; exact h5, fun e he => by rw [h6 e he]; exact hp⟩

/-! Cleaning the registers before the program -/
open Prog
variable {ι : Type}

def clean : List ι → Prog ι
  | [] => sk
  | i :: l => seq (rep (dec i)) (seq (zr i) (clean l))

lemma clean_size (l : List ι) : (clean l).size = 5 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [clean, Prog.size, ih]; ring

lemma clean_regs (l : List ι) : ∀ i ∈ (clean l).regs, i ∈ l := by
  induction l with
  | nil => simp [clean, regs]
  | cons j l ih => intro i hi; simp [clean, regs] at hi ⊢; rcases hi with h | h; exact Or.inl h; exact Or.inr (ih i h)

lemma rep_dec {M : ℕ} {i : ι} {ρ σ : ι → ℕ} (h : ex M (rep (dec i)) ρ σ) : ∀ j, j ≠ i → σ j = ρ j := by
  induction h with
  | refl => intro j _; rfl
  | tail _ h ih => intro j hj; rw [h.2, up_ne _ _ hj]; exact ih j hj

lemma rep_dec' (M : ℕ) (i : ι) : ∀ (k : ℕ) (ρ : ι → ℕ), ρ i = k → ex M (rep (dec i)) ρ (up ρ i 0) := by
  intro k
  induction k with
  | zero =>
    intro ρ h
    have : up ρ i 0 = ρ := by
      funext j; by_cases hj : j = i
      · subst hj; rw [up_same, h]
      · rw [up_ne _ _ hj]
    rw [this]; exact .refl
  | succ k ih =>
    intro ρ h
    have h1 := ih (up ρ i (ρ i - 1)) (by rw [up_same]; omega)
    have : up (up ρ i (ρ i - 1)) i 0 = up ρ i 0 := by funext j; simp only [up]; split <;> rfl
    rw [this] at h1
    exact Relation.ReflTransGen.head ⟨by omega, rfl⟩ h1

lemma clean_sound {M : ℕ} (l : List ι) : ∀ ρ σ, ex M (clean l) ρ σ → (∀ i ∈ l, σ i = 0) ∧ ∀ i ∉ l, σ i = ρ i := by
  induction l with
  | nil => intro ρ σ h; obtain rfl : σ = ρ := h; simp
  | cons i l ih =>
    rintro ρ σ ⟨a, h1, b, ⟨h2, rfl⟩, h3⟩
    obtain ⟨h4, h5⟩ := ih _ _ h3
    have h6 := rep_dec h1
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hl : j ∈ l
      · exact h4 j hl
      · rw [h5 j hl]
        rcases List.mem_cons.1 hj with rfl | hj
        · exact h2
        · exact absurd hj hl
    · simp only [List.mem_cons, not_or] at hj
      rw [h5 j hj.2, h6 j hj.1]

lemma clean_ex {M : ℕ} (l : List ι) : ∀ ρ, ∃ σ, ex M (clean l) ρ σ := by
  induction l with
  | nil => intro ρ; exact ⟨ρ, rfl⟩
  | cons i l ih =>
    intro ρ
    obtain ⟨σ, h⟩ := ih (up ρ i 0)
    exact ⟨σ, _, rep_dec' M i _ ρ rfl, _, ⟨up_same _ _ _, rfl⟩, h⟩

/-- Every regular program on counters bounded by `2 ^ 2 ^ n` that computes `x` from zero gives a halting network. -/
theorem compile (n : ℕ) (p : Prog ι) (y : ι) (x : ℕ)
    (hex : ∃ ρ', ex (2 ^ 2 ^ n) p (fun _ => 0) ρ') (hs : ∀ ρ', ex (2 ^ 2 ^ n) p (fun _ => 0) ρ' → ρ' y = x) :
    ∃ (s : ℕ) (N : CRN s), N.Small ∧ N.HaltinglyGenerates x ∧
      N.reactions.length ≤ 80 * n + 82 * p.size + 22 := by
  classical
  let I := p.regs.dedup
  let P := seq (clean I) p
  have hI : ∀ i ∈ P.regs, i ∈ I := by
    intro i hi
    simp only [P, regs, List.mem_append] at hi
    rcases hi with h | h
    · exact clean_regs _ i h
    · exact List.mem_dedup.2 h
  have hnd : I.Nodup := List.nodup_dedup _
  have hcl : ∀ ρ σ, OKr n I ρ → ex (2 ^ 2 ^ n) (clean I) ρ σ → σ = fun _ => 0 := by
    intro ρ σ hρ h
    obtain ⟨h1, h2⟩ := clean_sound _ _ _ h
    funext i
    by_cases hi : i ∈ I
    · exact h1 i hi
    · rw [h2 i hi, hρ.2 i hi]
  have hs' : ∀ ρ ρ', OKr n I ρ → ex (2 ^ 2 ^ n) P ρ ρ' → ρ' y = x := by
    rintro ρ ρ' hρ ⟨σ, h1, h2⟩
    rw [hcl ρ σ hρ h1] at h2; exact hs _ h2
  have hc' : ∀ ρ, OKr n I ρ → ∃ ρ', ex (2 ^ 2 ^ n) P ρ ρ' := by
    intro ρ hρ
    obtain ⟨σ, h1⟩ := clean_ex (M := 2 ^ 2 ^ n) I ρ
    obtain ⟨ρ', h2⟩ := hex
    exact ⟨ρ', σ, h1, by rw [hcl ρ σ hρ h1]; exact h2⟩
  let L := genL n I ++ dirL n P I
  have hTS : ∀ u v, LS L u v ↔ TS n P I u v := fun u v => TS_iff.symm
  have hR : ∀ u v, Relation.ReflTransGen (LS L) u v ↔ Relation.ReflTransGen (TS n P I) u v := by
    intro u v
    have : LS L = TS n P I := by funext u v; exact propext (hTS u v)
    rw [this]
  have hinv : ∀ u, Relation.ReflTransGen (LS L) (dl (Sp.o (Out.ini I))) u → Inv n P I y x u := by
    intro u hu
    rw [hR] at hu
    induction hu with
    | refl =>
      have := Inv.ini (n := n) (P := P) (I := I) (y := y) (x := x) [] I rfl
      have h0 : Bs n ([] : List ι) = 0 := by
        funext s; rcases s with _ | _ | ⟨j, k | k⟩ | _ <;> simp [Bs]
      rwa [h0, add_zero] at this
    | tail _ h ih => exact inv_step hI hnd hs' ih h
  obtain ⟨s, N, h1, h2, h3⟩ := transfer L (Sp.o (Out.ini I)) (Sp.o (Out.x y)) (Sp.o Out.fin) x small
    (by
      intro u hu hF
      have hi := hinv u hu
      have hno : ∀ {n : ℕ} {I : List ι} {i : ι} {t : Bool} {w v : S ι → ℕ}, Quiet n w →
          GR (Kv n I) n (dl (T n i t) + w) v → w (Sp.o Out.fin) = 0 → ¬ 0 < v (Sp.o Out.fin) := by
        intro n I i t w v h1 h2 h3
        rw [(exit h1 h2).1, h3]; omega
      cases hi with
      | ini pre l hl => simp [dl, Bs] at hF
      | inz pre i l _ hl hu =>
        exact absurd hF (hno (quiet_o (quiet_Bs n pre) _) hu (by simp [dl, Bs]))
      | run A ρ hG => simp [dl, Cs] at hF
      | za A B i ρ _ hi hG hu =>
        exact absurd hF (hno (quiet_o (quiet_Cs n I ρ) _) hu (by simp [dl, Cs]))
      | zb A B i ρ _ hi hG h0 hu =>
        exact absurd hF (hno (quiet_o (quiet_Ds n I ρ i) _) hu (by simp [dl, Ds, Cs]))
      | fi ρ hy =>
        refine ⟨by simp [dl, Cs, hy], fun v hv => ?_⟩
        obtain ⟨l1, r, hD, hF, h1, -⟩ := quiet_step (quiet_Cs n I ρ) (Cs_o n I ρ) ((hTS _ _).1 hv)
        exact absurd h1 (by simp [hd]))
    (by
      intro u hu
      obtain ⟨v, h1, h2⟩ := inv_go hI hnd hc' (hinv u hu)
      exact ⟨v, (hR _ _).2 h1, h2⟩)
  refine ⟨s, N, h1, h2, ?_⟩
  rw [h3]
  have e1 := genL_len n I
  have e2 := dirL_len n P I
  have e3 : I.length ≤ p.size := (List.dedup_sublist _).length_le.trans (regs_le p)
  have e4 : P.size = 5 * I.length + 1 + p.size + 1 := by simp [P, Prog.size, clean_size]
  simp only [L, List.length_append]
  omega

end HG
end CH

namespace CH
section HH
open Prog

/-- Registers of the search program: vectors and counters. Counter 0 is a scratch register. -/
inductive Rg (κ : Type) : Type
  | vec : ℕ → κ → Rg κ
  | ctr : ℕ → Rg κ
open Rg

variable {ι κ : Type} {M : ℕ}

lemma ex_seq {p q : Prog ι} {ρ σ : ι → ℕ} : ex M (seq p q) ρ σ ↔ ∃ τ, ex M p ρ τ ∧ ex M q τ σ := Iff.rfl
lemma ex_alt {p q : Prog ι} {ρ σ : ι → ℕ} : ex M (alt p q) ρ σ ↔ ex M p ρ σ ∨ ex M q ρ σ := Iff.rfl
lemma ex_inc {i : ι} {ρ σ : ι → ℕ} : ex M (inc i) ρ σ ↔ ρ i < M ∧ σ = up ρ i (ρ i + 1) := Iff.rfl
lemma ex_dec {i : ι} {ρ σ : ι → ℕ} : ex M (dec i) ρ σ ↔ 0 < ρ i ∧ σ = up ρ i (ρ i - 1) := Iff.rfl
lemma ex_zr {i : ι} {ρ σ : ι → ℕ} : ex M (zr i) ρ σ ↔ ρ i = 0 ∧ σ = ρ := Iff.rfl
lemma ex_sk {ρ σ : ι → ℕ} : ex M sk ρ σ ↔ σ = ρ := Iff.rfl
lemma ex_rep {p : Prog ι} {ρ σ : ι → ℕ} : ex M (rep p) ρ σ ↔ Relation.ReflTransGen (ex M p) ρ σ := Iff.rfl

lemma up_up (ρ : ι → ℕ) (i : ι) (a b : ℕ) : up (up ρ i a) i b = up ρ i b := by
  funext j; simp only [up]; split <;> rfl
lemma up_id (ρ : ι → ℕ) (i : ι) : up ρ i (ρ i) = ρ := by
  funext j; simp only [up]; split
  · next h => rw [h]
  · rfl
lemma up_id' {ρ : ι → ℕ} {i : ι} {a : ℕ} (h : ρ i = a) : up ρ i a = ρ := by rw [← h, up_id]

/-- A deterministic loop. -/
lemma loop_iff {p : Prog ι} {ρ σ : ι → ℕ} (f : ℕ → ι → ℕ) (m : ℕ) (h0 : f 0 = ρ)
    (h : ∀ k ≤ m, ∀ τ, ex M p (f k) τ ↔ k < m ∧ τ = f (k+1)) :
    ex M (rep p) ρ σ ↔ ∃ k ≤ m, σ = f k := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨0, Nat.zero_le _, h0.symm⟩
    | tail _ h1 ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨h2, rfl⟩ := (h k hk _).1 h1
      exact ⟨k+1, h2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    induction k with
    | zero => rw [h0]; exact .refl
    | succ k ih => exact (ih (by omega)).tail ((h k (by omega) _).2 ⟨by omega, rfl⟩)

def clr (r : ι) : Prog ι := seq (rep (dec r)) (zr r)
def mv1 (r a : ι) : Prog ι := seq (rep (seq (dec r) (inc a))) (zr r)
def mv2 (r a b : ι) : Prog ι := seq (rep (seq (dec r) (seq (inc a) (inc b)))) (zr r)
def fl (t : ι) : Prog ι := seq (inc t) (zr t)

lemma ex_fl {t : ι} {ρ σ : ι → ℕ} : ¬ ex M (fl t) ρ σ := by
  rintro ⟨τ, ⟨-, rfl⟩, h, -⟩; rw [up_same] at h; omega

lemma ex_clr {r : ι} {ρ σ : ι → ℕ} : ex M (clr r) ρ σ ↔ σ = up ρ r 0 := by
  simp only [clr, ex_seq, ex_zr]
  have key := fun τ => loop_iff (M := M) (p := dec r) (ρ := ρ) (σ := τ) (fun k => up ρ r (ρ r - k)) (ρ r)
    (by simp [up_id]) (by
      intro k hk τ
      rw [ex_dec, up_same, up_up]
      rw [show ρ r - k - 1 = ρ r - (k+1) by omega]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
  constructor
  · rintro ⟨τ, h1, h2, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (key _).1 h1
    rw [up_same] at h2; simp only [h2]
  · rintro rfl
    exact ⟨_, (key _).2 ⟨ρ r, le_rfl, by simp⟩, up_same _ _ _, rfl⟩

lemma ex_mv1 {r a : ι} (hra : r ≠ a) {ρ σ : ι → ℕ} (hb : ρ a + ρ r ≤ M) :
    ex M (mv1 r a) ρ σ ↔ σ = up (up ρ r 0) a (ρ a + ρ r) := by
  simp only [mv1, ex_seq, ex_zr]
  have key := fun τ => loop_iff (M := M) (p := seq (dec r) (inc a)) (ρ := ρ) (σ := τ)
    (fun k => up (up ρ r (ρ r - k)) a (ρ a + k)) (ρ r)
    (by simp [up_id]) (by
      intro k hk τ
      have e1 : up (up ρ r (ρ r - k)) a (ρ a + k) r = ρ r - k := by rw [up_ne _ _ hra, up_same]
      have e2 : ∀ x, up (up (up ρ r (ρ r - k)) a (ρ a + k)) r x a = ρ a + k := by
        intro x; rw [up_ne _ _ hra.symm, up_same]
      simp only [ex_seq, ex_dec, ex_inc, e1]
      have e3 : up (up (up (up ρ r (ρ r - k)) a (ρ a + k)) r (ρ r - k - 1)) a (ρ a + k + 1) =
          up (up ρ r (ρ r - (k+1))) a (ρ a + (k+1)) := by
        funext j; simp only [up]; split_ifs <;> omega
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, h2, rfl⟩
        rw [e2] at h2 ⊢; exact ⟨by omega, e3⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨_, ⟨by omega, rfl⟩, by rw [e2]; omega, by rw [e2, e3]⟩)
  constructor
  · rintro ⟨τ, h1, h2, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (key _).1 h1
    rw [up_ne _ _ hra, up_same] at h2
    have : k = ρ r := by omega
    subst this; simp
  · rintro rfl
    exact ⟨_, (key _).2 ⟨ρ r, le_rfl, by simp⟩, by rw [up_ne _ _ hra, up_same], rfl⟩

lemma ex_mv2 {r a b : ι} (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) {ρ σ : ι → ℕ} (hb : ρ a + ρ r ≤ M)
    (hb' : ρ b + ρ r ≤ M) :
    ex M (mv2 r a b) ρ σ ↔ σ = up (up (up ρ r 0) a (ρ a + ρ r)) b (ρ b + ρ r) := by
  simp only [mv2, ex_seq, ex_zr]
  have key := fun τ => loop_iff (M := M) (p := seq (dec r) (seq (inc a) (inc b))) (ρ := ρ) (σ := τ)
    (fun k => up (up (up ρ r (ρ r - k)) a (ρ a + k)) b (ρ b + k)) (ρ r)
    (by simp [up_id]) (by
      intro k hk τ
      have e1 : up (up (up ρ r (ρ r - k)) a (ρ a + k)) b (ρ b + k) r = ρ r - k := by
        rw [up_ne _ _ hrb, up_ne _ _ hra, up_same]
      have e2 : ∀ x, up (up (up (up ρ r (ρ r - k)) a (ρ a + k)) b (ρ b + k)) r x a = ρ a + k := by
        intro x; rw [up_ne _ _ hra.symm, up_ne _ _ hab, up_same]
      have e2' : ∀ x y, up (up (up (up (up ρ r (ρ r - k)) a (ρ a + k)) b (ρ b + k)) r x) a y b = ρ b + k := by
        intro x y; rw [up_ne _ _ hab.symm, up_ne _ _ hrb.symm, up_same]
      simp only [ex_seq, ex_dec, ex_inc, e1]
      have e3 : up (up (up (up (up (up ρ r (ρ r - k)) a (ρ a + k)) b (ρ b + k)) r (ρ r - k - 1)) a (ρ a + k + 1))
          b (ρ b + k + 1) = up (up (up ρ r (ρ r - (k+1))) a (ρ a + (k+1))) b (ρ b + (k+1)) := by
        funext j; simp only [up]; split_ifs <;> omega
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3, rfl⟩
        rw [e2] at h2 h3 ⊢; rw [e2'] at h3 ⊢; exact ⟨by omega, e3⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨_, ⟨by omega, rfl⟩, _, ⟨by rw [e2]; omega, rfl⟩, by rw [e2, e2']; omega, by rw [e2, e2', e3]⟩)
  constructor
  · rintro ⟨τ, h1, h2, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (key _).1 h1
    rw [up_ne _ _ hrb, up_ne _ _ hra, up_same] at h2
    have : k = ρ r := by omega
    subst this; simp
  · rintro rfl
    exact ⟨_, (key _).2 ⟨ρ r, le_rfl, by simp⟩, by rw [up_ne _ _ hrb, up_ne _ _ hra, up_same], rfl⟩

/-- Copy `r` to `a` using the scratch register `t`. -/
def cp1 (t r a : ι) : Prog ι := seq (clr a) (seq (mv2 r a t) (mv1 t r))
/-- Test `r = a`. -/
def eq1 (t r a : ι) : Prog ι := seq (rep (seq (dec r) (seq (dec a) (inc t)))) (seq (zr r) (seq (zr a) (mv2 t r a)))

lemma ex_cp1 {t r a : ι} (hra : r ≠ a) (hrt : r ≠ t) (hat : a ≠ t) {ρ σ : ι → ℕ} (h0 : ρ t = 0) (hb : ρ r ≤ M) :
    ex M (cp1 t r a) ρ σ ↔ σ = up ρ a (ρ r) := by
  simp only [cp1, ex_seq, ex_clr]
  have h2 := fun τ => ex_mv2 (M := M) hra hrt hat (ρ := up ρ a 0) (σ := τ)
    (by rw [up_same, up_ne _ _ hra]; omega) (by rw [up_ne _ _ hat.symm, up_ne _ _ hra]; omega)
  have e1 : up (up (up (up ρ a 0) r 0) a (up ρ a 0 a + up ρ a 0 r)) t (up ρ a 0 t + up ρ a 0 r) =
      up (up (up ρ r 0) a (ρ r)) t (ρ r) := by
    rw [up_same, up_ne _ _ hat.symm, up_ne _ _ hra, h0]
    funext j; simp only [up]; split_ifs <;> omega
  rw [e1] at h2
  have h3 := fun τ => ex_mv1 (M := M) hrt.symm (ρ := up (up (up ρ r 0) a (ρ r)) t (ρ r)) (σ := τ)
    (by rw [up_same, up_ne _ _ hrt, up_ne _ _ hra, up_same]; omega)
  have e2 : up (up (up (up (up ρ r 0) a (ρ r)) t (ρ r)) t 0) r (up (up (up ρ r 0) a (ρ r)) t (ρ r) r +
      up (up (up ρ r 0) a (ρ r)) t (ρ r) t) = up ρ a (ρ r) := by
    rw [up_same, up_ne _ _ hrt, up_ne _ _ hra, up_same]
    funext j; simp only [up]; split_ifs with a1 a2 a3 a4 <;> subst_vars <;> first | omega | rfl | simp_all
  rw [e2] at h3
  constructor
  · rintro ⟨_, rfl, τ, h4, h5⟩
    rw [h2] at h4; subst h4; exact (h3 _).1 h5
  · rintro rfl
    exact ⟨_, rfl, _, (h2 _).2 rfl, (h3 _).2 rfl⟩

lemma ex_eq1 {t r a : ι} (hra : r ≠ a) (hrt : r ≠ t) (hat : a ≠ t) {ρ σ : ι → ℕ} (h0 : ρ t = 0) (hb : ρ r ≤ M)
    (hb' : ρ a ≤ M) : ex M (eq1 t r a) ρ σ ↔ ρ r = ρ a ∧ σ = ρ := by
  simp only [eq1, ex_seq, ex_zr]
  have key := fun τ => loop_iff (M := M) (p := seq (dec r) (seq (dec a) (inc t))) (ρ := ρ) (σ := τ)
    (fun k => up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k) (min (ρ r) (ρ a))
    (by simp [up_id, up_id' h0]) (by
      intro k hk τ
      have e1 : up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k r = ρ r - k := by
        rw [up_ne _ _ hrt, up_ne _ _ hra, up_same]
      have e2 : ∀ x, up (up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k) r x a = ρ a - k := by
        intro x; rw [up_ne _ _ hra.symm, up_ne _ _ hat, up_same]
      have e2' : ∀ x y, up (up (up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k) r x) a y t = k := by
        intro x y; rw [up_ne _ _ hat.symm, up_ne _ _ hrt.symm, up_same]
      simp only [ex_seq, ex_dec, ex_inc, e1]
      have e3 : up (up (up (up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k) r (ρ r - k - 1)) a (ρ a - k - 1))
          t (k + 1) = up (up (up ρ r (ρ r - (k+1))) a (ρ a - (k+1))) t (k+1) := by
        funext j; simp only [up]; split_ifs <;> omega
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3, rfl⟩
        rw [e2] at h2 h3 ⊢; rw [e2'] at h3 ⊢; exact ⟨by omega, e3⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨_, ⟨by omega, rfl⟩, _, ⟨by rw [e2]; omega, rfl⟩, by rw [e2, e2']; omega, by rw [e2, e2', e3]⟩)
  have e4 : ∀ k, up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k r = ρ r - k := by
    intro k; rw [up_ne _ _ hrt, up_ne _ _ hra, up_same]
  have e5 : ∀ k, up (up (up ρ r (ρ r - k)) a (ρ a - k)) t k a = ρ a - k := by
    intro k; rw [up_ne _ _ hat, up_same]
  have fin : ∀ τ, ρ r = ρ a → (ex M (mv2 t r a) (up (up (up ρ r (ρ r - ρ r)) a (ρ a - ρ r)) t (ρ r)) τ ↔ τ = ρ) := by
    intro τ h
    rw [ex_mv2 hrt.symm hat.symm hra (by rw [e4, up_same]; omega) (by rw [e5, up_same]; omega), e4, e5, up_same]
    have : up (up (up (up (up (up ρ r (ρ r - ρ r)) a (ρ a - ρ r)) t (ρ r)) t 0) r (ρ r - ρ r + ρ r)) a
        (ρ a - ρ r + ρ r) = ρ := by
      funext j; simp only [up]; split_ifs <;> subst_vars <;> omega
    rw [this]
  constructor
  · rintro ⟨τ, h1, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, h4⟩
    obtain ⟨k, hk, rfl⟩ := (key _).1 h1
    rw [e4] at h2
    rw [e5] at h3
    obtain rfl : k = ρ r := by omega
    have h5 : ρ r = ρ a := by omega
    exact ⟨h5, (fin _ h5).1 h4⟩
  · rintro ⟨h5, rfl⟩
    exact ⟨_, (key _).2 ⟨σ r, by omega, rfl⟩, _, ⟨by rw [e4]; omega, rfl⟩, _, ⟨by rw [e5]; omega, rfl⟩, (fin _ h5).2 rfl⟩

/-! Vectors -/

def getV (ρ : Rg κ → ℕ) (a : ℕ) : κ → ℕ := fun i => ρ (vec a i)
def setV (ρ : Rg κ → ℕ) (b : ℕ) (f : κ → ℕ) : Rg κ → ℕ
  | vec a i => if a = b then f i else ρ (vec a i)
  | ctr c => ρ (ctr c)

@[simp] lemma getV_setV (ρ : Rg κ → ℕ) (a b : ℕ) (f : κ → ℕ) :
    getV (setV ρ b f) a = if a = b then f else getV ρ a := by
  funext i; simp only [getV, setV]; split <;> rfl
@[simp] lemma getV_up (ρ : Rg κ → ℕ) (a c x : ℕ) : getV (up ρ (ctr c) x) a = getV ρ a := by
  funext i; simp [getV, up]
@[simp] lemma setV_ctr (ρ : Rg κ → ℕ) (b c : ℕ) (f : κ → ℕ) : setV ρ b f (ctr c) = ρ (ctr c) := rfl
@[simp] lemma up_ctr (ρ : Rg κ → ℕ) (c c' x : ℕ) : up ρ (ctr c) x (ctr c') = if c' = c then x else ρ (ctr c') := by
  simp [up]
@[simp] lemma up_vec (ρ : Rg κ → ℕ) (c x a : ℕ) (i : κ) : up ρ (ctr c) x (vec a i) = ρ (vec a i) := by
  simp [up]
lemma setV_setV (ρ : Rg κ → ℕ) (b : ℕ) (f g : κ → ℕ) : setV (setV ρ b f) b g = setV ρ b g := by
  funext r; cases r with
  | vec a i => simp only [setV]; split <;> rfl
  | ctr c => rfl
lemma setV_get (ρ : Rg κ → ℕ) (b : ℕ) : setV ρ b (getV ρ b) = ρ := by
  funext r; cases r <;> simp [setV, getV]; rintro rfl; rfl
lemma up_vec_eq (ρ : Rg κ → ℕ) (a : ℕ) (i : κ) (x : ℕ) : up ρ (vec a i) x = setV ρ a (up (getV ρ a) i x) := by
  classical
  funext r; cases r with
  | vec b j =>
    by_cases h : b = a
    · subst h; simp [up, setV, getV]
    · simp [up, setV, h]
  | ctr c => simp [up, setV]
lemma up_setV (ρ : Rg κ → ℕ) (a c x : ℕ) (f : κ → ℕ) : up (setV ρ a f) (ctr c) x = setV (up ρ (ctr c) x) a f := by
  funext r; cases r <;> simp [up, setV]

/-- Bounded, scratch register empty, vectors supported in `I`. -/
structure Ok (M : ℕ) (I : List κ) (ρ : Rg κ → ℕ) : Prop where
  bd : ∀ r, ρ r ≤ M
  t0 : ρ (ctr 0) = 0
  sp : ∀ a, ∀ i ∉ I, ρ (vec a i) = 0

lemma Ok.up {I : List κ} {ρ : Rg κ → ℕ} (h : Ok M I ρ) {c x : ℕ} (hc : c ≠ 0) (hx : x ≤ M) : Ok M I (up ρ (ctr c) x) := by
  refine ⟨fun r => ?_, ?_, fun a i hi => ?_⟩
  · by_cases hr : r = ctr c
    · subst hr; rw [up_same]; exact hx
    · rw [up_ne _ _ hr]; exact h.bd r
  · rw [up_ne _ _ (by simpa using hc.symm)]; exact h.t0
  · rw [up_vec]; exact h.sp a i hi

lemma Ok.setV {I : List κ} {ρ : Rg κ → ℕ} (h : Ok M I ρ) {a : ℕ} {f : κ → ℕ} (hf : ∀ i, f i ≤ M)
    (hs : ∀ i ∉ I, f i = 0) : Ok M I (setV ρ a f) := by
  refine ⟨fun r => ?_, h.t0, fun b i hi => ?_⟩
  · cases r with
    | vec b i => simp only [CH.setV]; split; exacts [hf i, h.bd _]
    | ctr c => exact h.bd _
  · simp only [CH.setV]; split; exacts [hs i hi, h.sp b i hi]

def seqs : List (Prog ι) → Prog ι
  | [] => sk
  | p :: l => seq p (seqs l)

def cpV (a b : ℕ) (I : List κ) : Prog (Rg κ) := seqs (I.map fun i => cp1 (ctr 0) (vec a i) (vec b i))
def eqV (a b : ℕ) (I : List κ) : Prog (Rg κ) := seqs (I.map fun i => eq1 (ctr 0) (vec a i) (vec b i))
def clV (a : ℕ) (I : List κ) : Prog (Rg κ) := seqs (I.map fun i => clr (vec a i))

lemma ex_cpV {I J : List κ} {a b : ℕ} (hab : a ≠ b) : ∀ {ρ σ : Rg κ → ℕ}, Ok M I ρ → (∀ i ∈ J, i ∈ I) →
    (ex M (cpV a b J) ρ σ ↔ σ = setV ρ b (fun i => open Classical in if i ∈ J then ρ (vec a i) else ρ (vec b i))) := by
  classical
  induction J with
  | nil =>
    intro ρ σ _ _
    simp only [cpV, List.map_nil, seqs, ex_sk, List.not_mem_nil, if_false]
    rw [show (fun i => ρ (vec b i)) = getV ρ b from rfl, setV_get]
  | cons j J ih =>
    intro ρ σ hρ hJ
    have h1 : Ok M I (up ρ (vec b j) (ρ (vec a j))) := by
      rw [up_vec_eq]
      refine hρ.setV (fun i => ?_) (fun i hi => ?_)
      · simp only [up, getV]; split <;> exact hρ.bd _
      · simp only [up, getV]; split
        · next h => subst h; exact absurd (hJ i (by simp)) hi
        · exact hρ.sp _ _ hi
    simp only [cpV, List.map_cons, seqs, ex_seq]
    have h2 := fun τ => ex_cp1 (M := M) (t := ctr 0) (r := vec a j) (a := vec b j) (by simp [hab]) (by simp) (by simp)
      (σ := τ) hρ.t0 (hρ.bd _)
    simp only [h2, exists_eq_left]
    have h3 := ih (σ := σ) h1 (fun i hi => hJ i (by simp [hi]))
    rw [cpV] at h3
    rw [h3]
    have : setV (up ρ (vec b j) (ρ (vec a j))) b (fun i => if i ∈ J then up ρ (vec b j) (ρ (vec a j)) (vec a i)
        else up ρ (vec b j) (ρ (vec a j)) (vec b i)) =
        setV ρ b (fun i => if i ∈ j :: J then ρ (vec a i) else ρ (vec b i)) := by
      rw [up_vec_eq, setV_setV]
      congr 1
      funext i
      simp only [CH.setV, up, getV, if_neg hab, List.mem_cons]
      by_cases h4 : i ∈ J
      · simp [h4]
      · by_cases h5 : i = j
        · subst h5; simp [h4]
        · simp [h4, h5]
    rw [this]

lemma cpV_iff {I : List κ} {a b : ℕ} (hab : a ≠ b) {ρ σ : Rg κ → ℕ} (h : Ok M I ρ) :
    ex M (cpV a b I) ρ σ ↔ σ = setV ρ b (getV ρ a) := by
  classical
  rw [ex_cpV hab h (fun _ h => h)]
  have : (fun i => if i ∈ I then ρ (vec a i) else ρ (vec b i)) = getV ρ a := by
    funext i; split
    · rfl
    · next hi => rw [h.sp b i hi]; exact (h.sp a i hi).symm
  rw [this]

lemma eqV_iff {I : List κ} {a b : ℕ} (hab : a ≠ b) {ρ σ : Rg κ → ℕ} (h : Ok M I ρ) :
    ex M (eqV a b I) ρ σ ↔ getV ρ a = getV ρ b ∧ σ = ρ := by
  have key : ∀ J : List κ, ex M (eqV a b J) ρ σ ↔ (∀ i ∈ J, ρ (vec a i) = ρ (vec b i)) ∧ σ = ρ := by
    intro J
    induction J with
    | nil => simp [eqV, seqs, ex_sk]
    | cons j J ih =>
      simp only [eqV, List.map_cons, seqs, ex_seq]
      have h2 := fun τ => ex_eq1 (M := M) (t := ctr 0) (r := vec a j) (a := vec b j) (by simp [hab]) (by simp) (by simp)
        (σ := τ) h.t0 (h.bd _) (h.bd _)
      simp only [h2]
      rw [eqV] at ih
      constructor
      · rintro ⟨_, ⟨h3, rfl⟩, h4⟩
        obtain ⟨h5, h6⟩ := ih.1 h4
        exact ⟨by simpa [h3] using h5, h6⟩
      · rintro ⟨h3, h4⟩
        exact ⟨ρ, ⟨h3 j (by simp), rfl⟩, ih.2 ⟨fun i hi => h3 i (by simp [hi]), h4⟩⟩
  rw [key]
  refine and_congr_left fun _ => ⟨fun h1 => ?_, fun h1 i _ => congrFun h1 i⟩
  funext i
  by_cases hi : i ∈ I
  · exact h1 i hi
  · simp only [getV]; rw [h.sp a i hi, h.sp b i hi]

lemma clV_iff {I : List κ} {a : ℕ} {ρ σ : Rg κ → ℕ} (h : Ok M I ρ) :
    ex M (clV a I) ρ σ ↔ σ = setV ρ a (fun _ => 0) := by
  classical
  have key : ∀ (J : List κ) (ρ : Rg κ → ℕ), ex M (clV a J) ρ σ ↔ σ = setV ρ a (fun i => if i ∈ J then 0 else ρ (vec a i)) := by
    intro J
    induction J with
    | nil =>
      intro ρ
      simp only [clV, List.map_nil, seqs, ex_sk, List.not_mem_nil, if_false]
      rw [show (fun i => ρ (vec a i)) = getV ρ a from rfl, setV_get]
    | cons j J ih =>
      intro ρ
      simp only [clV, List.map_cons, seqs, ex_seq, ex_clr, exists_eq_left]
      have := ih (up ρ (vec a j) 0)
      rw [clV] at this
      rw [this, up_vec_eq, setV_setV]
      have : (fun i => if i ∈ J then 0 else CH.setV ρ a (up (getV ρ a) j 0) (vec a i)) =
          (fun i => if i ∈ j :: J then 0 else ρ (vec a i)) := by
        funext i
        simp only [CH.setV, up, getV, List.mem_cons, if_true]
        by_cases h4 : i ∈ J
        · simp [h4]
        · by_cases h5 : i = j
          · simp [h5]
          · simp [h4, h5]
      rw [this]
  rw [key]
  have : (fun i => if i ∈ I then 0 else ρ (vec a i)) = fun _ => 0 := by
    funext i; split
    · rfl
    · next hi => exact h.sp a i hi
  rw [this]

end HH
end CH

namespace CH
section HI
open Prog Rg
variable {κ : Type} {M : ℕ}

abbrev Ops (κ : Type) := List (Bool × κ)

/-- Run a list of unit increments (`true`) and decrements (`false`) on a vector. -/
def Run (M : ℕ) : Ops κ → (κ → ℕ) → (κ → ℕ) → Prop
  | [], u, v => v = u
  | (true, i) :: l, u, v => u i < M ∧ Run M l (up u i (u i + 1)) v
  | (false, i) :: l, u, v => 0 < u i ∧ Run M l (up u i (u i - 1)) v

def opP (a : ℕ) (o : Bool × κ) : Prog (Rg κ) := if o.1 then inc (vec a o.2) else dec (vec a o.2)
def act (a : ℕ) (l : Ops κ) : Prog (Rg κ) := seqs (l.map (opP a))
def rv (l : Ops κ) : Ops κ := (l.map fun o => (!o.1, o.2)).reverse

lemma act_iff (a : ℕ) (l : Ops κ) : ∀ {ρ σ : Rg κ → ℕ},
    ex M (act a l) ρ σ ↔ ∃ v, Run M l (getV ρ a) v ∧ σ = setV ρ a v := by
  induction l with
  | nil => intro ρ σ; simp [act, seqs, ex_sk, Run, setV_get]
  | cons o l ih =>
    intro ρ σ
    obtain ⟨b, i⟩ := o
    simp only [act, List.map_cons, seqs, ex_seq]
    rw [act] at ih
    cases b
    · simp only [opP, Bool.false_eq_true, if_false, ex_dec, Run]
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, h2⟩
        obtain ⟨v, h3, rfl⟩ := ih.1 h2
        rw [up_vec_eq] at h3 ⊢
        exact ⟨v, ⟨h1, by rw [getV_setV, if_pos rfl] at h3; exact h3⟩, setV_setV _ _ _ _⟩
      · rintro ⟨v, ⟨h1, h3⟩, rfl⟩
        exact ⟨_, ⟨h1, rfl⟩, ih.2 ⟨v, by rw [up_vec_eq, getV_setV, if_pos rfl]; exact h3, by rw [up_vec_eq, setV_setV]⟩⟩
    · simp only [opP, if_true, ex_inc, Run]
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, h2⟩
        obtain ⟨v, h3, rfl⟩ := ih.1 h2
        rw [up_vec_eq] at h3 ⊢
        exact ⟨v, ⟨h1, by rw [getV_setV, if_pos rfl] at h3; exact h3⟩, setV_setV _ _ _ _⟩
      · rintro ⟨v, ⟨h1, h3⟩, rfl⟩
        exact ⟨_, ⟨h1, rfl⟩, ih.2 ⟨v, by rw [up_vec_eq, getV_setV, if_pos rfl]; exact h3, by rw [up_vec_eq, setV_setV]⟩⟩

lemma run_det {l : Ops κ} : ∀ {u v w : κ → ℕ}, Run M l u v → Run M l u w → v = w := by
  induction l with
  | nil => intro u v w h1 h2; exact h1.trans h2.symm
  | cons o l ih =>
    obtain ⟨b, i⟩ := o
    cases b <;> exact fun h1 h2 => ih h1.2 h2.2

lemma run_append {l l' : Ops κ} : ∀ {u w : κ → ℕ}, Run M (l ++ l') u w ↔ ∃ v, Run M l u v ∧ Run M l' v w := by
  induction l with
  | nil => intro u w; simp [Run]
  | cons o l ih =>
    obtain ⟨b, i⟩ := o
    intro u w
    cases b <;> simp only [List.cons_append, Run, ih] <;> constructor
    · rintro ⟨h1, v, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨h1, v, h2, h3⟩
    · rintro ⟨h1, v, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨h1, v, h2, h3⟩

lemma run_bd {l : Ops κ} : ∀ {u v : κ → ℕ}, Run M l u v → (∀ i, u i ≤ M) → ∀ i, v i ≤ M := by
  induction l with
  | nil => rintro u v rfl h; exact h
  | cons o l ih =>
    obtain ⟨b, i⟩ := o
    intro u v h hu
    cases b
    · refine ih h.2 (fun j => ?_)
      simp only [up]; split; exacts [(Nat.sub_le _ _).trans (hu i), hu j]
    · refine ih h.2 (fun j => ?_)
      simp only [up]; split; exacts [h.1, hu j]

lemma run_sp {I : List κ} {l : Ops κ} : ∀ {u v : κ → ℕ}, Run M l u v → (∀ o ∈ l, o.2 ∈ I) → (∀ i ∉ I, u i = 0) →
    ∀ i ∉ I, v i = 0 := by
  induction l with
  | nil => rintro u v rfl _ h; exact h
  | cons o l ih =>
    obtain ⟨b, i⟩ := o
    intro u v h hl hu
    have hi : i ∈ I := hl (b, i) (by simp)
    cases b <;> refine ih h.2 (fun o ho => hl o (by simp [ho])) (fun j hj => ?_) <;>
      rw [up_ne _ _ (by rintro rfl; exact hj hi)] <;> exact hu j hj

lemma run_rv {l : Ops κ} : ∀ {u v : κ → ℕ}, Run M l u v → (∀ i, u i ≤ M) → Run M (rv l) v u := by
  induction l with
  | nil => rintro u v rfl _; rfl
  | cons o l ih =>
    obtain ⟨b, i⟩ := o
    intro u v h hu
    have e : rv ((b, i) :: l) = rv l ++ [(!b, i)] := by simp [rv]
    rw [e, run_append]
    cases b
    · refine ⟨_, ih h.2 (fun j => ?_), ?_, ?_⟩
      · simp only [up]; split; exacts [(Nat.sub_le _ _).trans (hu i), hu j]
      · rw [up_same]; have := h.1; have := hu i; omega
      · show u = _
        rw [up_same, up_up, up_id']; have := h.1; omega
    · refine ⟨_, ih h.2 (fun j => ?_), ?_, ?_⟩
      · simp only [up]; split; exacts [h.1, hu j]
      · rw [up_same]; omega
      · show u = _
        rw [up_same, up_up, up_id']; omega

lemma rv_rv (l : Ops κ) : rv (rv l) = l := by simp [rv, Function.comp_def]
lemma rv_mem {l : Ops κ} {o : Bool × κ} (h : o ∈ rv l) : ∃ o' ∈ l, o'.2 = o.2 := by
  simp only [rv, List.mem_reverse, List.mem_map] at h
  obtain ⟨o', h1, rfl⟩ := h; exact ⟨o', h1, rfl⟩

lemma run_rv_iff {l : Ops κ} {u v : κ → ℕ} (hu : ∀ i, u i ≤ M) (hv : ∀ i, v i ≤ M) :
    Run M (rv l) v u ↔ Run M l u v :=
  ⟨fun h => by have := run_rv h hv; rwa [rv_rv] at this, fun h => run_rv h hu⟩

/-- Certify that a list of operations cannot run; the vector is restored. -/
def und (a : ℕ) : Ops κ → Prog (Rg κ)
  | [] => fl (ctr 0)
  | (true, i) :: l => seq (inc (vec a i)) (seq (und a l) (dec (vec a i)))
  | (false, i) :: l => alt (zr (vec a i)) (seq (dec (vec a i)) (seq (und a l) (inc (vec a i))))

lemma und_iff (a : ℕ) (l : Ops κ) : ∀ {ρ σ : Rg κ → ℕ}, (∀ i, ρ (vec a i) + l.length ≤ M) →
    (ex M (und a l) ρ σ ↔ (¬ ∃ v, Run M l (getV ρ a) v) ∧ σ = ρ) := by
  induction l with
  | nil => intro ρ σ _; simp [und, ex_fl, Run]
  | cons o l ih =>
    obtain ⟨b, i⟩ := o
    intro ρ σ h
    simp only [List.length_cons] at h
    cases b
    · simp only [und, ex_alt, ex_seq, ex_zr, ex_dec, ex_inc, Run]
      have h1 : ∀ j, up ρ (vec a i) (ρ (vec a i) - 1) (vec a j) + l.length ≤ M := by
        intro j; simp only [up]; have := h i; have := h j; split <;> omega
      have e : getV (up ρ (vec a i) (ρ (vec a i) - 1)) a = up (getV ρ a) i (getV ρ a i - 1) := by
        rw [up_vec_eq]; simp [getV]
      constructor
      · rintro (⟨h2, rfl⟩ | ⟨_, ⟨h2, rfl⟩, τ, h3, h4, rfl⟩)
        · refine ⟨?_, rfl⟩
          rintro ⟨v, h3, -⟩; simp only [getV] at h3; omega
        · obtain ⟨h5, rfl⟩ := (ih h1).1 h3
          rw [e] at h5
          refine ⟨fun ⟨v, h6, h7⟩ => h5 ⟨v, h7⟩, ?_⟩
          rw [up_same, up_up, up_id']; omega
      · rintro ⟨h2, rfl⟩
        by_cases h3 : σ (vec a i) = 0
        · exact Or.inl ⟨h3, rfl⟩
        · refine Or.inr ⟨_, ⟨by omega, rfl⟩, _, (ih h1).2 ⟨?_, rfl⟩, ?_, ?_⟩
          · rw [e]; rintro ⟨v, h4⟩; exact h2 ⟨v, by simp only [getV]; omega, h4⟩
          · rw [up_same]; have := h i; omega
          · rw [up_same, up_up, up_id']; omega
    · simp only [und, ex_seq, ex_dec, ex_inc, Run]
      have h1 : ∀ j, up ρ (vec a i) (ρ (vec a i) + 1) (vec a j) + l.length ≤ M := by
        intro j; simp only [up]; have := h i; have := h j; split <;> omega
      have e : getV (up ρ (vec a i) (ρ (vec a i) + 1)) a = up (getV ρ a) i (getV ρ a i + 1) := by
        rw [up_vec_eq]; simp [getV]
      constructor
      · rintro ⟨_, ⟨h2, rfl⟩, τ, h3, h4, rfl⟩
        obtain ⟨h5, rfl⟩ := (ih h1).1 h3
        rw [e] at h5
        refine ⟨fun ⟨v, h6, h7⟩ => h5 ⟨v, h7⟩, ?_⟩
        rw [up_same, up_up, up_id']; omega
      · rintro ⟨h2, rfl⟩
        have h3 := h i
        refine ⟨_, ⟨by omega, rfl⟩, _, (ih h1).2 ⟨?_, rfl⟩, ?_, ?_⟩
        · rw [e]; rintro ⟨v, h4⟩; exact h2 ⟨v, by simp only [getV]; omega, h4⟩
        · rw [up_same]; omega
        · rw [up_same, up_up, up_id']; omega

/-! Moving a vector to an arbitrary larger one -/

def code (M : ℕ) : List κ → (κ → ℕ) → ℕ
  | [], _ => 0
  | i :: l, u => u i + (M + 1) * code M l u

lemma code_congr {l : List κ} {u v : κ → ℕ} (h : ∀ i ∈ l, u i = v i) : code M l u = code M l v := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [code]; rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

lemma code_inj {l : List κ} {u v : κ → ℕ} (hu : ∀ i ∈ l, u i ≤ M) (hv : ∀ i ∈ l, v i ≤ M)
    (h : code M l u = code M l v) : ∀ i ∈ l, u i = v i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [code] at h
    have h1 := hu i (by simp)
    have h2 := hv i (by simp)
    have h3 : code M l u = code M l v := by
      have e1 : (u i + (M + 1) * code M l u) / (M + 1) = code M l u := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
      have e2 : (v i + (M + 1) * code M l v) / (M + 1) = code M l v := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
      rw [← e1, ← e2, h]
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [h3] at h; omega
    · exact ih (fun j hj => hu j (by simp [hj])) (fun j hj => hv j (by simp [hj])) h3 j hj

def incs (r : Rg κ) : Prog (Rg κ) := rep (inc r)

lemma ex_incs {ι : Type} {r : ι} {ρ σ : ι → ℕ} (hb : ρ r ≤ M) :
    ex M (rep (inc r)) ρ σ ↔ ∃ x, ρ r ≤ x ∧ x ≤ M ∧ σ = up ρ r x := by
  rw [loop_iff (fun k => up ρ r (ρ r + k)) (M - ρ r) (by simp [up_id]) (by
    intro k hk τ
    rw [ex_inc, up_same, up_up, add_assoc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨_, by omega, by omega, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩; exact ⟨x - ρ r, by omega, by rw [Nat.add_sub_cancel' h1]⟩

def lx (a : ℕ) : List κ → Prog (Rg κ)
  | [] => fl (ctr 0)
  | i :: l => alt (seq (inc (vec a i)) (rep (inc (vec a i))))
      (seq (clr (vec a i)) (seq (rep (inc (vec a i))) (lx a l)))

lemma lx_iff (a : ℕ) (l : List κ) (hl : l.Nodup) : ∀ {ρ σ : Rg κ → ℕ}, (∀ i, ρ (vec a i) ≤ M) →
    (ex M (lx a l) ρ σ ↔ ∃ f, (∀ i, f i ≤ M) ∧ (∀ i ∉ l, f i = ρ (vec a i)) ∧
      code M l (getV ρ a) < code M l f ∧ σ = setV ρ a f) := by
  induction l with
  | nil => intro ρ σ _; simp [lx, ex_fl, code]
  | cons i l ih =>
    intro ρ σ hb
    obtain ⟨hil, hl⟩ := List.nodup_cons.1 hl
    simp only [lx, ex_alt, ex_seq, ex_clr, ex_inc]
    have hc : ∀ f x, code M l (up f i x) = code M l f := fun f x =>
      code_congr (fun j hj => up_ne _ _ (by rintro rfl; exact hil hj))
    constructor
    · rintro (⟨_, ⟨h1, rfl⟩, h2⟩ | ⟨_, rfl, τ, h2, h3⟩)
      · rw [ex_incs (by rw [up_same]; omega)] at h2
        obtain ⟨x, h3, h4, rfl⟩ := h2
        rw [up_same] at h3
        rw [up_up, up_vec_eq]
        refine ⟨_, fun j => ?_, fun j hj => ?_, ?_, rfl⟩
        · simp only [up]; split; exacts [h4, hb j]
        · rw [up_ne _ _ (by rintro rfl; simp at hj)]; rfl
        · simp only [code]; rw [hc, up_same]; simp only [getV]; omega
      · rw [ex_incs (by rw [up_same]; omega)] at h2
        obtain ⟨x, -, h4, rfl⟩ := h2
        rw [up_up, up_vec_eq] at h3
        have hb' : ∀ j, up (getV ρ a) i x j ≤ M := by
          intro j; simp only [up]; split; exacts [h4, hb j]
        obtain ⟨f, h5, h6, h7, rfl⟩ := (ih hl (by intro j; simp only [setV, if_true]; exact hb' j)).1 h3
        rw [getV_setV, if_pos rfl, hc] at h7
        rw [setV_setV]
        refine ⟨f, h5, fun j hj => ?_, ?_, rfl⟩
        · simp only [List.mem_cons, not_or] at hj
          rw [h6 j hj.2]; simp only [setV, if_true]; rw [up_ne _ _ hj.1]; rfl
        · simp only [code]
          have h8 : getV ρ a i ≤ M := hb i
          have : (M + 1) * (code M l (getV ρ a) + 1) ≤ (M + 1) * code M l f := Nat.mul_le_mul_left _ h7
          rw [mul_add] at this; omega
    · rintro ⟨f, h1, h2, h3, rfl⟩
      simp only [code] at h3
      by_cases h4 : code M l (getV ρ a) < code M l f
      · right
        refine ⟨_, rfl, up ρ (vec a i) (f i), (ex_incs (by rw [up_same]; omega)).2 ⟨f i, by rw [up_same]; omega, h1 i, by rw [up_up]⟩, ?_⟩
        rw [up_vec_eq]
        refine (ih hl (fun j => ?_)).2 ⟨f, h1, fun j hj => ?_, ?_, (setV_setV _ _ _ _).symm⟩
        · simp only [setV, if_true, up]; split; exacts [h1 i, hb j]
        · simp only [setV, if_true]
          by_cases hj' : j = i
          · subst hj'; rw [up_same]
          · rw [up_ne _ _ hj', h2 j (by simp [hj, hj'])]; rfl
        · rw [getV_setV, if_pos rfl, hc]; exact h4
      · left
        have h5 : code M l f ≤ code M l (getV ρ a) := by omega
        have h7 : getV ρ a i ≤ M := hb i
        have h6 : code M l f = code M l (getV ρ a) := by
          by_contra hne
          have : (M + 1) * (code M l f + 1) ≤ (M + 1) * code M l (getV ρ a) := Nat.mul_le_mul_left _ (by omega)
          have := h1 i
          rw [mul_add] at *; omega
        rw [h6] at h3
        have h8 := code_inj (fun j _ => h1 j) (fun j _ => hb j) h6
        have h9 : getV ρ a i = ρ (vec a i) := rfl
        have h10 := h1 i
        refine ⟨_, ⟨by omega, rfl⟩, (ex_incs (by rw [up_same]; omega)).2 ⟨f i, by rw [up_same]; omega, h1 i, ?_⟩⟩
        rw [up_up, up_vec_eq]
        congr 1; funext j
        by_cases hj' : j = i
        · subst hj'; rw [up_same]
        · rw [up_ne _ _ hj']
          by_cases hj : j ∈ l
          · exact h8 j hj
          · exact h2 j (by simp [hj, hj'])

/-! Dispatch on a counter, one step of the graph, and the walk certificate -/

def disp (r : Rg κ) : List (Prog (Rg κ)) → Prog (Rg κ)
  | [] => fl (ctr 0)
  | P :: l => seq (dec r) (alt (seq (zr r) P) (disp r l))

lemma disp_iff (r : Rg κ) (l : List (Prog (Rg κ))) : ∀ {ρ σ : Rg κ → ℕ},
    ex M (disp r l) ρ σ ↔ ∃ e P, l[e]? = some P ∧ ρ r = e + 1 ∧ ex M P (up ρ r 0) σ := by
  induction l with
  | nil => intro ρ σ; simp [disp, ex_fl]
  | cons P l ih =>
    intro ρ σ
    simp only [disp, ex_seq, ex_alt, ex_dec, ex_zr, ih]
    constructor
    · rintro ⟨_, ⟨h1, rfl⟩, ⟨_, ⟨h2, rfl⟩, h3⟩ | ⟨e, P', h2, h3, h4⟩⟩
      · rw [up_same] at h2
        exact ⟨0, P, by simp, by omega, by rwa [h2] at h3⟩
      · rw [up_same] at h3; rw [up_up] at h4
        exact ⟨e+1, P', by simpa using h2, by omega, h4⟩
    · rintro ⟨e, P', h2, h3, h4⟩
      refine ⟨_, ⟨by omega, rfl⟩, ?_⟩
      cases e with
      | zero =>
        left
        simp at h2; subst h2
        exact ⟨_, ⟨by rw [up_same]; omega, rfl⟩, by rw [h3]; exact h4⟩
      | succ e => exact Or.inr ⟨e, P', by simpa using h2, by rw [up_same]; omega, by rw [up_up]; exact h4⟩

def alts : List (Prog (Rg κ)) → Prog (Rg κ)
  | [] => fl (ctr 0)
  | p :: l => alt p (alts l)

lemma alts_iff {l : List (Prog (Rg κ))} {ρ σ : Rg κ → ℕ} : ex M (alts l) ρ σ ↔ ∃ p ∈ l, ex M p ρ σ := by
  induction l with
  | nil => simp [alts, ex_fl]
  | cons p l ih => simp [alts, ex_alt, ih]

/-- One step of the graph given by the list `E` of operation lists. -/
def Stp (M : ℕ) (E : List (Ops κ)) (u v : κ → ℕ) : Prop := ∃ l ∈ E, Run M l u v

def stp (a : ℕ) (E : List (Ops κ)) : Prog (Rg κ) := alts (E.map (act a))

lemma stp_iff {a : ℕ} {E : List (Ops κ)} {ρ σ : Rg κ → ℕ} :
    ex M (stp a E) ρ σ ↔ ∃ v, Stp M E (getV ρ a) v ∧ σ = setV ρ a v := by
  simp only [stp, alts_iff, List.mem_map, Stp]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    obtain ⟨v, h1, h2⟩ := (act_iff a l).1 h
    exact ⟨v, ⟨l, hl, h1⟩, h2⟩
  · rintro ⟨v, ⟨l, hl, h1⟩, h2⟩
    exact ⟨_, ⟨l, hl, rfl⟩, (act_iff a l).2 ⟨v, h1, h2⟩⟩

/-- Walks of exactly `n` steps. -/
def Wk (M : ℕ) (E : List (Ops κ)) (d : κ → ℕ) : ℕ → (κ → ℕ) → Prop
  | 0, v => v = d
  | n+1, v => ∃ u, Wk M E d n u ∧ Stp M E u v

lemma stp_ok {I : List κ} {E : List (Ops κ)} (hE : ∀ l ∈ E, ∀ o ∈ l, o.2 ∈ I) {u v : κ → ℕ} (h : Stp M E u v)
    (hu : (∀ i, u i ≤ M) ∧ ∀ i ∉ I, u i = 0) : (∀ i, v i ≤ M) ∧ ∀ i ∉ I, v i = 0 := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨run_bd h hu.1, run_sp h (hE l hl) hu.2⟩

lemma wk_ok {I : List κ} {E : List (Ops κ)} (hE : ∀ l ∈ E, ∀ o ∈ l, o.2 ∈ I) {d : κ → ℕ}
    (hd : (∀ i, d i ≤ M) ∧ ∀ i ∉ I, d i = 0) : ∀ {n : ℕ} {v : κ → ℕ}, Wk M E d n v →
    (∀ i, v i ≤ M) ∧ ∀ i ∉ I, v i = 0 := by
  intro n
  induction n with
  | zero => rintro v rfl; exact hd
  | succ n ih => rintro v ⟨u, h1, h2⟩; exact stp_ok hE h2 (ih h1)

/-- Certify that vector `a` is reached from vector 0 by a walk of `ctr 4` steps. -/
def inK (a : ℕ) (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (cpV 0 4 I) (seq (clr (ctr 5)) (seq (rep (seq (stp 4 E) (inc (ctr 5))))
    (seq (eq1 (ctr 0) (ctr 5) (ctr 4)) (eqV 4 a I))))

lemma inK_iff {a : ℕ} (ha : a ≠ 4) {I : List κ} {E : List (Ops κ)} (hE : ∀ l ∈ E, ∀ o ∈ l, o.2 ∈ I)
    {ρ σ : Rg κ → ℕ} (h : Ok M I ρ) :
    ex M (inK a I E) ρ σ ↔ Wk M E (getV ρ 0) (ρ (ctr 4)) (getV ρ a) ∧
      σ = setV (up ρ (ctr 5) (ρ (ctr 4))) 4 (getV ρ a) := by
  set d := getV ρ 0 with hd
  have hdo : (∀ i, d i ≤ M) ∧ ∀ i ∉ I, d i = 0 := ⟨fun i => h.bd _, fun i hi => h.sp 0 i hi⟩
  set F : ℕ → (κ → ℕ) → Rg κ → ℕ := fun n v => setV (up ρ (ctr 5) n) 4 v with hF
  have hFo : ∀ n v, n ≤ M → Wk M E d n v → Ok M I (F n v) := fun n v hn hv =>
    (h.up (by omega) hn).setV (wk_ok hE hdo hv).1 (wk_ok hE hdo hv).2
  have loop : ∀ τ, ex M (rep (seq (stp 4 E) (inc (ctr 5)))) (F 0 d) τ ↔ ∃ n v, n ≤ M ∧ Wk M E d n v ∧ τ = F n v := by
    intro τ
    constructor
    · intro hr
      induction hr with
      | refl => exact ⟨0, d, Nat.zero_le _, rfl, rfl⟩
      | tail _ h1 ih =>
        obtain ⟨n, v, hn, hv, rfl⟩ := ih
        obtain ⟨_, h2, h3, rfl⟩ := h1
        obtain ⟨w, h4, rfl⟩ := stp_iff.1 h2
        simp only [hF, getV_setV, if_true, setV_ctr, up_same] at h3 h4
        refine ⟨n+1, w, h3, ⟨v, hv, h4⟩, ?_⟩
        simp only [hF, setV_ctr, up_same, setV_setV, up_setV, up_up]
    · rintro ⟨n, v, hn, hv, rfl⟩
      induction n generalizing v with
      | zero => obtain rfl : v = d := hv; exact .refl
      | succ n ih =>
        obtain ⟨u, h1, h2⟩ := hv
        refine (ih u (by omega) h1).tail ⟨_, stp_iff.2 ⟨v, by simpa [hF] using h2, rfl⟩, ?_, ?_⟩
        · simp only [hF, setV_ctr, up_same]; omega
        · simp only [hF, setV_ctr, up_same, setV_setV, up_setV, up_up]
  have e0 : up (setV ρ 4 d) (ctr 5) 0 = F 0 d := by simp only [hF, up_setV]
  simp only [inK, ex_seq, ex_clr]
  have fin : ∀ n v τ, n ≤ M → Wk M E d n v → (ex M (eq1 (ctr 0) (ctr 5) (ctr 4)) (F n v) τ ↔ n = ρ (ctr 4) ∧ τ = F n v) := by
    intro n v τ hn hv
    have h1 := hFo n v hn hv
    rw [ex_eq1 (by simp) (by simp) (by simp) h1.t0 (h1.bd _) (h1.bd _)]
    simp [hF]
  have fin2 : ∀ n v τ, n ≤ M → Wk M E d n v → (ex M (eqV 4 a I) (F n v) τ ↔ v = getV ρ a ∧ τ = F n v) := by
    intro n v τ hn hv
    rw [eqV_iff ha.symm (hFo n v hn hv)]
    simp [hF, ha]
  constructor
  · rintro ⟨τ, h1, _, rfl, τ2, h2, τ3, h3, h4⟩
    rw [cpV_iff (by omega) h] at h1
    subst h1
    rw [e0, loop] at h2
    obtain ⟨n, v, hn, hv, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := (fin n v _ hn hv).1 h3
    obtain ⟨rfl, rfl⟩ := (fin2 _ v _ hn hv).1 h4
    exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩
    have hn := h.bd (ctr 4)
    exact ⟨_, (cpV_iff (by omega) h).2 rfl, _, rfl, _, by rw [← hd, e0, loop]; exact ⟨_, _, hn, hv, rfl⟩,
      _, (fin _ _ _ hn hv).2 ⟨rfl, rfl⟩, (fin2 _ _ _ hn hv).2 ⟨rfl, rfl⟩⟩

end HI
end CH

namespace CH
section HJ
open Prog Rg
open scoped BigOperators
variable {κ : Type} {M : ℕ}

/-! Enumeration of a finite set in increasing order -/

lemma enum_sound {β St : Type} [DecidableEq β] {body : St → St → Prop} {cur : St → ℕ} {g : β → ℕ} {S : Finset β}
    {Inv : Finset β → St → Prop}
    (hs : ∀ V τ τ', V ⊆ S → Inv V τ → (∀ u ∈ V, g u ≤ cur τ) → body τ τ' →
      ∃ f ∈ S, cur τ < g f ∧ Inv (insert f V) τ' ∧ cur τ' = g f)
    {V0 : Finset β} {τ0 τ : St} (hV0 : V0 ⊆ S) (h0 : Inv V0 τ0) (hc0 : ∀ u ∈ V0, g u ≤ cur τ0)
    (h : Relation.ReflTransGen body τ0 τ) :
    ∃ V ⊆ S, V0 ⊆ V ∧ Inv V τ := by
  have : ∃ V ⊆ S, V0 ⊆ V ∧ Inv V τ ∧ ∀ u ∈ V, g u ≤ cur τ := by
    induction h with
    | refl => exact ⟨V0, hV0, le_rfl, h0, hc0⟩
    | tail _ h1 ih =>
      obtain ⟨V, h2, h3, h4, h5⟩ := ih
      obtain ⟨f, h6, h7, h8, h9⟩ := hs V _ _ h2 h4 h5 h1
      refine ⟨insert f V, Finset.insert_subset h6 h2, h3.trans (Finset.subset_insert _ _), h8, ?_⟩
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · omega
      · have := h5 u hu; omega
  obtain ⟨V, h1, h2, h3, -⟩ := this
  exact ⟨V, h1, h2, h3⟩

lemma enum_complete {β St : Type} [DecidableEq β] {body : St → St → Prop} {cur : St → ℕ} {g : β → ℕ} {S : Finset β}
    (hg : ∀ u ∈ S, ∀ v ∈ S, g u = g v → u = v)
    {Inv : Finset β → St → Prop}
    (hs : ∀ V τ f, V ⊆ S → Inv V τ → f ∈ S → f ∉ V → cur τ < g f →
      ∃ τ', body τ τ' ∧ Inv (insert f V) τ' ∧ cur τ' = g f) :
    ∀ (n : ℕ) (V : Finset β) (τ : St), V ⊆ S → (S \ V).card = n → Inv V τ → (∀ u ∈ S \ V, cur τ < g u) →
    ∃ τ', Relation.ReflTransGen body τ τ' ∧ Inv S τ' := by
  intro n
  induction n with
  | zero =>
    intro V τ hV hn h _
    have : V = S := by
      apply Finset.Subset.antisymm hV
      exact Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    subst this; exact ⟨τ, .refl, h⟩
  | succ n ih =>
    intro V τ hV hn h hc
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image (S \ V) g (Finset.card_pos.1 (by omega))
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.1 hf
    obtain ⟨τ', h1, h2, h3⟩ := hs V τ f hV h hf1 hf2 (hc f hf)
    have e : S \ insert f V = (S \ V).erase f := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    obtain ⟨τ2, h4, h5⟩ := ih (insert f V) τ' (Finset.insert_subset hf1 hV)
      (by rw [e, Finset.card_erase_of_mem hf]; omega) h2 (by
        intro u hu
        rw [e, Finset.mem_erase] at hu
        rw [h3]
        have := hmin u hu.2
        rcases Nat.lt_or_ge (g f) (g u) with h6 | h6
        · exact h6
        · exact absurd (hg u (Finset.mem_sdiff.1 hu.2).1 f hf1 (by omega)) hu.1)
    exact ⟨τ2, Relation.ReflTransGen.head h1 h4, h5⟩

/-! Counting -/

/-- Rule number `e` leads from `u` to `v`. -/
def rl (M : ℕ) (E : List (Ops κ)) (e : ℕ) (u v : κ → ℕ) : Prop := ∃ l, E[e]? = some l ∧ Run M l u v

open Classical in
/-- Number of rules that can run from `u`. -/
noncomputable def enL (M : ℕ) (E : List (Ops κ)) (u : κ → ℕ) : ℕ :=
  ∑ e ∈ Finset.range E.length, if ∃ v, rl M E e u v then 1 else 0

lemma enL_cons (l : Ops κ) (E : List (Ops κ)) (u : κ → ℕ) :
    enL M (l :: E) u = enL M E u + (open Classical in if ∃ v, Run M l u v then 1 else 0) := by
  simp only [enL, List.length_cons, Finset.sum_range_succ']
  refine congrArg₂ _ rfl ?_
  by_cases h : ∃ v, Run M l u v
  · rw [if_pos h, if_pos]
    obtain ⟨v, h⟩ := h; exact ⟨v, l, rfl, h⟩
  · rw [if_neg h, if_neg]
    rintro ⟨v, l', h1, h2⟩
    obtain rfl : l = l' := by simpa using h1
    exact h ⟨v, h2⟩

lemma enL_le (E : List (Ops κ)) (u : κ → ℕ) : enL M E u ≤ E.length := by
  unfold enL
  refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
  intro e _; split <;> omega

/-- The context of the search. -/
structure Ctx (M : ℕ) (I : List κ) (E : List (Ops κ)) (d : κ → ℕ) (R : ℕ → Finset (κ → ℕ)) : Prop where
  nd : I.Nodup
  hE : ∀ l ∈ E, ∀ o ∈ l, o.2 ∈ I
  hd : (∀ i, d i ≤ M) ∧ ∀ i ∉ I, d i = 0
  hR : ∀ k v, v ∈ R k ↔ Wk M E d k v
  room : ∀ k, ∀ v ∈ R k, ∀ i, ∀ l ∈ E, v i + l.length ≤ M
  cap : ∀ k, (R k).card * E.length + (R k).card + E.length < M
  pos : ∀ k, ∀ v ∈ R k, 0 < code M I v

section
variable {I : List κ} {E : List (Ops κ)} {d : κ → ℕ} {R : ℕ → Finset (κ → ℕ)}

lemma Ctx.ok (h : Ctx M I E d R) {k : ℕ} {v : κ → ℕ} (hv : v ∈ R k) : (∀ i, v i ≤ M) ∧ ∀ i ∉ I, v i = 0 :=
  wk_ok h.hE h.hd ((h.hR k v).1 hv)

lemma Ctx.inj (h : Ctx M I E d R) {k : ℕ} : ∀ u ∈ R k, ∀ v ∈ R k, code M I u = code M I v → u = v := by
  intro u hu v hv he
  funext i
  by_cases hi : i ∈ I
  · exact code_inj (fun i _ => (h.ok hu).1 i) (fun i _ => (h.ok hv).1 i) he i hi
  · rw [(h.ok hu).2 i hi, (h.ok hv).2 i hi]

lemma rl_det {e : ℕ} {u v w : κ → ℕ} (h : rl M E e u v) (h' : rl M E e u w) : v = w := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h3, h4⟩ := h'
  rw [h1] at h3; obtain rfl := Option.some.inj h3; exact run_det h2 h4

lemma rl_det' {e : ℕ} {u v w : κ → ℕ} (hv : ∀ i, v i ≤ M) (hw : ∀ i, w i ≤ M) (h : rl M E e v u)
    (h' : rl M E e w u) : v = w := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h3, h4⟩ := h'
  rw [h1] at h3; obtain rfl := Option.some.inj h3; exact run_det (run_rv h2 hv) (run_rv h4 hw)

lemma Ctx.succ (h : Ctx M I E d R) {k e : ℕ} {u v : κ → ℕ} (hu : u ∈ R k) (hr : rl M E e u v) : v ∈ R (k+1) := by
  obtain ⟨l, h1, h2⟩ := hr
  exact (h.hR _ _).2 ⟨u, (h.hR _ _).1 hu, l, List.mem_of_getElem? h1, h2⟩

open Classical in
/-- Rules leading to `v` from the `k`-th layer. -/
noncomputable def pb (M : ℕ) (E : List (Ops κ)) (S : Finset (κ → ℕ)) (v : κ → ℕ) : Finset ℕ :=
  (Finset.range E.length).filter (fun e => ∃ u ∈ S, rl M E e u v)

lemma rl_lt {e : ℕ} {u v : κ → ℕ} (h : rl M E e u v) : e < E.length := by
  obtain ⟨l, h1, -⟩ := h; exact (List.getElem?_eq_some_iff.1 h1).1

lemma mem_pb {S : Finset (κ → ℕ)} {v : κ → ℕ} {e : ℕ} : e ∈ pb M E S v ↔ ∃ u ∈ S, rl M E e u v := by
  classical
  simp only [pb, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨u, -, h⟩; exact rl_lt h

/-- Edges counted by their start and by their end. -/
lemma count_edges (h : Ctx M I E d R) (k : ℕ) :
    ∑ u ∈ R k, enL M E u = ∑ v ∈ R (k+1), (pb M E (R k) v).card := by
  classical
  have h1 : ∀ u ∈ R k, enL M E u = ∑ e ∈ Finset.range E.length, ∑ v ∈ R (k+1), if rl M E e u v then 1 else 0 := by
    intro u hu
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hv : ∃ v, rl M E e u v
    · obtain ⟨v, hv⟩ := hv
      rw [if_pos ⟨v, hv⟩, Finset.sum_eq_single v, if_pos hv]
      · intro w _ hw; rw [if_neg]; intro h2; exact hw (rl_det h2 hv)
      · intro h2; exact absurd (h.succ hu hv) h2
    · rw [if_neg hv, Finset.sum_eq_zero]
      intro w _; rw [if_neg]; intro h2; exact hv ⟨w, h2⟩
  have h2 : ∀ v ∈ R (k+1), (pb M E (R k) v).card = ∑ e ∈ Finset.range E.length, ∑ u ∈ R k, if rl M E e u v then 1 else 0 := by
    intro v hv
    rw [pb, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hu : ∃ u ∈ R k, rl M E e u v
    · rw [if_pos hu]
      obtain ⟨u, hu1, hu2⟩ := hu
      rw [Finset.sum_eq_single u, if_pos hu2]
      · intro w hw1 hw; rw [if_neg]; intro h2; exact hw (rl_det' (h.ok hw1).1 (h.ok hu1).1 h2 hu2)
      · intro h2; exact absurd hu1 h2
    · rw [if_neg hu, Finset.sum_eq_zero]
      intro w hw; rw [if_neg]; intro h2; exact hu ⟨w, hw, h2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm, Finset.sum_comm (s := R (k+1))]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

lemma Ctx.pcap (h : Ctx M I E d R) (k : ℕ) {V : Finset (κ → ℕ)} (hV : V ⊆ R k) :
    ∑ u ∈ V, enL M E u + E.length < M ∧ V.card < M := by
  have h1 : ∑ u ∈ V, enL M E u ≤ V.card * E.length := by
    simpa using Finset.sum_le_card_nsmul V _ E.length (fun u _ => enL_le E u)
  have h2 := Finset.card_le_card hV
  have h3 := h.cap k
  have h4 : V.card * E.length ≤ (R k).card * E.length := Nat.mul_le_mul_right _ h2
  constructor <;> omega

/-! Pass A: the number of edges out of a layer -/

/-- Add to counter 7 the number of rules that can run from vector `a`. -/
def ce (a : ℕ) : List (Ops κ) → Prog (Rg κ)
  | [] => sk
  | l :: E => seq (alt (seq (act a l) (seq (act a (rv l)) (inc (ctr 7)))) (und a l)) (ce a E)

lemma ce_iff (a : ℕ) (E : List (Ops κ)) : ∀ {ρ σ : Rg κ → ℕ}, (∀ i, ρ (vec a i) ≤ M) →
    (∀ i, ∀ l ∈ E, ρ (vec a i) + l.length ≤ M) → ρ (ctr 7) + E.length ≤ M →
    (ex M (ce a E) ρ σ ↔ σ = up ρ (ctr 7) (ρ (ctr 7) + enL M E (getV ρ a))) := by
  classical
  induction E with
  | nil => intro ρ σ _ _ _; simp [ce, ex_sk, enL, up_id]
  | cons l E ih =>
    intro ρ σ hb h1 h2
    simp only [List.length_cons] at h2
    simp only [ce, ex_seq, ex_alt]
    have first : ∀ τ, ((∃ τ1, ex M (act a l) ρ τ1 ∧ ∃ τ2, ex M (act a (rv l)) τ1 τ2 ∧ ex M (inc (ctr 7)) τ2 τ) ∨
        ex M (und a l) ρ τ) ↔ τ = up ρ (ctr 7) (ρ (ctr 7) + if ∃ v, Run M l (getV ρ a) v then 1 else 0) := by
      intro τ
      rw [und_iff a l (fun i => h1 i l (by simp))]
      by_cases hv : ∃ v, Run M l (getV ρ a) v
      · obtain ⟨v, hv⟩ := hv
        have hr := run_rv hv hb
        rw [if_pos ⟨v, hv⟩]
        constructor
        · rintro (⟨τ1, h3, τ2, h4, h5⟩ | ⟨h3, -⟩)
          · obtain ⟨v', h6, rfl⟩ := (act_iff a l).1 h3
            obtain rfl := run_det hv h6
            obtain ⟨w, h7, rfl⟩ := (act_iff a _).1 h4
            rw [getV_setV, if_pos rfl] at h7
            obtain rfl := run_det hr h7
            obtain ⟨-, rfl⟩ := ex_inc.1 h5
            rw [setV_setV, setV_get]
          · exact absurd ⟨v, hv⟩ h3
        · rintro rfl
          left
          refine ⟨_, (act_iff a l).2 ⟨v, hv, rfl⟩, _, (act_iff a _).2 ⟨getV ρ a, by rw [getV_setV, if_pos rfl]; exact hr, rfl⟩, ?_⟩
          rw [setV_setV, setV_get]
          exact ex_inc.2 ⟨by omega, rfl⟩
      · rw [if_neg hv, add_zero, up_id]
        constructor
        · rintro (⟨τ1, h3, -⟩ | ⟨-, h3⟩)
          · obtain ⟨v', h6, rfl⟩ := (act_iff a l).1 h3
            exact absurd ⟨v', h6⟩ hv
          · exact h3
        · rintro rfl; exact Or.inr ⟨hv, rfl⟩
    simp only [first, exists_eq_left]
    have hle : (if ∃ v, Run M l (getV ρ a) v then 1 else 0) ≤ 1 := by split <;> omega
    rw [ih (by simpa using hb) (by intro i l' hl'; simpa using h1 i l' (by simp [hl'])) (by rw [up_same]; omega)]
    rw [up_same, up_up, getV_up, enL_cons]
    rw [add_assoc, add_comm (enL M E (getV ρ a))]

def bodyA (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (lx 1 I) (seq (inK 1 I E) (seq (inc (ctr 6)) (ce 1 E)))
def passA (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (clr (ctr 6)) (seq (clr (ctr 7)) (seq (clV 1 I) (seq (rep (bodyA I E)) (eq1 (ctr 0) (ctr 6) (ctr 2)))))

/-- What stays fixed: vector 0, the step number, the layer size. -/
structure Fx (M : ℕ) (I : List κ) (d : κ → ℕ) (k c : ℕ) (ρ : Rg κ → ℕ) : Prop where
  ok : Ok M I ρ
  h0 : getV ρ 0 = d
  hk : ρ (ctr 4) = k
  hc : ρ (ctr 2) = c

structure IA (M : ℕ) (I : List κ) (E : List (Ops κ)) (d : κ → ℕ) (k c : ℕ) (V : Finset (κ → ℕ)) (ρ : Rg κ → ℕ) : Prop
    extends Fx M I d k c ρ where
  hm : ρ (ctr 6) = V.card
  hp : ρ (ctr 7) = ∑ u ∈ V, enL M E u

lemma bodyA_iff (h : Ctx M I E d R) {k c : ℕ} {V : Finset (κ → ℕ)} (hV : V ⊆ R k) {τ τ' : Rg κ → ℕ}
    (hi : IA M I E d k c V τ) : ex M (bodyA I E) τ τ' ↔ ∃ f ∈ R k, code M I (getV τ 1) < code M I f ∧
      τ' = up (up (setV (up (setV τ 1 f) (ctr 5) k) 4 f) (ctr 6) (V.card + 1)) (ctr 7) (∑ u ∈ V, enL M E u + enL M E f) := by
  have hcap := h.pcap k hV
  have core : ∀ f, (∀ i, f i ≤ M) → (∀ i ∉ I, f i = 0) →
      ((∃ τ1, ex M (inK 1 I E) (setV τ 1 f) τ1 ∧ ∃ τ2, ex M (inc (ctr 6)) τ1 τ2 ∧ ex M (ce 1 E) τ2 τ') ↔
      f ∈ R k ∧ τ' = up (up (setV (up (setV τ 1 f) (ctr 5) k) 4 f) (ctr 6) (V.card + 1)) (ctr 7)
        (∑ u ∈ V, enL M E u + enL M E f)) := by
    intro f h1 h2
    have hko : Ok M I (setV τ 1 f) := hi.ok.setV h1 h2
    simp only [inK_iff (by omega : 1 ≠ 4) h.hE hko, getV_setV, setV_ctr, hi.hk, if_true, if_neg (by omega : ¬ 0 = 1), hi.h0,
      ← h.hR, ex_inc]
    constructor
    · rintro ⟨_, ⟨h3, rfl⟩, _, ⟨h4, rfl⟩, h5⟩
      refine ⟨h3, ?_⟩
      rw [ce_iff] at h5
      · rw [h5]
        simp [hi.hm, hi.hp]
      · intro i; simpa [setV] using h1 i
      · intro i l hl; simpa [setV] using h.room k f h3 i l hl
      · simp [hi.hp]; omega
    · rintro ⟨h3, rfl⟩
      refine ⟨_, ⟨h3, rfl⟩, _, ⟨by simp [hi.hm]; omega, rfl⟩, ?_⟩
      rw [ce_iff]
      · simp [hi.hm, hi.hp]
      · intro i; simpa [setV] using h1 i
      · intro i l hl; simpa [setV] using h.room k f h3 i l hl
      · simp [hi.hp]; omega
  simp only [bodyA, ex_seq] at core ⊢
  constructor
  · rintro ⟨_, h1, h2⟩
    obtain ⟨f, h3, h4, h5, rfl⟩ := (lx_iff 1 I h.nd (fun i => hi.ok.bd _)).1 h1
    obtain ⟨h6, h7⟩ := (core f h3 (fun i hi' => by rw [h4 i hi', hi.ok.sp 1 i hi'])).1 h2
    exact ⟨f, h6, h5, h7⟩
  · rintro ⟨f, h1, h2, h3⟩
    have h4 := h.ok h1
    exact ⟨_, (lx_iff 1 I h.nd (fun i => hi.ok.bd _)).2 ⟨f, h4.1, fun i hi' => by rw [h4.2 i hi', hi.ok.sp 1 i hi'], h2, rfl⟩,
      (core f h4.1 h4.2).2 ⟨h1, h3⟩⟩

lemma IA_next (h : Ctx M I E d R) {k c : ℕ} {V : Finset (κ → ℕ)} (hV : V ⊆ R k) {τ : Rg κ → ℕ}
    (hi : IA M I E d k c V τ) {f : κ → ℕ} (hf : f ∈ R k) (hfV : f ∉ V) [DecidableEq (κ → ℕ)] :
    IA M I E d k c (insert f V) (up (up (setV (up (setV τ 1 f) (ctr 5) k) 4 f) (ctr 6) (V.card + 1)) (ctr 7)
      (∑ u ∈ V, enL M E u + enL M E f)) := by
  have hcap := h.pcap k hV
  have hcap2 := h.pcap k (Finset.insert_subset hf hV)
  have hle := enL_le (M := M) E f
  have h4 := h.ok hf
  refine ⟨⟨?_, by simp [hi.h0], by simp [hi.hk], by simp [hi.hc]⟩, ?_, ?_⟩
  · refine Ok.up (Ok.up (Ok.setV (Ok.up (hi.ok.setV h4.1 h4.2) (by omega) ?_) h4.1 h4.2) (by omega) (by omega)) (by omega) (by omega)
    rw [← hi.hk]; exact hi.ok.bd _
  · simp [Finset.card_insert_of_notMem hfV]
  · simp [Finset.sum_insert hfV, add_comm]

lemma passA_start {k c : ℕ} {ρ : Rg κ → ℕ} (hF : Fx M I d k c ρ) :
    IA M I E d k c ∅ (setV (up (up ρ (ctr 6) 0) (ctr 7) 0) 1 (fun _ => 0)) := by
  refine ⟨⟨?_, by simp [hF.h0], by simp [hF.hk], by simp [hF.hc]⟩, by simp, by simp⟩
  exact Ok.setV (Ok.up (Ok.up hF.ok (by omega) (by omega)) (by omega) (by omega)) (fun _ => by simp) (fun _ _ => rfl)

lemma code_zero : ∀ I : List κ, code M I (fun _ => 0) = 0 := by
  intro I; induction I with
  | nil => rfl
  | cons i l ih => simp [code, ih]

lemma passA_sound (h : Ctx M I E d R) {k : ℕ} {ρ σ : Rg κ → ℕ} (hF : Fx M I d k (R k).card ρ)
    (hx : ex M (passA I E) ρ σ) : IA M I E d k (R k).card (R k) σ := by
  classical
  obtain ⟨_, h1, _, h2, _, h3, τ, h4, h5⟩ := hx
  rw [ex_clr] at h1 h2
  subst h1 h2
  rw [clV_iff (Ok.up (Ok.up hF.ok (by omega) (by omega)) (by omega) (by omega))] at h3
  subst h3
  obtain ⟨V, hV, -, hi⟩ := enum_sound (cur := fun τ => code M I (getV τ 1)) (g := code M I) (S := R k)
    (Inv := IA M I E d k (R k).card)
    (by
      intro V τ τ' hV hi hc hb
      obtain ⟨f, h6, h7, rfl⟩ := (bodyA_iff h hV hi).1 hb
      have hfV : f ∉ V := fun hm => absurd h7 (Nat.not_lt.2 (hc f hm))
      exact ⟨f, h6, h7, IA_next h hV hi h6 hfV, by simp⟩)
    (Finset.empty_subset _) (passA_start (E := E) hF) (by simp) h4
  rw [ex_eq1 (by simp) (by simp) (by simp) hi.ok.t0 (hi.ok.bd _) (hi.ok.bd _)] at h5
  obtain ⟨h6, rfl⟩ := h5
  rw [hi.hm, hi.hc] at h6
  rwa [Finset.eq_of_subset_of_card_le hV (by omega)] at hi

lemma passA_complete (h : Ctx M I E d R) {k : ℕ} {ρ : Rg κ → ℕ} (hF : Fx M I d k (R k).card ρ) :
    ∃ σ, ex M (passA I E) ρ σ := by
  classical
  obtain ⟨τ, h1, hi⟩ := enum_complete (body := ex M (bodyA I E)) (cur := fun τ => code M I (getV τ 1)) (g := code M I) (S := R k)
    h.inj (Inv := IA M I E d k (R k).card)
    (by
      intro V τ f hV hi hf hfV hc
      exact ⟨_, (bodyA_iff h hV hi).2 ⟨f, hf, hc, rfl⟩, IA_next h hV hi hf hfV, by simp⟩)
    _ ∅ _ (Finset.empty_subset _) rfl (passA_start (E := E) hF)
    (by
      intro u hu
      show code M I (getV _ 1) < _
      rw [getV_setV, if_pos rfl, code_zero]; exact h.pos k u (Finset.mem_sdiff.1 hu).1)
  refine ⟨τ, _, ex_clr.2 rfl, _, ex_clr.2 rfl, _,
    (clV_iff (Ok.up (Ok.up hF.ok (by omega) (by omega)) (by omega) (by omega))).2 rfl, τ, h1, ?_⟩
  rw [ex_eq1 (by simp) (by simp) (by simp) hi.ok.t0 (hi.ok.bd _) (hi.ok.bd _)]
  exact ⟨by rw [hi.hm, hi.hc], rfl⟩

end
end HJ
end CH

namespace CH
section HK
open Prog Rg
open scoped BigOperators
variable {κ : Type} {M : ℕ} {I : List κ} {E : List (Ops κ)} {d : κ → ℕ} {R : ℕ → Finset (κ → ℕ)}

/-! Pass B: the next layer -/

/-- Pick a larger rule number, undo that rule from vector 2, and certify the result. -/
def pair (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (inc (ctr 9)) (seq (rep (inc (ctr 9))) (seq (cpV 2 3 I) (seq (cp1 (ctr 0) (ctr 9) (ctr 10))
    (seq (disp (ctr 10) (E.map fun l => act 3 (rv l))) (seq (inK 3 I E) (inc (ctr 8)))))))

def bodyB (y : κ) (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (lx 2 I) (seq (eq1 (ctr 0) (vec 2 y) (vec 0 y)) (seq (inc (ctr 3)) (seq (clr (ctr 9)) (seq (pair I E) (rep (pair I E))))))

def passB (y : κ) (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (clr (ctr 3)) (seq (clr (ctr 8)) (seq (clV 2 I) (seq (rep (bodyB y I E)) (eq1 (ctr 0) (ctr 8) (ctr 7)))))

lemma pair_iff (h : Ctx M I E d R) {k c : ℕ} {τ τ' : Rg κ → ℕ} (hF : Fx M I d k c τ) :
    ex M (pair I E) τ τ' ↔ ∃ e u, u ∈ R k ∧ rl M E e u (getV τ 2) ∧ τ (ctr 9) < e + 1 ∧ e + 1 ≤ M ∧ τ (ctr 8) < M ∧
      τ' = up (setV (up (setV (up (up τ (ctr 9) (e+1)) (ctr 10) 0) 3 u) (ctr 5) k) 4 u) (ctr 8) (τ (ctr 8) + 1) := by
  have hv : (∀ i, getV τ 2 i ≤ M) ∧ ∀ i ∉ I, getV τ 2 i = 0 := ⟨fun i => hF.ok.bd _, fun i hi => hF.ok.sp 2 i hi⟩
  -- the state after choosing `x`
  have h1 : ∀ x, x ≤ M → Ok M I (up τ (ctr 9) x) := fun x hx => hF.ok.up (by omega) hx
  have h2 : ∀ x, x ≤ M → Ok M I (setV (up τ (ctr 9) x) 3 (getV τ 2)) := fun x hx => (h1 x hx).setV hv.1 hv.2
  have core : ∀ x, x ≤ M → ((∃ τ1, ex M (cpV 2 3 I) (up τ (ctr 9) x) τ1 ∧ ∃ τ2, ex M (cp1 (ctr 0) (ctr 9) (ctr 10)) τ1 τ2 ∧
      ∃ τ3, ex M (disp (ctr 10) (E.map fun l => act 3 (rv l))) τ2 τ3 ∧ ∃ τ4, ex M (inK 3 I E) τ3 τ4 ∧ ex M (inc (ctr 8)) τ4 τ') ↔
      ∃ e u, u ∈ R k ∧ rl M E e u (getV τ 2) ∧ x = e + 1 ∧ τ (ctr 8) < M ∧
      τ' = up (setV (up (setV (up (up τ (ctr 9) x) (ctr 10) 0) 3 u) (ctr 5) k) 4 u) (ctr 8) (τ (ctr 8) + 1)) := by
    intro x hx
    have e1 : ∀ σ, ex M (cpV 2 3 I) (up τ (ctr 9) x) σ ↔ σ = setV (up τ (ctr 9) x) 3 (getV τ 2) := by
      intro σ; rw [cpV_iff (by omega) (h1 x hx), getV_up]
    simp only [e1, exists_eq_left]
    have e2 : ∀ σ, ex M (cp1 (ctr 0) (ctr 9) (ctr 10)) (setV (up τ (ctr 9) x) 3 (getV τ 2)) σ ↔
        σ = up (setV (up τ (ctr 9) x) 3 (getV τ 2)) (ctr 10) x := by
      intro σ
      rw [ex_cp1 (by simp) (by simp) (by simp) (h2 x hx).t0 ((h2 x hx).bd _)]
      simp
    simp only [e2, exists_eq_left, disp_iff, List.getElem?_map, Option.map_eq_some_iff]
    have e3 : up (up (setV (up τ (ctr 9) x) 3 (getV τ 2)) (ctr 10) x) (ctr 10) 0 =
        setV (up (up τ (ctr 9) x) (ctr 10) 0) 3 (getV τ 2) := by
      rw [up_up, up_setV]
    simp only [e3, up_same]
    have e4 : ∀ u, (∀ i, u i ≤ M) → (∀ i ∉ I, u i = 0) → Ok M I (setV (up (up τ (ctr 9) x) (ctr 10) 0) 3 u) :=
      fun u h3 h4 => ((h1 x hx).up (by omega) (by omega)).setV h3 h4
    constructor
    · rintro ⟨τ3, ⟨e, _, ⟨l, h3, rfl⟩, h4, h5⟩, τ4, h6, h7⟩
      obtain ⟨u, h8, rfl⟩ := (act_iff 3 _).1 h5
      rw [getV_setV, if_pos rfl] at h8
      rw [setV_setV] at h6
      have hl := List.mem_of_getElem? h3
      have hub := run_bd h8 hv.1
      have hus := run_sp h8 (fun o ho => by
        obtain ⟨o', h9, h10⟩ := rv_mem ho; rw [← h10]; exact h.hE l hl o' h9) hv.2
      rw [inK_iff (by omega) h.hE (e4 u hub hus)] at h6
      obtain ⟨h9, rfl⟩ := h6
      simp [hF.h0, hF.hk] at h9 h7
      rw [ex_inc] at h7
      refine ⟨e, u, (h.hR _ _).2 h9, ⟨l, h3, (run_rv_iff hub hv.1).1 h8⟩, h4, by simpa using h7.1, ?_⟩
      rw [h7.2]; simp
    · rintro ⟨e, u, h3, ⟨l, h4, h5⟩, h6, h7, rfl⟩
      have h8 := h.ok h3
      refine ⟨setV (up (up τ (ctr 9) x) (ctr 10) 0) 3 u, ⟨e, _, ⟨l, h4, rfl⟩, h6, (act_iff 3 _).2 ⟨u, ?_, by rw [setV_setV]⟩⟩,
        _, (inK_iff (by omega) h.hE (e4 u h8.1 h8.2)).2 ⟨?_, rfl⟩, ?_⟩
      · rw [getV_setV, if_pos rfl]; exact run_rv h5 h8.1
      · simp [hF.h0, hF.hk]; exact (h.hR _ _).1 h3
      · rw [ex_inc]; simp [hF.hk]; exact h7
  simp only [pair, ex_seq]
  constructor
  · rintro ⟨_, h3, σ, h4, h5⟩
    obtain ⟨h6, rfl⟩ := ex_inc.1 h3
    rw [ex_incs (by rw [up_same]; omega)] at h4
    obtain ⟨x, h7, h8, rfl⟩ := h4
    rw [up_same] at h7
    rw [up_up] at h5
    obtain ⟨e, u, h9, h10, rfl, h11, h12⟩ := (core x h8).1 h5
    exact ⟨e, u, h9, h10, by omega, h8, h11, h12⟩
  · rintro ⟨e, u, h3, h4, h5, h6, h7, h8⟩
    refine ⟨_, ex_inc.2 ⟨by omega, rfl⟩, _, (ex_incs (by rw [up_same]; omega)).2 ⟨e+1, by rw [up_same]; omega, h6, rfl⟩, ?_⟩
    rw [up_up]
    exact (core (e+1) h6).2 ⟨e, u, h3, h4, rfl, h7, h8⟩

/-- Invariant of the inner loop. -/
structure IP (M : ℕ) (I : List κ) (d : κ → ℕ) (k c : ℕ) (v : κ → ℕ) (P n q : ℕ) (W : Finset ℕ) (ρ : Rg κ → ℕ) : Prop
    extends Fx M I d k c ρ where
  h2 : getV ρ 2 = v
  h7 : ρ (ctr 7) = P
  h3 : ρ (ctr 3) = n
  h8 : ρ (ctr 8) = q + W.card

lemma pair_next (h : Ctx M I E d R) {k c : ℕ} {v : κ → ℕ} {P n q : ℕ} {W : Finset ℕ} {τ : Rg κ → ℕ}
    (hi : IP M I d k c v P n q W τ) {e : ℕ} {u : κ → ℕ} (hu : u ∈ R k) (he : e + 1 ≤ M) (h8 : τ (ctr 8) < M) (heW : e ∉ W) :
    IP M I d k c v P n q (insert e W)
      (up (setV (up (setV (up (up τ (ctr 9) (e+1)) (ctr 10) 0) 3 u) (ctr 5) k) 4 u) (ctr 8) (τ (ctr 8) + 1)) := by
  have h4 := h.ok hu
  refine ⟨⟨?_, by simp [hi.h0], by simp [hi.hk], by simp [hi.hc]⟩, by simp [hi.h2], by simp [hi.h7], by simp [hi.h3], ?_⟩
  · refine Ok.up (Ok.setV (Ok.up (Ok.setV (Ok.up (hi.ok.up (by omega) he) (by omega) (by omega)) h4.1 h4.2) (by omega) ?_) h4.1 h4.2)
      (by omega) h8
    rw [← hi.hk]; exact hi.ok.bd _
  · simp [hi.h8, Finset.card_insert_of_notMem heW]; omega

lemma inner_sound (h : Ctx M I E d R) {k c : ℕ} {v : κ → ℕ} {P n q : ℕ} {τ τ' : Rg κ → ℕ}
    (hi : IP M I d k c v P n q ∅ τ) (h9 : τ (ctr 9) = 0) (hx : ex M (seq (pair I E) (rep (pair I E))) τ τ') :
    ∃ W ⊆ pb M E (R k) v, W.Nonempty ∧ IP M I d k c v P n q W τ' := by
  obtain ⟨τ1, h1, h2⟩ := hx
  have step : ∀ (V : Finset ℕ) τ τ', V ⊆ pb M E (R k) v → IP M I d k c v P n q V τ → (∀ u ∈ V, u + 1 ≤ τ (ctr 9)) →
      ex M (pair I E) τ τ' → ∃ f ∈ pb M E (R k) v, τ (ctr 9) < f + 1 ∧ IP M I d k c v P n q (insert f V) τ' ∧
        τ' (ctr 9) = f + 1 := by
    intro V τ τ' hV hi hc hb
    obtain ⟨e, u, h3, h4, h5, h6, h7, rfl⟩ := (pair_iff h hi.toFx).1 hb
    rw [hi.h2] at h4
    exact ⟨e, mem_pb.2 ⟨u, h3, h4⟩, h5, pair_next h hi h3 h6 h7 (fun hm => by have := hc e hm; omega), by simp⟩
  obtain ⟨f, h3, h4, h5, h6⟩ := step ∅ τ τ1 (Finset.empty_subset _) hi (by simp) h1
  obtain ⟨W, h7, h8, h9⟩ := enum_sound (cur := fun τ : Rg κ → ℕ => τ (ctr 9)) (g := fun e => e + 1) (S := pb M E (R k) v)
    (Inv := IP M I d k c v P n q) step (V0 := {f}) (by simpa using h3) (by simpa using h5) (by simp [h6]) h2
  exact ⟨W, h7, ⟨f, h8 (by simp)⟩, h9⟩

lemma inner_complete (h : Ctx M I E d R) {k c : ℕ} {v : κ → ℕ} {P n q : ℕ} {τ : Rg κ → ℕ}
    (hi : IP M I d k c v P n q ∅ τ) (h9 : τ (ctr 9) = 0) (hv : v ∈ R (k+1)) (hq : q + (pb M E (R k) v).card ≤ M) :
    ∃ τ', ex M (seq (pair I E) (rep (pair I E))) τ τ' ∧ IP M I d k c v P n q (pb M E (R k) v) τ' := by
  have step : ∀ (V : Finset ℕ) τ f, V ⊆ pb M E (R k) v → IP M I d k c v P n q V τ → f ∈ pb M E (R k) v → f ∉ V →
      τ (ctr 9) < f + 1 → ∃ τ', ex M (pair I E) τ τ' ∧ IP M I d k c v P n q (insert f V) τ' ∧ τ' (ctr 9) = f + 1 := by
    intro V τ f hV hi hf hfV hc
    obtain ⟨u, h3, h4⟩ := mem_pb.1 hf
    have h5 := Finset.card_le_card (Finset.insert_subset hf hV)
    rw [Finset.card_insert_of_notMem hfV] at h5
    have h6 := rl_lt h4
    have h7 := h.cap k
    have h8 := hi.h8
    exact ⟨_, (pair_iff h hi.toFx).2 ⟨f, u, h3, by rw [hi.h2]; exact h4, hc, by omega, by omega, rfl⟩,
      pair_next h hi h3 (by omega) (by omega) hfV, by simp⟩
  obtain ⟨τ', h1, h2⟩ := enum_complete (cur := fun τ : Rg κ → ℕ => τ (ctr 9)) (g := fun e => e + 1) (S := pb M E (R k) v)
    (by intro a _ b _ hab; simpa using hab) (Inv := IP M I d k c v P n q) step _ ∅ τ (Finset.empty_subset _) rfl hi
    (by intro u _; simp [h9])
  refine ⟨τ', ?_, h2⟩
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨b, h3, h4⟩
  · exfalso
    obtain ⟨u, h3, l, h4, h5⟩ := (h.hR _ _).1 hv
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem h4
    have : e ∈ pb M E (R k) v := mem_pb.2 ⟨u, (h.hR _ _).2 h3, E[e], List.getElem?_eq_getElem he, h5⟩
    have h6 := h2.h8
    rw [hi.h8, Finset.card_empty] at h6
    have := Finset.card_pos.2 ⟨e, this⟩
    omega
  · exact ⟨b, h3, h4⟩

/-- Invariant of the outer loop of pass B, without counter 8. -/
structure IB (M : ℕ) (I : List κ) (d : κ → ℕ) (k c P : ℕ) (V : Finset (κ → ℕ)) (ρ : Rg κ → ℕ) : Prop
    extends Fx M I d k c ρ where
  h7 : ρ (ctr 7) = P
  h3 : ρ (ctr 3) = V.card

lemma bodyB_split (h : Ctx M I E d R) (y : κ) {k c P : ℕ} {V : Finset (κ → ℕ)} {τ τ' : Rg κ → ℕ} (hi : IB M I d k c P V τ) :
    ex M (bodyB y I E) τ τ' ↔ ∃ f, (∀ i, f i ≤ M) ∧ (∀ i ∉ I, f i = 0) ∧ code M I (getV τ 2) < code M I f ∧ f y = d y ∧
      V.card < M ∧ ex M (seq (pair I E) (rep (pair I E))) (up (up (setV τ 2 f) (ctr 3) (V.card + 1)) (ctr 9) 0) τ' := by
  have core : ∀ f, (∀ i, f i ≤ M) → (∀ i ∉ I, f i = 0) → ∀ σ,
      (ex M (eq1 (ctr 0) (vec 2 y) (vec 0 y)) (setV τ 2 f) σ ↔ f y = d y ∧ σ = setV τ 2 f) := by
    intro f h1 h2 σ
    have hko : Ok M I (setV τ 2 f) := hi.ok.setV h1 h2
    rw [ex_eq1 (by simp) (by simp) (by simp) hko.t0 (hko.bd _) (hko.bd _)]
    rw [← hi.h0]; simp [setV, getV]
  simp only [bodyB]
  constructor
  · rintro ⟨_, h1, _, h2, _, h3, _, h4, h5⟩
    obtain ⟨f, h6, h7, h8, rfl⟩ := (lx_iff 2 I h.nd (fun i => hi.ok.bd _)).1 h1
    have h9 : ∀ i ∉ I, f i = 0 := fun i hi' => by rw [h7 i hi', hi.ok.sp 2 i hi']
    obtain ⟨h10, rfl⟩ := (core f h6 h9 _).1 h2
    obtain ⟨h11, rfl⟩ := ex_inc.1 h3
    obtain rfl := ex_clr.1 h4
    rw [setV_ctr, hi.h3] at h11 h5
    exact ⟨f, h6, h9, h8, h10, h11, h5⟩
  · rintro ⟨f, h1, h2, h3, h4, h5, h6⟩
    refine ⟨_, (lx_iff 2 I h.nd (fun i => hi.ok.bd _)).2 ⟨f, h1, fun i hi' => by rw [h2 i hi', hi.ok.sp 2 i hi'], h3, rfl⟩,
      _, (core f h1 h2 _).2 ⟨h4, rfl⟩, _, ex_inc.2 ⟨by rw [setV_ctr, hi.h3]; exact h5, rfl⟩, _, ex_clr.2 rfl, ?_⟩
    rw [setV_ctr, hi.h3]; exact h6

lemma inner_start {k c P : ℕ} {V : Finset (κ → ℕ)} {τ : Rg κ → ℕ} (hi : IB M I d k c P V τ) {f : κ → ℕ}
    (h1 : ∀ i, f i ≤ M) (h2 : ∀ i ∉ I, f i = 0) (h5 : V.card < M) :
    IP M I d k c f P (V.card + 1) (τ (ctr 8)) ∅ (up (up (setV τ 2 f) (ctr 3) (V.card + 1)) (ctr 9) 0) := by
  refine ⟨⟨?_, by simp [hi.h0], by simp [hi.hk], by simp [hi.hc]⟩, by simp, by simp [hi.h7], by simp, by simp⟩
  exact Ok.up (Ok.up (hi.ok.setV h1 h2) (by omega) (by omega)) (by omega) (by omega)

lemma passB_start {k c P : ℕ} {ρ : Rg κ → ℕ} (hF : Fx M I d k c ρ) (hP : ρ (ctr 7) = P) :
    IB M I d k c P ∅ (setV (up (up ρ (ctr 3) 0) (ctr 8) 0) 2 (fun _ => 0)) := by
  refine ⟨⟨?_, by simp [hF.h0], by simp [hF.hk], by simp [hF.hc]⟩, by simp [hP], by simp⟩
  exact Ok.setV (Ok.up (Ok.up hF.ok (by omega) (by omega)) (by omega) (by omega)) (fun _ => by simp) (fun _ _ => rfl)

lemma passB_sound (h : Ctx M I E d R) (y : κ) {k c : ℕ} {ρ σ : Rg κ → ℕ} (hF : Fx M I d k c ρ)
    (hP : ρ (ctr 7) = ∑ u ∈ R k, enL M E u) (hx : ex M (passB y I E) ρ σ) :
    Fx M I d k c σ ∧ σ (ctr 3) = (R (k+1)).card ∧ ∀ v ∈ R (k+1), v y = d y := by
  classical
  obtain ⟨_, h1, _, h2, _, h3, τ, h4, h5⟩ := hx
  rw [ex_clr] at h1 h2
  subst h1 h2
  rw [clV_iff (Ok.up (Ok.up hF.ok (by omega) (by omega)) (by omega) (by omega))] at h3
  subst h3
  set P := ∑ u ∈ R k, enL M E u with hPd
  obtain ⟨V, hV, -, hi, hq, hy⟩ := enum_sound (cur := fun τ => code M I (getV τ 2)) (g := code M I) (S := R (k+1))
    (Inv := fun V τ => IB M I d k c P V τ ∧ τ (ctr 8) ≤ ∑ v ∈ V, (pb M E (R k) v).card ∧ ∀ v ∈ V, v y = d y)
    (by
      rintro V τ τ' hV ⟨hi, hq, hy⟩ hc hb
      obtain ⟨f, h6, h7, h8, h9, h10, h11⟩ := (bodyB_split h y hi).1 hb
      obtain ⟨W, h12, ⟨e, h13⟩, h14⟩ := inner_sound h (inner_start hi h6 h7 h10) (by simp) h11
      obtain ⟨u, h15, h16⟩ := mem_pb.1 (h12 h13)
      have hfV : f ∉ V := fun hm => absurd h8 (Nat.not_lt.2 (hc f hm))
      refine ⟨f, h.succ h15 h16, h8, ⟨⟨h14.toFx, h14.h7, ?_⟩, ?_, ?_⟩, by simp only [h14.h2]⟩
      · rw [h14.h3, Finset.card_insert_of_notMem hfV]
      · rw [h14.h8, Finset.sum_insert hfV]
        have := Finset.card_le_card h12; omega
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact h9
        · exact hy v hv)
    (Finset.empty_subset _) ⟨passB_start hF hP, by simp, by simp⟩ (by simp) h4
  rw [ex_eq1 (by simp) (by simp) (by simp) hi.ok.t0 (hi.ok.bd _) (hi.ok.bd _)] at h5
  obtain ⟨h6, rfl⟩ := h5
  rw [hi.h7, hPd, count_edges h k] at h6
  have hVR : V = R (k+1) := by
    by_contra hne
    obtain ⟨v, hv1, hv2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hV, hne⟩)
    obtain ⟨u, h7, l, h8, h9⟩ := (h.hR _ _).1 hv1
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem h8
    have h10 : 0 < (pb M E (R k) v).card :=
      Finset.card_pos.2 ⟨e, mem_pb.2 ⟨u, (h.hR _ _).2 h7, E[e], List.getElem?_eq_getElem he, h9⟩⟩
    have h11 := Finset.sum_le_sum_of_subset (f := fun v => (pb M E (R k) v).card) (Finset.insert_subset hv1 hV)
    rw [Finset.sum_insert hv2] at h11
    omega
  subst hVR
  exact ⟨hi.toFx, hi.h3, hy⟩

lemma passB_complete (h : Ctx M I E d R) (y : κ) {k c : ℕ} {ρ : Rg κ → ℕ} (hF : Fx M I d k c ρ)
    (hP : ρ (ctr 7) = ∑ u ∈ R k, enL M E u) (hy : ∀ v ∈ R (k+1), v y = d y) : ∃ σ, ex M (passB y I E) ρ σ := by
  classical
  set P := ∑ u ∈ R k, enL M E u with hPd
  have hPM : P < M := by have := (h.pcap k (le_refl (R k))).1; omega
  have hce := count_edges h k
  obtain ⟨τ, h1, hi, hq⟩ := enum_complete (body := ex M (bodyB y I E)) (cur := fun τ => code M I (getV τ 2)) (g := code M I)
    (S := R (k+1)) h.inj
    (Inv := fun V τ => IB M I d k c P V τ ∧ τ (ctr 8) = ∑ v ∈ V, (pb M E (R k) v).card)
    (by
      rintro V τ f hV ⟨hi, hq⟩ hf hfV hc
      have h4 := h.ok hf
      have h5 := (h.pcap (k+1) hV).2
      have h6 := Finset.sum_le_sum_of_subset (f := fun v => (pb M E (R k) v).card) (Finset.insert_subset hf hV)
      rw [Finset.sum_insert hfV] at h6
      obtain ⟨τ', h7, h8⟩ := inner_complete h (inner_start hi h4.1 h4.2 h5) (by simp) hf (by omega)
      refine ⟨τ', (bodyB_split h y hi).2 ⟨f, h4.1, h4.2, hc, hy f hf, h5, h7⟩, ⟨⟨h8.toFx, h8.h7, ?_⟩, ?_⟩, by simp only [h8.h2]⟩
      · rw [h8.h3, Finset.card_insert_of_notMem hfV]
      · rw [h8.h8, Finset.sum_insert hfV]; omega)
    _ ∅ _ (Finset.empty_subset _) rfl ⟨passB_start hF hP, by simp⟩
    (by
      intro u hu
      show code M I (getV _ 2) < _
      rw [getV_setV, if_pos rfl, code_zero]; exact h.pos _ u (Finset.mem_sdiff.1 hu).1)
  refine ⟨τ, _, ex_clr.2 rfl, _, ex_clr.2 rfl, _,
    (clV_iff (Ok.up (Ok.up hF.ok (by omega) (by omega)) (by omega) (by omega))).2 rfl, τ, h1, ?_⟩
  rw [ex_eq1 (by simp) (by simp) (by simp) hi.ok.t0 (hi.ok.bd _) (hi.ok.bd _)]
  exact ⟨by rw [hi.h7, hq, hPd, hce], rfl⟩

/-! The whole check -/

def cnt1 (y : κ) (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) := seq (passA I E) (passB y I E)

/-- Check that every vector reachable from vector 0 agrees with it at `y`. -/
def check (y : κ) (I : List κ) (E : List (Ops κ)) : Prog (Rg κ) :=
  seq (clr (ctr 2)) (seq (inc (ctr 2)) (seq (clr (ctr 4)) (seq
    (rep (seq (cnt1 y I E) (seq (cp1 (ctr 0) (ctr 3) (ctr 2)) (inc (ctr 4)))))
    (seq (cnt1 y I E) (eq1 (ctr 0) (ctr 3) (ctr 2))))))

lemma cnt1_sound (h : Ctx M I E d R) (y : κ) {k : ℕ} {ρ σ : Rg κ → ℕ} (hF : Fx M I d k (R k).card ρ)
    (hx : ex M (cnt1 y I E) ρ σ) :
    Fx M I d k (R k).card σ ∧ σ (ctr 3) = (R (k+1)).card ∧ ∀ v ∈ R (k+1), v y = d y := by
  obtain ⟨τ, h1, h2⟩ := hx
  have h3 := passA_sound h hF h1
  exact passB_sound h y h3.toFx h3.hp h2

lemma cnt1_complete (h : Ctx M I E d R) (y : κ) {k : ℕ} {ρ : Rg κ → ℕ} (hF : Fx M I d k (R k).card ρ)
    (hy : ∀ v ∈ R (k+1), v y = d y) : ∃ σ, ex M (cnt1 y I E) ρ σ := by
  obtain ⟨τ, h1⟩ := passA_complete h hF
  have h3 := passA_sound h hF h1
  obtain ⟨σ, h2⟩ := passB_complete h y h3.toFx h3.hp hy
  exact ⟨σ, τ, h1, h2⟩

lemma layer_zero (h : Ctx M I E d R) : (R 0).card = 1 := by
  have : R 0 = {d} := by ext v; rw [h.hR]; simp [Wk]
  rw [this, Finset.card_singleton]

lemma check_start (h : Ctx M I E d R) {ρ : Rg κ → ℕ} (hok : Ok M I ρ) (h0 : getV ρ 0 = d) (hM : 0 < M) :
    Fx M I d 0 (R 0).card (up (up ρ (ctr 2) 1) (ctr 4) 0) := by
  rw [layer_zero h]
  exact ⟨Ok.up (hok.up (by omega) (by omega)) (by omega) (by omega), by simp [h0], by simp, by simp⟩

lemma check_next {k c c' : ℕ} {ρ : Rg κ → ℕ} (hF : Fx M I d k c ρ) (h3 : ρ (ctr 3) = c') (hk : k < M) :
    Fx M I d (k+1) c' (up (up ρ (ctr 2) c') (ctr 4) (k+1)) := by
  refine ⟨Ok.up (hF.ok.up (by omega) ?_) (by omega) (by omega), by simp [hF.h0], by simp, by simp⟩
  rw [← h3]; exact hF.ok.bd _

lemma check_sound (h : Ctx M I E d R) (y : κ) (hid : ∀ k, R k ⊆ R (k+1)) {ρ σ : Rg κ → ℕ} (hok : Ok M I ρ)
    (h0 : getV ρ 0 = d) (hx : ex M (check y I E) ρ σ) :
    getV σ 0 = d ∧ ∀ k, ∀ v ∈ R k, v y = d y := by
  obtain ⟨_, h1, _, h2, _, h3, τ, h4, τ2, h5, h6⟩ := hx
  obtain rfl := ex_clr.1 h1
  obtain ⟨h7, rfl⟩ := ex_inc.1 h2
  obtain rfl := ex_clr.1 h3
  rw [up_same, up_up] at h4
  have hs := check_start h hok h0 (by omega)
  have : ∃ k, Fx M I d k (R k).card τ := by
    clear h5 h6
    induction h4 with
    | refl => exact ⟨0, hs⟩
    | tail _ hb ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨a, h8, b, h9, h10⟩ := hb
      obtain ⟨h11, h12, -⟩ := cnt1_sound h y hk h8
      rw [ex_cp1 (by simp) (by simp) (by simp) h11.ok.t0 (h11.ok.bd _)] at h9
      subst h9
      obtain ⟨h13, rfl⟩ := ex_inc.1 h10
      simp only [up_ctr, h11.hk] at h13 ⊢
      exact ⟨k+1, by simpa [h12] using check_next h11 h12 (by simpa using h13)⟩
  obtain ⟨k, hk⟩ := this
  obtain ⟨h11, h12, h13⟩ := cnt1_sound h y hk h5
  rw [ex_eq1 (by simp) (by simp) (by simp) h11.ok.t0 (h11.ok.bd _) (h11.ok.bd _)] at h6
  obtain ⟨h14, rfl⟩ := h6
  rw [h12, h11.hc] at h14
  have heq : R k = R (k+1) := Finset.eq_of_subset_of_card_le (hid k) (by omega)
  have hall : ∀ j, R (k + j) = R k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [heq]
      ext v
      rw [show k + (j+1) = (k+j)+1 by omega, h.hR, h.hR]
      simp only [Wk, ← h.hR, ih]
  refine ⟨h11.h0, fun j v hv => ?_⟩
  have hmono : ∀ i, R j ⊆ R (j + i) := by
    intro i; induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (hid _)
  have h15 := hmono k hv
  rw [add_comm, hall, heq] at h15
  exact h13 v h15

lemma check_complete (h : Ctx M I E d R) (y : κ) (hid : ∀ k, R k ⊆ R (k+1)) {ρ : Rg κ → ℕ} (hok : Ok M I ρ)
    (h0 : getV ρ 0 = d) (hy : ∀ k, ∀ v ∈ R k, v y = d y) : ∃ σ, ex M (check y I E) ρ σ := by
  have hM : 0 < M := by have := h.cap 0; omega
  -- some layer equals the next one
  have hcard : ∀ k, (R k).card < M := fun k => (h.pcap k le_rfl).2
  have hst : ∃ k < M, R k = R (k+1) := by
    by_contra hne
    push Not at hne
    have : ∀ k ≤ M, k ≤ (R k).card := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hid k, hne k (by omega)⟩)
        omega
    have h1 := this M le_rfl
    have h2 := hcard M
    omega
  obtain ⟨K, hK, heq⟩ := hst
  have hs := check_start h hok h0 hM
  have loop : ∀ k ≤ K, ∃ τ, ex M (rep (seq (cnt1 y I E) (seq (cp1 (ctr 0) (ctr 3) (ctr 2)) (inc (ctr 4)))))
      (up (up ρ (ctr 2) 1) (ctr 4) 0) τ ∧ Fx M I d k (R k).card τ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨_, .refl, hs⟩
    | succ k ih =>
      intro hk
      obtain ⟨τ, h1, h2⟩ := ih (by omega)
      obtain ⟨a, h3⟩ := cnt1_complete h y h2 (hy (k+1))
      obtain ⟨h4, h5, -⟩ := cnt1_sound h y h2 h3
      refine ⟨_, Relation.ReflTransGen.tail h1 ⟨a, h3, _, (ex_cp1 (by simp) (by simp) (by simp) h4.ok.t0 (h4.ok.bd _)).2 rfl,
        ex_inc.2 ⟨by simp [h4.hk]; omega, rfl⟩⟩, ?_⟩
      simpa [h4.hk, h5] using check_next h4 h5 (by omega)
  obtain ⟨τ, h1, h2⟩ := loop K le_rfl
  obtain ⟨a, h3⟩ := cnt1_complete h y h2 (hy (K+1))
  obtain ⟨h4, h5, -⟩ := cnt1_sound h y h2 h3
  refine ⟨a, _, ex_clr.2 rfl, _, ex_inc.2 ⟨by rw [up_same]; omega, rfl⟩, _, ex_clr.2 rfl, τ, by rw [up_same, up_up]; exact h1, a, h3, ?_⟩
  rw [ex_eq1 (by simp) (by simp) (by simp) h4.ok.t0 (h4.ok.bd _) (h4.ok.bd _)]
  exact ⟨by rw [h5, h4.hc, heq], rfl⟩

end HK
end CH

namespace CH
section HL
open Prog Rg OMA.S_counting_molecules_halting_versus_stable
open scoped BigOperators
variable {M : ℕ}

/-! Program sizes -/
section Size
variable {κ ι : Type}

@[simp] lemma size_cp1 (t r a : ι) : (cp1 t r a).size = 20 := rfl
@[simp] lemma size_eq1 (t r a : ι) : (eq1 t r a).size = 19 := rfl
@[simp] lemma size_clr (r : ι) : (clr r).size = 4 := rfl
@[simp] lemma size_mv1 (r a : ι) : (mv1 r a).size = 6 := rfl
@[simp] lemma size_fl (t : ι) : (fl t).size = 3 := rfl

lemma size_seqs {α : Type} (l : List α) (f : α → Prog ι) (c : ℕ) (h : ∀ a ∈ l, (f a).size ≤ c) :
    (seqs (l.map f)).size ≤ (c + 1) * l.length + 1 := by
  induction l with
  | nil => simp [seqs, Prog.size]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, seqs, Prog.size, List.length_cons]
    rw [mul_add]; omega

lemma size_act (a : ℕ) (l : Ops κ) : (act a l).size ≤ 2 * l.length + 1 :=
  size_seqs l _ 1 (by rintro ⟨b, i⟩ _; cases b <;> simp [opP, Prog.size])

lemma size_und (a : ℕ) (l : Ops κ) : (und a l).size ≤ 6 * l.length + 3 := by
  induction l with
  | nil => simp [und]
  | cons o l ih => obtain ⟨b, i⟩ := o; cases b <;> simp only [und, Prog.size, List.length_cons] <;> omega

lemma size_lx (a : ℕ) (l : List κ) : (lx a l).size ≤ 13 * l.length + 3 := by
  induction l with
  | nil => simp [lx]
  | cons o l ih => simp only [lx, Prog.size, List.length_cons, size_clr]; omega

lemma size_disp {α : Type} (r : Rg κ) (l : List α) (f : α → Prog (Rg κ)) (c : ℕ) (h : ∀ a ∈ l, (f a).size ≤ c) :
    (disp r (l.map f)).size ≤ (c + 5) * l.length + 3 := by
  induction l with
  | nil => simp [disp]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, disp, Prog.size, List.length_cons]
    rw [mul_add]; omega

lemma size_alts {α : Type} (l : List α) (f : α → Prog (Rg κ)) (c : ℕ) (h : ∀ a ∈ l, (f a).size ≤ c) :
    (alts (l.map f)).size ≤ (c + 1) * l.length + 3 := by
  induction l with
  | nil => simp [alts]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, alts, Prog.size, List.length_cons]
    rw [mul_add]; omega

lemma size_ce (a : ℕ) (E : List (Ops κ)) (h : ∀ l ∈ E, l.length ≤ 8) : (ce a E).size ≤ 100 * E.length + 1 := by
  induction E with
  | nil => simp [ce, Prog.size]
  | cons l E ih =>
    have h1 := h l (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    have h3 := size_act a l
    have h4 := size_act a (rv l)
    have h5 := size_und a l
    have h6 : (rv l).length = l.length := by simp [rv]
    simp only [ce, Prog.size, List.length_cons]
    omega

lemma size_check (y : κ) (I : List κ) (E : List (Ops κ)) (h : ∀ l ∈ E, l.length ≤ 8) :
    (check y I E).size ≤ 2000 * (I.length + E.length) + 2000 := by
  have a1 := size_seqs I (fun i => cp1 (ctr 0) (vec 0 i) (vec 4 i)) 20 (fun _ _ => le_rfl)
  have a2 := size_seqs I (fun i => cp1 (ctr 0) (vec 2 i) (vec 3 i)) 20 (fun _ _ => le_rfl)
  have a3 := size_seqs I (fun i => eq1 (ctr 0) (vec 4 i) (vec 1 i)) 19 (fun _ _ => le_rfl)
  have a4 := size_seqs I (fun i => eq1 (ctr 0) (vec 4 i) (vec 3 i)) 19 (fun _ _ => le_rfl)
  have a5 := size_seqs I (fun i => clr (vec 1 i)) 4 (fun _ _ => le_rfl)
  have a6 := size_seqs I (fun i => clr (vec 2 i)) 4 (fun _ _ => le_rfl)
  have a7 := size_alts E (act 4) 17 (fun l hl => (size_act 4 l).trans (by have := h l hl; omega))
  have a8 := size_disp (ctr 10) E (fun l => act 3 (rv l)) 17
    (fun l hl => (size_act 3 (rv l)).trans (by have := h l hl; simp [rv]; omega))
  have a9 := size_lx 1 I
  have a10 := size_lx 2 I
  have a11 := size_ce 1 E h
  simp only [check, cnt1, passA, passB, bodyA, bodyB, pair, inK, stp, cpV, eqV, clV, Prog.size, size_cp1, size_eq1, size_clr] at *
  omega
end Size

/-! Programs with a guaranteed result -/

def Det {ι : Type} (M : ℕ) (p : Prog ι) (ρ : ι → ℕ) (Q : (ι → ℕ) → Prop) : Prop :=
  (∃ σ, ex M p ρ σ) ∧ ∀ σ, ex M p ρ σ → Q σ

lemma Det.seq {ι : Type} {p q : Prog ι} {ρ : ι → ℕ} {Q S : (ι → ℕ) → Prop} (h : Det M p ρ Q)
    (h' : ∀ τ, Q τ → Det M q τ S) : Det M (Prog.seq p q) ρ S := by
  obtain ⟨⟨τ, h1⟩, h2⟩ := h
  obtain ⟨⟨σ, h3⟩, -⟩ := h' τ (h2 τ h1)
  refine ⟨⟨σ, τ, h1, h3⟩, ?_⟩
  rintro σ ⟨τ, h4, h5⟩
  exact (h' τ (h2 τ h4)).2 σ h5

lemma Det.of_iff {ι : Type} {p : Prog ι} {ρ ρ' : ι → ℕ} {Q : (ι → ℕ) → Prop} (h : ∀ σ, ex M p ρ σ ↔ σ = ρ') (hQ : Q ρ') :
    Det M p ρ Q := ⟨⟨ρ', (h _).2 rfl⟩, fun σ hs => by rw [h] at hs; subst hs; exact hQ⟩

section Square
variable {κ : Type} {I : List κ}

/-- Square counter 1. -/
def sqr : Prog (Rg κ) :=
  seq (cp1 (ctr 0) (ctr 1) (ctr 11)) (seq (clr (ctr 12)) (seq (clr (ctr 13))
    (seq (rep (seq (dec (ctr 11)) (seq (cp1 (ctr 0) (ctr 1) (ctr 13)) (mv1 (ctr 13) (ctr 12)))))
      (seq (zr (ctr 11)) (cp1 (ctr 0) (ctr 12) (ctr 1))))))

/-- Counter 1 holds `b`, vector 0 is zero. -/
def QB (M : ℕ) (I : List κ) (b : ℕ) (ρ : Rg κ → ℕ) : Prop := Ok M I ρ ∧ ρ (ctr 1) = b ∧ getV ρ 0 = fun _ => 0

lemma sqr_det {b : ℕ} {ρ : Rg κ → ℕ} (h : QB M I b ρ) (hb : b * b ≤ M) : Det M sqr ρ (QB M I (b * b)) := by
  obtain ⟨hok, h1, h0⟩ := h
  have hbM : b ≤ M := h1 ▸ hok.bd _
  set F : ℕ → Rg κ → ℕ := fun k => up (up (up ρ (ctr 11) (b - k)) (ctr 12) (k * b)) (ctr 13) 0 with hF
  have hkb : ∀ k ≤ b, k * b ≤ M := fun k hk => (Nat.mul_le_mul_right b hk).trans hb
  have hFo : ∀ k ≤ b, Ok M I (F k) := fun k hk =>
    Ok.up (Ok.up (hok.up (by omega) (by omega)) (by omega) (hkb k hk)) (by omega) (by omega)
  have loop := fun τ => loop_iff (M := M) (p := seq (dec (ctr 11)) (seq (cp1 (ctr 0) (ctr 1) (ctr 13)) (mv1 (ctr 13) (ctr 12))))
    (ρ := F 0) (σ := τ) F b rfl (by
      intro k hk τ
      have hko := hFo k hk
      have e0 : F k (ctr 11) = b - k := by simp [hF]
      have hk1 : Ok M I (up (F k) (ctr 11) (b - k - 1)) := hko.up (by omega) (by omega)
      have e1 : ∀ σ, ex M (cp1 (ctr 0) (ctr 1) (ctr 13)) (up (F k) (ctr 11) (b - k - 1)) σ ↔
          σ = up (up (F k) (ctr 11) (b - k - 1)) (ctr 13) b := by
        intro σ
        rw [ex_cp1 (by simp) (by simp) (by simp) hk1.t0 (hk1.bd _)]
        simp [hF, h1]
      simp only [ex_seq, ex_dec, e0]
      constructor
      · rintro ⟨_, ⟨h2, rfl⟩, _, h3, h4⟩
        rw [e1] at h3; subst h3
        have h5 := hkb (k+1) (by omega)
        rw [Nat.succ_mul] at h5
        rw [ex_mv1 (by simp) (by simp [hF]; exact h5)] at h4
        refine ⟨by omega, ?_⟩
        rw [h4]
        funext r; simp only [hF, up]; split_ifs <;> simp_all <;> first | omega | (rw [Nat.succ_mul]) | ring
      · rintro ⟨h2, rfl⟩
        have h5 := hkb (k+1) (by omega)
        rw [Nat.succ_mul] at h5
        refine ⟨_, ⟨by omega, rfl⟩, _, (e1 _).2 rfl, ?_⟩
        rw [ex_mv1 (by simp) (by simp [hF]; exact h5)]
        funext r; simp only [hF, up]; split_ifs <;> simp_all <;> first | omega | (rw [Nat.succ_mul]) | ring)
  have a1 := hok.up (c := 11) (x := b) (by omega) hbM
  refine Det.of_iff (ρ' := up (F b) (ctr 1) (b * b)) ?_ ?_
  · intro σ
    simp only [sqr, ex_seq, ex_clr, ex_zr]
    have e1 : ∀ σ, ex M (cp1 (ctr 0) (ctr 1) (ctr 11)) ρ σ ↔ σ = up ρ (ctr 11) b := by
      intro σ; rw [ex_cp1 (by simp) (by simp) (by simp) hok.t0 (hok.bd _), h1]
    simp only [e1, exists_eq_left]
    have e2 : up (up (up ρ (ctr 11) b) (ctr 12) 0) (ctr 13) 0 = F 0 := by simp [hF]
    rw [e2]
    have e3 : ∀ σ, ex M (cp1 (ctr 0) (ctr 12) (ctr 1)) (F b) σ ↔ σ = up (F b) (ctr 1) (b * b) := by
      intro σ
      rw [ex_cp1 (by simp) (by simp) (by simp) (hFo b le_rfl).t0 ((hFo b le_rfl).bd _)]
      simp [hF]
    constructor
    · rintro ⟨τ, h2, _, ⟨h3, rfl⟩, h4⟩
      obtain ⟨k, hk, rfl⟩ := (loop _).1 h2
      have : k = b := by simp [hF] at h3; omega
      subst this; exact (e3 _).1 h4
    · rintro rfl
      exact ⟨F b, (loop _).2 ⟨b, le_rfl, rfl⟩, _, ⟨by simp [hF], rfl⟩, (e3 _).2 rfl⟩
  · exact ⟨(hFo b le_rfl).up (by omega) hb, by simp, by simp [hF, h0]⟩

def pw : ℕ → Prog (Rg κ)
  | 0 => sk
  | m+1 => seq (pw m) sqr

lemma pw_det (m : ℕ) {b : ℕ} {ρ : Rg κ → ℕ} (h : QB M I b ρ) (hb0 : 0 < b) (hb : b ^ 2 ^ m ≤ M) :
    Det M (pw m) ρ (QB M I (b ^ 2 ^ m)) := by
  induction m with
  | zero => exact Det.of_iff (ρ' := ρ) (fun σ => Iff.rfl) (by simpa using h)
  | succ m ih =>
    have e : b ^ 2 ^ (m+1) = b ^ 2 ^ m * b ^ 2 ^ m := by rw [← pow_add]; congr 1; ring
    rw [e] at hb ⊢
    have h1 : b ^ 2 ^ m ≤ M := (Nat.le_mul_of_pos_left _ (by positivity)).trans hb
    exact (ih h1).seq (fun τ hτ => sqr_det hτ hb)

lemma size_pw (m : ℕ) : (pw (κ := κ) m).size ≤ 100 * m + 1 := by
  induction m with
  | zero => simp [pw, Prog.size]
  | succ m ih => simp only [pw, Prog.size, sqr, size_cp1, size_clr, size_mv1]; omega
end Square

/-! The graph of the network -/
section Net
variable {s : ℕ}

noncomputable def toL (f : Fin s → ℕ) : List (Fin s) := (Finset.univ.toList).flatMap fun X => List.replicate (f X) X

lemma toL_len (f : Fin s → ℕ) : (toL f).length = ∑ X, f X := by
  simp [toL, List.length_flatMap]

lemma toL_count (f : Fin s → ℕ) (X : Fin s) : (toL f).count X = f X := by
  have key : ∀ l : List (Fin s), l.Nodup → (l.flatMap fun X => List.replicate (f X) X).count X = if X ∈ l then f X else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
      rw [List.flatMap_cons, List.count_append, ih h2, List.count_replicate]
      by_cases ha : X = a
      · subst ha; simp [h1]
      · have : ¬ a = X := fun h => ha h.symm
        simp [ha, this]
  rw [toL, key _ (Finset.nodup_toList _)]; simp

/-- A state together with the free room. -/
def enc (c : Fin s → ℕ) (sl : ℕ) : Option (Fin s) → ℕ
  | none => sl
  | some X => c X

lemma enc_inj {c c' : Fin s → ℕ} {a a' : ℕ} (h : enc c a = enc c' a') : c = c' ∧ a = a' :=
  ⟨funext fun X => congrFun h (some X), congrFun h none⟩

def rop (l : List (Fin s)) : Ops (Option (Fin s)) := l.flatMap fun X => [(false, some X), (true, none)]
def pop (l : List (Fin s)) : Ops (Option (Fin s)) := l.flatMap fun X => [(false, none), (true, some X)]
noncomputable def ops (ρ : Reaction s) : Ops (Option (Fin s)) := rop (toL ρ.reac) ++ pop (toL ρ.prod)

lemma up_some (c : Fin s → ℕ) (sl : ℕ) (X : Fin s) (a : ℕ) : up (enc c sl) (some X) a = enc (up c X a) sl := by
  funext i; cases i <;> simp [up, enc]
lemma up_none (c : Fin s → ℕ) (sl a : ℕ) : up (enc c sl) none a = enc c a := by
  funext i; cases i <;> simp [up, enc]

lemma sum_up (c : Fin s → ℕ) (X : Fin s) (a : ℕ) : ∑ Z, up c X a Z + c X = ∑ Z, c Z + a := by
  classical
  have h1 : ∑ Z, up c X a Z = a + ∑ Z ∈ Finset.univ.erase X, c Z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ X), up_same]
    congr 1
    exact Finset.sum_congr rfl fun Z hZ => up_ne _ _ (Finset.ne_of_mem_erase hZ)
  have h2 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ X)
  omega

lemma run_rop (l : List (Fin s)) : ∀ (c : Fin s → ℕ) (sl : ℕ) (v : Option (Fin s) → ℕ), sl + ∑ X, c X < M →
    (Run M (rop l) (enc c sl) v ↔ (∀ X, l.count X ≤ c X) ∧ v = enc (fun X => c X - l.count X) (sl + l.length)) := by
  induction l with
  | nil => intro c sl v _; simp [rop, Run]
  | cons Y l ih =>
    intro c sl v hM
    have e : rop (Y :: l) = (false, some Y) :: (true, none) :: rop l := by simp [rop]
    rw [e]
    simp only [Run, up_some, up_none]
    have h1 := sum_up c Y (c Y - 1)
    change (0 < c Y ∧ sl < M ∧ Run M (rop l) (enc (up c Y (c Y - 1)) (sl + 1)) v) ↔ _
    by_cases h0 : 0 < c Y
    · rw [ih _ _ _ (by omega)]
      have e1 : (∀ X, l.count X ≤ up c Y (c Y - 1) X) ↔ ∀ X, (Y :: l).count X ≤ c X := by
        refine forall_congr' fun X => ?_
        by_cases hX : X = Y
        · subst hX; rw [up_same, List.count_cons_self]; omega
        · rw [up_ne _ _ hX, List.count_cons_of_ne (Ne.symm hX)]
      have e2 : enc (fun X => up c Y (c Y - 1) X - l.count X) (sl + 1 + l.length) =
          enc (fun X => c X - (Y :: l).count X) (sl + (Y :: l).length) := by
        congr 1
        · funext X
          by_cases hX : X = Y
          · subst hX; rw [up_same, List.count_cons_self]; omega
          · rw [up_ne _ _ hX, List.count_cons_of_ne (Ne.symm hX)]
        · simp; omega
      rw [e1, e2]
      constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨h0, by omega, h⟩
    · constructor
      · rintro ⟨h, -⟩; exact absurd h h0
      · rintro ⟨h, -⟩; have := h Y; rw [List.count_cons_self] at this; omega

lemma run_pop (l : List (Fin s)) : ∀ (c : Fin s → ℕ) (sl : ℕ) (v : Option (Fin s) → ℕ), sl + ∑ X, c X < M →
    (Run M (pop l) (enc c sl) v ↔ l.length ≤ sl ∧ v = enc (fun X => c X + l.count X) (sl - l.length)) := by
  induction l with
  | nil => intro c sl v _; simp [pop, Run]
  | cons Y l ih =>
    intro c sl v hM
    have e : pop (Y :: l) = (false, none) :: (true, some Y) :: pop l := by simp [pop]
    rw [e]
    simp only [Run, up_some, up_none]
    have h1 := sum_up c Y (c Y + 1)
    have hY : c Y ≤ ∑ X, c X := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y)
    change (0 < sl ∧ c Y < M ∧ Run M (pop l) (enc (up c Y (c Y + 1)) (sl - 1)) v) ↔ _
    by_cases h0 : 0 < sl
    · rw [ih _ _ _ (by omega)]
      have e2 : enc (fun X => up c Y (c Y + 1) X + l.count X) (sl - 1 - l.length) =
          enc (fun X => c X + (Y :: l).count X) (sl - (Y :: l).length) := by
        congr 1
        · funext X
          by_cases hX : X = Y
          · subst hX; rw [up_same, List.count_cons_self]; omega
          · rw [up_ne _ _ hX, List.count_cons_of_ne (Ne.symm hX)]
        · simp; omega
      rw [e2, List.length_cons]
      constructor
      · rintro ⟨-, -, h, h'⟩; exact ⟨by omega, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h0, by omega, by omega, h'⟩
    · constructor
      · rintro ⟨h, -⟩; exact absurd h h0
      · rintro ⟨h, -⟩; rw [List.length_cons] at h; omega

lemma run_ops (ρ : Reaction s) (c : Fin s → ℕ) (sl : ℕ) (v : Option (Fin s) → ℕ) (hM : sl + ∑ X, c X < M) :
    Run M (ops ρ) (enc c sl) v ↔ ∃ c' sl', v = enc c' sl' ∧ ρ.reac ≤ c ∧ c' = c - ρ.reac + ρ.prod ∧
      sl' + ∑ X, c' X = sl + ∑ X, c X := by
  have hsum : ρ.reac ≤ c → ∑ X, (c - ρ.reac) X + ∑ X, ρ.reac X = ∑ X, c X := by
    intro h
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => Nat.sub_add_cancel (h X)
  have hsum2 : ∑ X, (c - ρ.reac + ρ.prod) X = ∑ X, (c - ρ.reac) X + ∑ X, ρ.prod X := by
    rw [← Finset.sum_add_distrib]; rfl
  have mid : ρ.reac ≤ c → (Run M (pop (toL ρ.prod)) (enc (c - ρ.reac) (sl + ∑ X, ρ.reac X)) v ↔
      ∑ X, ρ.prod X ≤ sl + ∑ X, ρ.reac X ∧ v = enc (c - ρ.reac + ρ.prod) (sl + ∑ X, ρ.reac X - ∑ X, ρ.prod X)) := by
    intro h
    rw [run_pop _ _ _ _ (by have := hsum h; omega), toL_len]
    simp only [toL_count]; rfl
  rw [ops, run_append]
  simp only [run_rop _ _ _ _ hM, toL_count, toL_len]
  constructor
  · rintro ⟨w, ⟨h1, rfl⟩, h2⟩
    obtain ⟨h3, rfl⟩ := (mid h1).1 h2
    have := hsum h1
    exact ⟨_, _, rfl, h1, rfl, by rw [hsum2]; omega⟩
  · rintro ⟨c', sl', rfl, h1, rfl, h2⟩
    have := hsum h1
    rw [hsum2] at h2
    refine ⟨_, ⟨h1, rfl⟩, (mid h1).2 ⟨by omega, ?_⟩⟩
    congr 1; omega

noncomputable def Es (N : CRN s) : List (Ops (Option (Fin s))) := [] :: N.reactions.map ops

lemma stp_net (N : CRN s) (c : Fin s → ℕ) (sl : ℕ) (v : Option (Fin s) → ℕ) (hM : sl + ∑ X, c X < M) :
    Stp M (Es N) (enc c sl) v ↔ v = enc c sl ∨ ∃ c' sl', v = enc c' sl' ∧ N.Step c c' ∧
      sl' + ∑ X, c' X = sl + ∑ X, c X := by
  simp only [Stp, Es, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨l, rfl | ⟨ρ, hρ, rfl⟩, h⟩
    · exact Or.inl h
    · obtain ⟨c', sl', h1, h2, h3, h4⟩ := (run_ops ρ c sl v hM).1 h
      exact Or.inr ⟨c', sl', h1, ⟨ρ, hρ, h2, h3⟩, h4⟩
  · rintro (rfl | ⟨c', sl', h1, ⟨ρ, hρ, h2, h3⟩, h4⟩)
    · exact ⟨[], Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨ρ, hρ, rfl⟩, (run_ops ρ c sl v hM).2 ⟨c', sl', h1, h2, h3, h4⟩⟩

/-- Reachability within `T` molecules. -/
abbrev BR (N : CRN s) (T : ℕ) : (Fin s → ℕ) → (Fin s → ℕ) → Prop :=
  Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ T)

lemma stps_net (N : CRN s) {c : Fin s → ℕ} {sl T : ℕ} (hT : sl + ∑ X, c X = T) (hM : T < M) (v : Option (Fin s) → ℕ) :
    Relation.ReflTransGen (Stp M (Es N)) (enc c sl) v ↔ ∃ c' sl', v = enc c' sl' ∧ sl' + ∑ X, c' X = T ∧ BR N T c c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨c, sl, rfl, hT, .refl⟩
    | tail _ h ih =>
      obtain ⟨c', sl', rfl, h1, h2⟩ := ih
      rcases (stp_net N c' sl' _ (by omega)).1 h with rfl | ⟨c2, sl2, rfl, h3, h4⟩
      · exact ⟨c', sl', rfl, h1, h2⟩
      · exact ⟨c2, sl2, rfl, by omega, h2.tail ⟨h3, by omega⟩⟩
  · rintro ⟨c', sl', rfl, h1, h2⟩
    induction h2 generalizing sl' with
    | refl => obtain rfl : sl' = sl := by omega
              exact .refl
    | @tail a b _ h ih =>
      have h3 : ∑ X, a X ≤ T := by
        rename_i h4
        rcases Relation.ReflTransGen.cases_tail h4 with rfl | ⟨_, _, h5⟩
        · omega
        · exact h5.2
      refine (ih (T - ∑ X, a X) (by omega)).tail ?_
      exact (stp_net N a _ _ (by omega)).2 (Or.inr ⟨b, sl', rfl, h.1, by omega⟩)

lemma wk_iff {κ : Type} {E : List (Ops κ)} {d v : κ → ℕ} : (∃ k, Wk M E d k v) ↔ Relation.ReflTransGen (Stp M E) d v := by
  constructor
  · rintro ⟨k, h⟩
    induction k generalizing v with
    | zero => obtain rfl : v = d := h; exact .refl
    | succ k ih => obtain ⟨u, h1, h2⟩ := h; exact (ih h1).tail h2
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih => obtain ⟨k, hk⟩ := ih; exact ⟨k+1, _, hk, h⟩

noncomputable def Is (N : CRN s) : List (Option (Fin s)) :=
  none :: ((N.leader :: N.Y :: N.reactions.flatMap fun ρ => toL ρ.reac ++ toL ρ.prod).dedup.map some)

lemma Is_nd (N : CRN s) : (Is N).Nodup := by
  rw [Is, List.nodup_cons]
  exact ⟨by simp, (List.nodup_dedup _).map (Option.some_injective _)⟩

lemma Is_len (N : CRN s) (hN : ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) :
    (Is N).length ≤ 4 * N.reactions.length + 3 := by
  have h1 : ∀ L : List (Reaction s), (∀ ρ ∈ L, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
      (L.flatMap fun ρ => toL ρ.reac ++ toL ρ.prod).length ≤ 4 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons ρ L ih =>
      intro h
      have h2 := h ρ (by simp)
      have h3 := ih (fun ρ hρ => h ρ (by simp [hρ]))
      rw [List.flatMap_cons, List.length_append, List.length_append, toL_len, toL_len, List.length_cons]
      omega
  have h2 := h1 _ hN
  have h3 := (List.dedup_sublist (N.leader :: N.Y :: N.reactions.flatMap fun ρ => toL ρ.reac ++ toL ρ.prod)).length_le
  simp only [Is, List.length_cons, List.length_map] at h3 ⊢
  omega

lemma Es_mem (N : CRN s) : ∀ l ∈ Es N, ∀ o ∈ l, o.2 ∈ Is N := by
  intro l hl o ho
  simp only [Es, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨ρ, hρ, rfl⟩
  · simp at ho
  · have key : ∀ X, X ∈ toL ρ.reac ∨ X ∈ toL ρ.prod → some X ∈ Is N := by
      intro X hX
      refine List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_dedup.2 ?_))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append.2 hX⟩))
    have hn : (none : Option (Fin s)) ∈ Is N := by simp [Is]
    simp only [ops, rop, pop, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ⟨X, hX, rfl | rfl⟩ | ⟨X, hX, rfl | rfl⟩
    · exact key X (Or.inl hX)
    · exact hn
    · exact hn
    · exact key X (Or.inr hX)

lemma Es_len (N : CRN s) (hN : ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) : ∀ l ∈ Es N, l.length ≤ 8 := by
  intro l hl
  simp only [Es, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨ρ, hρ, rfl⟩
  · simp
  · have h := hN ρ hρ
    have h1 : ∀ l : List (Fin s), (rop l).length = 2 * l.length ∧ (pop l).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp [rop, pop]
      | cons a l ih => simp only [rop, pop, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
    rw [ops, List.length_append, (h1 _).1, (h1 _).2, toL_len, toL_len]; omega

lemma code_pos {κ : Type} {I : List κ} {u : κ → ℕ} {i : κ} (hi : i ∈ I) (h : 0 < u i) : 0 < code M I u := by
  induction I with
  | nil => simp at hi
  | cons j l ih =>
    simp only [code]
    rcases List.mem_cons.1 hi with rfl | hi
    · omega
    · have := ih hi
      have : 0 < (M + 1) * code M l u := Nat.mul_pos (by omega) this
      omega

open Classical in
/-- Layers of the reachable set, as finite sets. -/
noncomputable def Rs (M T : ℕ) (N : CRN s) (d : Option (Fin s) → ℕ) (k : ℕ) : Finset (Option (Fin s) → ℕ) :=
  (Fintype.piFinset fun i => if i ∈ Is N then Finset.range (T + 1) else {0}).filter (Wk M (Es N) d k)

lemma ctx_net (N : CRN s) (hN : ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) {c : Fin s → ℕ} {sl T : ℕ}
    (hT : sl + ∑ X, c X = T) (hT0 : 0 < T) (hs : ∀ X, some X ∉ Is N → c X = 0)
    (hcap : (T + 1) ^ (4 * N.reactions.length + 3) * (N.reactions.length + 2) + N.reactions.length + 1 < M) (hT8 : T + 8 ≤ M) :
    Ctx M (Is N) (Es N) (enc c sl) (Rs M T N (enc c sl)) := by
  classical
  have hn : (none : Option (Fin s)) ∈ Is N := by simp [Is]
  have hle : ∀ (c' : Fin s → ℕ) sl', sl' + ∑ X, c' X = T → ∀ i, enc c' sl' i ≤ T := by
    intro c' sl' h i
    cases i with
    | none => simp only [enc]; omega
    | some X =>
      have : c' X ≤ ∑ X, c' X := Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
      simp only [enc]; omega
  have hd : (∀ i, enc c sl i ≤ M) ∧ ∀ i ∉ Is N, enc c sl i = 0 := by
    refine ⟨fun i => (hle c sl hT i).trans (by omega), fun i hi => ?_⟩
    cases i with
    | none => exact absurd hn hi
    | some X => exact hs X hi
  have wk : ∀ k v, Wk M (Es N) (enc c sl) k v → ∃ c' sl', v = enc c' sl' ∧ sl' + ∑ X, c' X = T := by
    intro k v h
    obtain ⟨c', sl', h1, h2, -⟩ := (stps_net N hT (by omega) v).1 (wk_iff.1 ⟨k, h⟩)
    exact ⟨c', sl', h1, h2⟩
  have hR : ∀ k v, v ∈ Rs M T N (enc c sl) k ↔ Wk M (Es N) (enc c sl) k v := by
    intro k v
    rw [Rs, Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨c', sl', rfl, h2⟩ := wk k v h
    split
    · rw [Finset.mem_range]; have := hle c' sl' h2 i; omega
    · next hi => rw [Finset.mem_singleton]; exact (wk_ok (Es_mem N) hd h).2 i hi
  refine ⟨Is_nd N, Es_mem N, hd, hR, ?_, ?_, ?_⟩
  · intro k v hv i l hl
    obtain ⟨c', sl', rfl, h2⟩ := wk k v ((hR k v).1 hv)
    have := hle c' sl' h2 i
    have := Es_len N hN l hl
    omega
  · intro k
    have h1 : (Rs M T N (enc c sl) k).card ≤ (T + 1) ^ (Is N).length := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset]
      have : ∀ i : Option (Fin s), (if i ∈ Is N then Finset.range (T + 1) else {0}).card = if i ∈ (Is N).toFinset then T + 1 else 1 := by
        intro i; simp only [List.mem_toFinset]; split <;> simp
      simp only [this]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, List.toFinset_card_of_nodup (Is_nd N)]
    have h2 : (T + 1) ^ (Is N).length ≤ (T + 1) ^ (4 * N.reactions.length + 3) :=
      Nat.pow_le_pow_right (by omega) (Is_len N hN)
    have h3 : (Es N).length = N.reactions.length + 1 := by simp [Es]
    rw [h3]
    have h4 := Nat.mul_le_mul_right (N.reactions.length + 2) (h1.trans h2)
    have h5 : (Rs M T N (enc c sl) k).card * (N.reactions.length + 2) =
      (Rs M T N (enc c sl) k).card * (N.reactions.length + 1) + (Rs M T N (enc c sl) k).card := by ring
    omega
  · intro k v hv
    have h0 := (hR k v).1 hv
    obtain ⟨c', sl', rfl, h2⟩ := wk k v h0
    by_cases h3 : 0 < sl'
    · exact code_pos hn h3
    · have : ∃ X, 0 < c' X := by
        by_contra hne
        push Not at hne
        have : ∑ X, c' X = 0 := Finset.sum_eq_zero fun X _ => by have := hne X; omega
        omega
      obtain ⟨X, hX⟩ := this
      refine code_pos (i := some X) ?_ hX
      by_contra hi
      have := (wk_ok (Es_mem N) hd h0).2 _ hi
      simp only [enc] at this; omega

lemma Rs_sub (M T : ℕ) (N : CRN s) (d : Option (Fin s) → ℕ) (k : ℕ) : Rs M T N d k ⊆ Rs M T N d (k+1) := by
  classical
  intro v hv
  rw [Rs, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, v, hv.2, [], by simp [Es], rfl⟩

/-- The search program. -/
noncomputable def prog (N : CRN s) (m : ℕ) : Prog (Rg (Option (Fin s))) :=
  seq (seq (inc (ctr 1)) (seq (inc (ctr 1)) (pw m)))
    (seq (inc (vec 0 (some N.leader))) (seq (cp1 (ctr 0) (ctr 1) (vec 0 none)) (seq (dec (vec 0 none))
      (seq (rep (stp 0 (Es N))) (seq (cp1 (ctr 0) (ctr 1) (vec 0 none)) (check (some N.Y) (Is N) (Es N)))))))

lemma prog_size (N : CRN s) (hN : ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) (m : ℕ) :
    (prog N m).size ≤ 100 * m + 11000 * N.reactions.length + 12000 := by
  have h1 := size_check (some N.Y) (Is N) (Es N) (Es_len N hN)
  have h2 := Is_len N hN
  have h3 : (Es N).length = N.reactions.length + 1 := by simp [Es]
  have h4 := size_alts (Es N) (act 0) 17 (fun l hl => (size_act 0 l).trans (by have := Es_len N hN l hl; omega))
  have h5 := size_pw (κ := Option (Fin s)) m
  simp only [prog, Prog.size, size_cp1, stp] at h4 ⊢
  omega

lemma rep_stp {κ : Type} {E : List (Ops κ)} {ρ σ : Rg κ → ℕ} : ex M (rep (stp 0 E)) ρ σ ↔
    ∃ v, Relation.ReflTransGen (Stp M E) (getV ρ 0) v ∧ σ = setV ρ 0 v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_, .refl, (setV_get _ _).symm⟩
    | tail _ h ih =>
      obtain ⟨v, h1, rfl⟩ := ih
      obtain ⟨w, h2, rfl⟩ := stp_iff.1 h
      rw [getV_setV, if_pos rfl] at h2
      exact ⟨w, h1.tail h2, setV_setV _ _ _ _⟩
  · rintro ⟨v, h, rfl⟩
    induction h with
    | refl => rw [setV_get]; exact .refl
    | @tail a b _ h ih =>
      refine Relation.ReflTransGen.tail ih (stp_iff.2 ⟨b, by rw [getV_setV, if_pos rfl]; exact h, (setV_setV _ _ _ _).symm⟩)

lemma prog_spec (N : CRN s) (hN : ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) (m B x : ℕ)
    (hB : B = 2 ^ 2 ^ m)
    (hcap : (2 * B + 1) ^ (4 * N.reactions.length + 3) * (N.reactions.length + 2) + N.reactions.length + 1 < M)
    (hB8 : 2 * B + 8 ≤ M)
    (h1 : ∃ d, BR N B N.start d ∧ ∀ e, BR N (∑ X, d X + B) d e → e N.Y = d N.Y)
    (h2 : ∀ d, BR N B N.start d → (∀ e, BR N (∑ X, d X + B) d e → e N.Y = d N.Y) → d N.Y = x) :
    Det M (prog N m) (fun _ => 0) (fun σ => σ (vec 0 (some N.Y)) = x) := by
  classical
  have hB1 : 0 < B := by rw [hB]; positivity
  have hB2 : 2 ≤ B := by
    rw [hB]; exact le_self_pow₀ (by norm_num) (by positivity)
  have hn : (none : Option (Fin s)) ∈ Is N := by simp [Is]
  have hl : some N.leader ∈ Is N := by simp [Is]
  have hst : ∑ X, N.start X = 1 := by simp [CRN.start]
  -- constants
  have h0 : Ok M (Is N) (fun _ => 0) := ⟨fun _ => Nat.zero_le _, rfl, fun _ _ _ => rfl⟩
  have d1 : Det M (seq (inc (ctr 1)) (seq (inc (ctr 1)) (pw m))) (fun _ : Rg (Option (Fin s)) => 0) (QB M (Is N) B) := by
    refine Det.seq (Det.of_iff (ρ' := up (fun _ => 0) (ctr 1) 1) (Q := fun σ => σ = up (fun _ => 0) (ctr 1) 1)
      (fun σ => by rw [ex_inc]; constructor; exacts [fun h => h.2, fun h => ⟨by omega, h⟩]) rfl) ?_
    rintro _ rfl
    refine Det.seq (Det.of_iff (ρ' := up (fun _ => 0) (ctr 1) 2) (Q := fun σ => σ = up (fun _ => 0) (ctr 1) 2)
      (fun σ => by rw [ex_inc, up_same, up_up]; constructor; exacts [fun h => h.2, fun h => ⟨by omega, h⟩]) rfl) ?_
    rintro _ rfl
    rw [hB]
    exact pw_det m ⟨h0.up (by omega) (by omega), by simp, by rw [getV_up]; rfl⟩ (by omega) (by omega)
  -- a state whose vector 0 is `v` and whose counter 1 is `B`
  have cpy : ∀ (ρ : Rg (Option (Fin s)) → ℕ) (c : Fin s → ℕ) (a : ℕ), Ok M (Is N) ρ → ρ (ctr 1) = B → getV ρ 0 = enc c a →
      ∀ σ, ex M (cp1 (ctr 0) (ctr 1) (vec 0 none)) ρ σ ↔ σ = setV ρ 0 (enc c B) := by
    intro ρ c a h3 h4 h5 σ
    rw [ex_cp1 (by simp) (by simp) (by simp) h3.t0 (h3.bd _), h4, up_vec_eq, h5, up_none]
  have okv : ∀ (c : Fin s → ℕ) (a T : ℕ), a + ∑ X, c X = T → T ≤ M → (∀ X, some X ∉ Is N → c X = 0) →
      (∀ i, enc c a i ≤ M) ∧ ∀ i ∉ Is N, enc c a i = 0 := by
    intro c a T h3 h4 h5
    constructor
    · intro i
      cases i with
      | none => simp only [enc]; omega
      | some X =>
        have : c X ≤ ∑ X, c X := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
        simp only [enc]; omega
    · intro i hi
      cases i with
      | none => exact absurd hn hi
      | some X => exact h5 X hi
  refine d1.seq ?_
  rintro ρ ⟨hok, hb, hz⟩
  have hsup : ∀ X, some X ∉ Is N → N.start X = 0 := by
    intro X hX
    simp only [CRN.start]; rw [if_neg]; rintro rfl; exact hX hl
  have hstart : up (fun _ => 0) N.leader 1 = N.start := by
    funext X; simp [up, CRN.start]
  have ez : (fun _ => 0 : Option (Fin s) → ℕ) = enc (fun _ => 0) 0 := by
    funext i; cases i <;> rfl
  set ρ1 := setV ρ 0 (enc N.start (B - 1)) with hρ1
  have ok1 : Ok M (Is N) ρ1 := by
    have := okv N.start (B - 1) B (by omega) (by omega) hsup
    exact hok.setV this.1 this.2
  -- put the start state in vector 0
  have pre : ∀ (Q : Prog (Rg (Option (Fin s)))) σ, ex M (seq (inc (vec 0 (some N.leader))) (seq (cp1 (ctr 0) (ctr 1) (vec 0 none))
      (seq (dec (vec 0 none)) Q))) ρ σ ↔ ex M Q ρ1 σ := by
    intro Q σ
    have e1 : ρ (vec 0 (some N.leader)) = 0 := congrFun hz _
    have e2 : up ρ (vec 0 (some N.leader)) 1 = setV ρ 0 (enc N.start 0) := by
      rw [up_vec_eq, hz, ez, up_some, hstart]
    have o2 : Ok M (Is N) (setV ρ 0 (enc N.start 0)) := by
      have := okv N.start 0 1 (by omega) (by omega) hsup
      exact hok.setV this.1 this.2
    have e3 := cpy _ N.start 0 o2 (by simpa using hb) (by simp)
    have e4 : up (setV ρ 0 (enc N.start B)) (vec 0 none) (B - 1) = ρ1 := by
      rw [up_vec_eq, getV_setV, if_pos rfl, up_none, setV_setV]
    have e5 : (setV ρ 0 (enc N.start B)) (vec 0 none) = B := by simp [setV, enc]
    simp only [ex_seq, ex_inc, ex_dec, e1, zero_add]
    rw [e2]
    constructor
    · rintro ⟨_, ⟨-, rfl⟩, _, h3, _, ⟨h4, rfl⟩, h5⟩
      rw [e3, setV_setV] at h3; subst h3
      rwa [e5, e4] at h5
    · intro h5
      refine ⟨_, ⟨by omega, rfl⟩, _, (e3 _).2 rfl, _, ⟨?_, rfl⟩, ?_⟩
      · rw [setV_setV, e5]; exact hB1
      · rw [setV_setV, e5, e4]; exact h5
  -- the walk and the refilled slack
  have walk : ∀ (Q : Prog (Rg (Option (Fin s)))) σ, ex M (seq (rep (stp 0 (Es N))) (seq (cp1 (ctr 0) (ctr 1) (vec 0 none)) Q)) ρ1 σ ↔
      ∃ d, BR N B N.start d ∧ (∑ X, d X ≤ B) ∧ (∀ X, some X ∉ Is N → d X = 0) ∧ ex M Q (setV ρ 0 (enc d B)) σ := by
    intro Q σ
    have g1 : getV ρ1 0 = enc N.start (B - 1) := by simp [hρ1]
    have hT : B - 1 + ∑ X, N.start X = B := by omega
    have sup : ∀ c' sl', Relation.ReflTransGen (Stp M (Es N)) (enc N.start (B - 1)) (enc c' sl') → ∀ X, some X ∉ Is N → c' X = 0 := by
      intro c' sl' h X hX
      obtain ⟨k, hk⟩ := wk_iff.2 h
      exact (wk_ok (Es_mem N) (okv N.start (B - 1) B hT (by omega) hsup) hk).2 _ hX
    have fin : ∀ c' sl', sl' + ∑ X, c' X = B → (∀ X, some X ∉ Is N → c' X = 0) → ∀ τ,
        (ex M (cp1 (ctr 0) (ctr 1) (vec 0 none)) (setV ρ1 0 (enc c' sl')) τ ↔ τ = setV ρ 0 (enc c' B)) := by
      intro c' sl' h3 h4 τ
      have := okv c' sl' B h3 (by omega) h4
      rw [cpy _ c' sl' (ok1.setV this.1 this.2) (by simpa [hρ1] using hb) (by simp), setV_setV, hρ1, setV_setV]
    simp only [ex_seq, rep_stp, g1]
    constructor
    · rintro ⟨_, ⟨v, h3, rfl⟩, τ, h4, h5⟩
      obtain ⟨c', sl', rfl, h6, h7⟩ := (stps_net N hT (by omega) v).1 h3
      have h8 := sup c' sl' h3
      rw [fin c' sl' h6 h8] at h4; subst h4
      exact ⟨c', h7, by omega, h8, h5⟩
    · rintro ⟨d, h3, h4, -, h5⟩
      have h6 := (stps_net (M := M) N hT (by omega) (enc d (B - ∑ X, d X))).2 ⟨d, _, rfl, by omega, h3⟩
      exact ⟨_, ⟨_, h6, rfl⟩, _, (fin d _ (by omega) (sup d _ h6) _).2 rfl, h5⟩
  -- the check
  have chk : ∀ d, (∑ X, d X ≤ B) → (∀ X, some X ∉ Is N → d X = 0) →
      Ok M (Is N) (setV ρ 0 (enc d B)) ∧ Ctx M (Is N) (Es N) (enc d B) (Rs M (∑ X, d X + B) N (enc d B)) ∧
      ((∀ k, ∀ v ∈ Rs M (∑ X, d X + B) N (enc d B) k, v (some N.Y) = enc d B (some N.Y)) ↔
        ∀ e, BR N (∑ X, d X + B) d e → e N.Y = d N.Y) := by
    intro d h3 h4
    have h5 := okv d B (∑ X, d X + B) (by omega) (by omega) h4
    have hC : Ctx M (Is N) (Es N) (enc d B) (Rs M (∑ X, d X + B) N (enc d B)) := by
      refine ctx_net N hN (by omega) (by omega) h4 ?_ (by omega)
      have h6 : (∑ X, d X + B + 1) ^ (4 * N.reactions.length + 3) ≤ (2 * B + 1) ^ (4 * N.reactions.length + 3) :=
        Nat.pow_le_pow_left (by omega) _
      have h7 := Nat.mul_le_mul_right (N.reactions.length + 2) h6
      omega
    refine ⟨hok.setV h5.1 h5.2, hC, ?_⟩
    constructor
    · intro h6 e h7
      have h8 : ∑ X, e X ≤ ∑ X, d X + B := by
        rcases Relation.ReflTransGen.cases_tail h7 with rfl | ⟨_, _, h⟩
        · omega
        · exact h.2
      obtain ⟨k, hk⟩ := wk_iff.2 ((stps_net (M := M) N (c := d) (sl := B) (T := ∑ X, d X + B) (by omega) (by omega)
        (enc e (∑ X, d X + B - ∑ X, e X))).2 ⟨e, _, rfl, by omega, h7⟩)
      exact h6 k _ ((hC.hR _ _).2 hk)
    · intro h6 k v hv
      obtain ⟨e, sl', rfl, -, h7⟩ := (stps_net (M := M) N (c := d) (sl := B) (T := ∑ X, d X + B) (by omega) (by omega) v).1
        (wk_iff.1 ⟨k, (hC.hR _ _).1 hv⟩)
      exact h6 e h7
  constructor
  · obtain ⟨d, h3, h4⟩ := h1
    have h5 : ∑ X, d X ≤ B := by
      rcases Relation.ReflTransGen.cases_tail h3 with rfl | ⟨_, _, h⟩
      · omega
      · exact h.2
    -- the support of `d`
    have h6 : ∀ X, some X ∉ Is N → d X = 0 := by
      intro X hX
      have hT : B - 1 + ∑ X, N.start X = B := by omega
      obtain ⟨k, hk⟩ := wk_iff.2 ((stps_net (M := M) N hT (by omega) (enc d (B - ∑ X, d X))).2 ⟨d, _, rfl, by omega, h3⟩)
      exact (wk_ok (Es_mem N) (okv N.start (B - 1) B hT (by omega) hsup) hk).2 _ hX
    obtain ⟨h7, h8, h9⟩ := chk d h5 h6
    obtain ⟨σ, h10⟩ := check_complete h8 (some N.Y) (Rs_sub _ _ N _) h7 (by simp) (h9.2 h4)
    exact ⟨σ, (pre _ _).2 ((walk _ _).2 ⟨d, h3, h5, h6, h10⟩)⟩
  · intro σ h3
    obtain ⟨d, h4, h5, h6, h7⟩ := (walk _ _).1 ((pre _ _).1 h3)
    obtain ⟨h8, h9, h10⟩ := chk d h5 h6
    obtain ⟨h11, h12⟩ := check_sound h9 (some N.Y) (Rs_sub _ _ N _) h8 (by simp) h7
    have : σ (vec 0 (some N.Y)) = d N.Y := congrFun h11 (some N.Y)
    rw [this]
    exact h2 d h4 (h10.1 h12)
end Net

lemma bound (D r : ℕ) (hr : 1 ≤ r) :
    (2 * 2 ^ 2 ^ (D * r) + 1) ^ (4 * r + 3) * (r + 2) + r + 1 < 2 ^ 2 ^ ((D + 6) * r) ∧
      2 * 2 ^ 2 ^ (D * r) + 8 ≤ 2 ^ 2 ^ ((D + 6) * r) := by
  set b := 2 ^ (D * r) with hb
  have hb1 : 1 ≤ b := Nat.one_le_two_pow
  have hrr : r < 2 ^ r := Nat.lt_two_pow_self
  have e1 : b * (32 * 2 ^ r) ≤ 2 ^ ((D + 6) * r) := by
    have : b * (32 * 2 ^ r) = 2 ^ (D * r + (5 + r)) := by rw [hb, pow_add, pow_add]; norm_num
    rw [this]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    nlinarith
  have e2 : b * (32 * r) ≤ 2 ^ ((D + 6) * r) := (Nat.mul_le_mul_left b (by omega)).trans e1
  have e3 : 2 * 2 ^ b + 1 ≤ 2 ^ (b + 2) := by
    rw [pow_add]; have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega
  have e4 : (2 * 2 ^ b + 1) ^ (4 * r + 3) ≤ 2 ^ ((b + 2) * (4 * r + 3)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left e3 _
  have e5 : 2 * r + 3 < 2 ^ (r + 2) := by rw [pow_add]; omega
  have e6 : (b + 2) * (4 * r + 3) + (r + 2) ≤ 2 ^ ((D + 6) * r) := by
    refine le_trans ?_ e2
    have : (b + 2) * (4 * r + 3) ≤ (3 * b) * (7 * r) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : r + 2 ≤ b * (3 * r) := le_trans (by omega) (Nat.le_mul_of_pos_left (3 * r) hb1)
    have h3 : (3 * b) * (7 * r) + b * (3 * r) = b * (24 * r) := by ring
    have h4 : b * (24 * r) ≤ b * (32 * r) := Nat.mul_le_mul_left b (by omega)
    omega
  have e7 : 2 ^ ((b + 2) * (4 * r + 3) + (r + 2)) ≤ 2 ^ 2 ^ ((D + 6) * r) := Nat.pow_le_pow_right (by norm_num) e6
  constructor
  · refine lt_of_lt_of_le ?_ e7
    rw [pow_add 2 ((b + 2) * (4 * r + 3)) (r + 2)]
    set Z := (2 * 2 ^ b + 1) ^ (4 * r + 3)
    set Z' := 2 ^ ((b + 2) * (4 * r + 3))
    have hZ : 1 ≤ Z' := Nat.one_le_two_pow
    have h1 : Z * (r + 2) ≤ Z' * (r + 2) := Nat.mul_le_mul_right _ e4
    have h2 : Z' * (2 * r + 4) ≤ Z' * 2 ^ (r + 2) := Nat.mul_le_mul_left _ (by omega)
    have h3 : Z' * (2 * r + 4) = Z' * (r + 2) + Z' * (r + 2) := by ring
    have h4 : r + 2 ≤ Z' * (r + 2) := Nat.le_mul_of_pos_left _ hZ
    omega
  · refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) e6)
    have h1 : b + 5 ≤ (b + 2) * (4 * r + 3) + (r + 2) := by nlinarith
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h1)
    rw [pow_add]; have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega

theorem final : ∀ D : ℕ, ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s) (B : ℕ), 4 ≤ x → 1 ≤ N.reactions.length →
    (∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
    B = 2 ^ 2 ^ (D * N.reactions.length) →
    (∃ d : Fin s → ℕ,
      Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) N.start d ∧
      ∀ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ ∑ X, d X + B) d e →
        e N.Y = d N.Y) →
    (∀ d : Fin s → ℕ,
      Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) N.start d →
      (∀ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ ∑ X, d X + B) d e →
        e N.Y = d N.Y) → d N.Y = x) →
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length := by
  intro D
  refine ⟨80 * (D + 6) + 82 * (100 * D + 23000) + 22, ?_⟩
  intro x s N B _ hr hN hB h1 h2
  have hN' : ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2 := fun ρ hρ => (hN ρ hρ).2
  obtain ⟨b1, b2⟩ := bound D N.reactions.length hr
  rw [← hB] at b1 b2
  obtain ⟨h3, h4⟩ := prog_spec N hN' (D * N.reactions.length) B x hB b1 b2 h1 h2
  obtain ⟨s', N', h5, h6, h7⟩ := compile ((D + 6) * N.reactions.length) (prog N (D * N.reactions.length)) (vec 0 (some N.Y)) x h3 h4
  refine ⟨s', N', h5, h6, h7.trans ?_⟩
  have h8 := prog_size N hN' (D * N.reactions.length)
  generalize N.reactions.length = r at *
  have h9 : 80 * ((D + 6) * r) + 82 * (100 * (D * r) + 11000 * r + 12000 * r) + 22 * r =
    (80 * (D + 6) + 82 * (100 * D + 23000) + 22) * r := by ring
  omega

end HL
end CH

theorem OMA.solution : OMA.R_counting_molecules_halting_versus_stable_R1_H2_R1.H2 := by
  exact CH.final
