import OMAReductions.R_max_rook_placements_permutation_grids_R2_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

-- Problem: Maximum number of non-attacking rook placements on 15 × 15 permutation grids
-- Upstream: open-math-agents statements/max-rook-placements-permutation-grids.lean (declaration OMA.S_max_rook_placements_permutation_grids.main)
-- Credit: @tanaeem-moosa (building on Lewis-Won arXiv:2609.03081, @JB-EE, @corashallit, @retiredrats)

namespace MaxRook15

open OMA.S_max_rook_placements_permutation_grids
open scoped BigOperators Classical

abbrev N : ℕ := 15

/-! ### Part 1: Row-by-row scan recurrence & exact complementary-cut identity -/

/-- Valid single-row rook choices on the strict sides of black column `b`. -/
noncomputable def rowChoices (b : Fin N) : Finset (Finset (Fin N)) :=
  let lefts : Finset (Finset (Fin N)) :=
    if b.val = 0 then {∅}
    else (Finset.univ.filter (fun j : Fin N => j < b)).image (fun j => ({j} : Finset (Fin N)))
  let rights : Finset (Finset (Fin N)) :=
    if b.val + 1 = N then {∅}
    else (Finset.univ.filter (fun j : Fin N => b < j)).image (fun j => ({j} : Finset (Fin N)))
  (lefts ×ˢ rights).image (fun p => p.1 ∪ p.2)

private lemma mem_rowChoices_iff (b : Fin N) (C : Finset (Fin N)) :
    C ∈ rowChoices b ↔ b ∉ C ∧ meetsWords b (fun j => j ∈ C) := by
  unfold rowChoices meetsWords
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨L, R, ⟨hL, hR⟩, rfl⟩
    have hL' : (b.val = 0 → L = ∅) ∧ (b.val ≠ 0 → ∃ j < b, L = {j}) := by
      by_cases h0 : b.val = 0
      · simp [h0] at hL; exact ⟨fun _ => hL, fun h => (h h0).elim⟩
      · simp [h0] at hL; rcases hL with ⟨j, hj, rfl⟩
        exact ⟨fun h => (h0 h).elim, fun _ => ⟨j, hj, rfl⟩⟩
    have hR' : (b.val + 1 = N → R = ∅) ∧ (b.val + 1 ≠ N → ∃ j, b < j ∧ R = {j}) := by
      by_cases h1 : b.val + 1 = N
      · simp [h1] at hR; exact ⟨fun _ => hR, fun h => (h h1).elim⟩
      · simp [h1] at hR; rcases hR with ⟨j, hj, rfl⟩
        exact ⟨fun h => (h1 h).elim, fun _ => ⟨j, hj, rfl⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hb
      rcases Finset.mem_union.mp hb with h | h
      · by_cases h0 : b.val = 0
        · simp [hL'.1 h0] at h
        · rcases hL'.2 h0 with ⟨j, hj, rfl⟩; simp at h; subst h; exact lt_irrefl _ hj
      · by_cases h1 : b.val + 1 = N
        · simp [hR'.1 h1] at h
        · rcases hR'.2 h1 with ⟨j, hj, rfl⟩; simp at h; subst h; exact lt_irrefl _ hj
    · rintro ⟨j₀, hj₀⟩
      have h0 : b.val ≠ 0 := by intro h; have : j₀.val < b.val := hj₀; omega
      rcases hL'.2 h0 with ⟨j, hj, rfl⟩
      refine ⟨j, ⟨hj, by simp⟩, ?_⟩
      rintro x ⟨hx, hxm⟩
      rcases Finset.mem_union.mp hxm with h | h
      · simp at h; exact h
      · by_cases h1 : b.val + 1 = N
        · simp [hR'.1 h1] at h
        · rcases hR'.2 h1 with ⟨r, hr, rfl⟩
          simp at h; subst h; exact (lt_asymm hx hr).elim
    · rintro ⟨j₀, hj₀⟩
      have h1 : b.val + 1 ≠ N := by
        intro h; have : b.val < j₀.val := hj₀; have := j₀.isLt; omega
      rcases hR'.2 h1 with ⟨j, hj, rfl⟩
      refine ⟨j, ⟨hj, by simp⟩, ?_⟩
      rintro x ⟨hx, hxm⟩
      rcases Finset.mem_union.mp hxm with h | h
      · by_cases h0 : b.val = 0
        · simp [hL'.1 h0] at h
        · rcases hL'.2 h0 with ⟨l, hl, rfl⟩
          simp at h; subst h; exact (lt_asymm hl hx).elim
      · simp at h; exact h
  · rintro ⟨hb, hleft, hright⟩
    have hL : ∃ L, L ∈ (if b.val = 0 then ({∅} : Finset (Finset (Fin N)))
        else (Finset.univ.filter (fun j : Fin N => j < b)).image (fun j => ({j} : Finset (Fin N))))
        ∧ ∀ j, j ∈ L ↔ j < b ∧ j ∈ C := by
      by_cases h0 : b.val = 0
      · refine ⟨∅, by simp [h0], fun j => ?_⟩
        simp only [Finset.notMem_empty, false_iff, not_and]
        intro hj; exfalso; have : j.val < b.val := hj; omega
      · have hex : ∃ j : Fin N, j < b := ⟨⟨0, by omega⟩, by show 0 < b.val; omega⟩
        rcases hleft hex with ⟨l, ⟨hl, hlC⟩, hlu⟩
        refine ⟨{l}, by simp [h0, hl], fun j => ?_⟩
        simp only [Finset.mem_singleton]
        exact ⟨fun h => by subst h; exact ⟨hl, hlC⟩, fun h => hlu j h⟩
    have hR : ∃ R, R ∈ (if b.val + 1 = N then ({∅} : Finset (Finset (Fin N)))
        else (Finset.univ.filter (fun j : Fin N => b < j)).image (fun j => ({j} : Finset (Fin N))))
        ∧ ∀ j, j ∈ R ↔ b < j ∧ j ∈ C := by
      by_cases h1 : b.val + 1 = N
      · refine ⟨∅, by simp [h1], fun j => ?_⟩
        simp only [Finset.notMem_empty, false_iff, not_and]
        intro hj; exfalso; have : b.val < j.val := hj; have := j.isLt; omega
      · have hex : ∃ j : Fin N, b < j := ⟨⟨b.val + 1, by omega⟩, by show b.val < b.val + 1; omega⟩
        rcases hright hex with ⟨r, ⟨hr, hrC⟩, hru⟩
        refine ⟨{r}, by simp [h1, hr], fun j => ?_⟩
        simp only [Finset.mem_singleton]
        exact ⟨fun h => by subst h; exact ⟨hr, hrC⟩, fun h => hru j h⟩
    rcases hL with ⟨L, hLm, hLiff⟩
    rcases hR with ⟨R, hRm, hRiff⟩
    refine ⟨L, R, ⟨hLm, hRm⟩, ?_⟩
    ext j
    simp only [Finset.mem_union, hLiff, hRiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hj
      rcases lt_trichotomy j b with h | h | h
      · exact Or.inl ⟨h, hj⟩
      · exact (hb (h ▸ hj)).elim
      · exact Or.inr ⟨h, hj⟩

/-- One forward row step on the column-availability function `f : Finset (Fin N) → ℕ`. -/
noncomputable def rowStep (first : Bool) (b : Fin N) (f : Finset (Fin N) → ℕ)
    (S : Finset (Fin N)) : ℕ :=
  if b ∈ S then 0
  else ∑ C ∈ (rowChoices b).filter (fun C => C ⊆ S),
    f ((if first then S else insert b S) \ C)

/-- Scan a list of black columns starting from row 0 (`first = true` on the head). -/
noncomputable def scanGo : Bool → List (Fin N) → (Finset (Fin N) → ℕ) → (Finset (Fin N) → ℕ)
  | _, [], f => f
  | first, b :: bs, f => scanGo false bs (rowStep first b f)

noncomputable def scanTop (bs : List (Fin N)) : Finset (Fin N) → ℕ :=
  scanGo true bs (fun S => if S = ∅ then 1 else 0)

/-- Partial complete placement on the first `k` rows ending with active column mask `S`. -/
def partialComplete (w : Equiv.Perm (Fin N)) (k : ℕ) (P : Finset (Fin N × Fin N))
    (S : Finset (Fin N)) : Prop :=
  (∀ p ∈ P, p.1.val < k ∧ p.2 ≠ w p.1) ∧
  (∀ i : Fin N, i.val < k → meetsWords (w i) (fun j => (i, j) ∈ P)) ∧
  (∀ j : Fin N,
    if (w.symm j).val < k then
      ((∃ i : Fin N, i < w.symm j) → ∃! i : Fin N, i < w.symm j ∧ (i, j) ∈ P) ∧
      (j ∈ S → ∃! i : Fin N, w.symm j < i ∧ (i, j) ∈ P) ∧
      (j ∉ S → ¬ ∃ i : Fin N, w.symm j < i ∧ (i, j) ∈ P)
    else
      (j ∈ S → ∃! i : Fin N, i < w.symm j ∧ (i, j) ∈ P) ∧
      (j ∉ S → ¬ ∃ i : Fin N, i < w.symm j ∧ (i, j) ∈ P))

noncomputable def countPartial (w : Equiv.Perm (Fin N)) (k : ℕ) (S : Finset (Fin N)) : ℕ :=
  Fintype.card {P : Finset (Fin N × Fin N) // partialComplete w k P S}

private def rowOf (k : ℕ) (P : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  (P.filter (fun p => p.1.val = k)).image Prod.snd

private lemma countPartial_zero (w : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    countPartial w 0 S = if S = ∅ then 1 else 0 := by
  unfold countPartial
  have hiff : ∀ P, partialComplete w 0 P S ↔ P = ∅ ∧ S = ∅ := by
    intro P
    constructor
    · rintro ⟨hrows, _, hcols⟩
      have hP : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
        Nat.not_lt_zero _ (hrows p hp).1
      have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have hc := hcols j
        simp only [Nat.not_lt_zero, ↓reduceIte] at hc
        rcases hc.1 hj with ⟨i, ⟨_, hi⟩, _⟩
        rw [hP] at hi; simp at hi
      exact ⟨hP, hS⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp, by simp, fun j => by simp⟩
  by_cases hS : S = ∅
  · subst hS; simp only [↓reduceIte]
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨∅, (hiff ∅).mpr ⟨rfl, rfl⟩⟩, fun ⟨P, hP⟩ => Subtype.ext ((hiff P).mp hP).1⟩
  · simp only [hS, ↓reduceIte]
    exact Fintype.card_eq_zero_iff.mpr
      ⟨fun ⟨P, hP⟩ => hS ((hiff P).mp hP).2⟩

private lemma countPartial_succ (w : Equiv.Perm (Fin N)) (k : ℕ) (hk : k < N)
    (S : Finset (Fin N)) :
    countPartial w (k + 1) S = rowStep (decide (k = 0)) (w ⟨k, hk⟩) (countPartial w k) S := by
  unfold countPartial
  let r : Fin N := ⟨k, hk⟩
  let b : Fin N := w r
  let first : Bool := decide (k = 0)
  have hsymm_b : w.symm b = r := w.symm_apply_apply r
  have hbij :
      ∀ P : Finset (Fin N × Fin N),
        partialComplete w (k + 1) P S ↔
        b ∉ S ∧
        rowOf k P ∈ rowChoices b ∧ rowOf k P ⊆ S ∧
        partialComplete w k (P.filter (fun p => p.1.val < k))
          ((if first then S else insert b S) \ rowOf k P) ∧
        P = P.filter (fun p => p.1.val < k) ∪ (rowOf k P).image (fun j => (r, j)) := by
    intro P
    have hC_mem : ∀ j, j ∈ rowOf k P ↔ (r, j) ∈ P := by
      intro j
      simp only [rowOf, Finset.mem_image, Finset.mem_filter, Prod.exists]
      constructor
      · rintro ⟨i, j', ⟨hij, hi⟩, rfl⟩
        have : i = r := Fin.ext hi; subst this; exact hij
      · intro h; exact ⟨r, j, ⟨h, rfl⟩, rfl⟩
    constructor
    · rintro ⟨hrows, hrm, hcols⟩
      have hPeq : P = P.filter (fun p => p.1.val < k) ∪ (rowOf k P).image (fun j => (r, j)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, hC_mem]
        constructor
        · intro h
          have hlt : i.val < k + 1 := (hrows (i, j) h).1
          by_cases heq : i.val = k
          · right; have hir : i = r := Fin.ext heq; exact ⟨j, hir ▸ h, by simp [hir]⟩
          · left; exact ⟨h, by omega⟩
        · rintro (⟨h, _⟩ | ⟨j', hj', heq⟩)
          · exact h
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hj'
      have hb_not_C : b ∉ rowOf k P := fun hb => (hrows (r, b) ((hC_mem b).mp hb)).2 rfl
      have hC_rc : rowOf k P ∈ rowChoices b := by
        rw [mem_rowChoices_iff]
        refine ⟨hb_not_C, ?_⟩
        convert hrm r (Nat.lt_succ_self k) using 1
        ext j; exact hC_mem j
      have hb_not_S : b ∉ S := by
        intro hbS
        have hc := hcols b; rw [hsymm_b] at hc
        simp only [show r.val < k + 1 from Nat.lt_succ_self k, ↓reduceIte] at hc
        rcases hc.2.1 hbS with ⟨i, ⟨hi, hmem⟩, _⟩
        have hlt : i.val < k + 1 := (hrows (i, b) hmem).1
        have hgt : k < i.val := hi; omega
      have hC_sub_S : rowOf k P ⊆ S := by
        intro j hjC; by_contra hjS
        have hmem := (hC_mem j).mp hjC
        have hc := hcols j
        by_cases hjlt : (w.symm j).val < k + 1
        · simp only [hjlt, ↓reduceIte] at hc
          have hne : (w.symm j).val ≠ k := fun heq =>
            hb_not_C (by rw [← w.apply_symm_apply j, show w.symm j = r from Fin.ext heq] at hjC; exact hjC)
          exact hc.2.2 hjS ⟨r, by show (w.symm j).val < k; omega, hmem⟩
        · simp only [hjlt, ↓reduceIte] at hc
          exact hc.2 hjS ⟨r, by show k < (w.symm j).val; omega, hmem⟩
      refine ⟨hb_not_S, hC_rc, hC_sub_S, ⟨?_, ?_, ?_⟩, hPeq⟩
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩; exact ⟨hlt, (hrows p hpP).2⟩
      · intro i hi
        convert hrm i (Nat.lt_succ_of_lt hi) using 1
        ext j; simp only [Finset.mem_filter, hi, and_true]
      · intro j
        by_cases hjb : j = b
        · subst hjb
          have hnotk : ¬ (w.symm b).val < k := by rw [hsymm_b]; exact lt_irrefl k
          simp only [hnotk, ↓reduceIte]
          by_cases hk0 : k = 0
          · have hb_not_mem : b ∉ (if first then S else insert b S) \ rowOf k P := by
              simp [first, hk0, hb_not_S]
            refine ⟨fun h => (hb_not_mem h).elim, fun _ => ?_⟩
            rintro ⟨i, ⟨_, hmem⟩⟩; have hlt : i.val < k := (Finset.mem_filter.mp hmem).2; omega
          · have hb_mem : b ∈ (if first then S else insert b S) \ rowOf k P := by
              simp [first, hk0, hb_not_C]
            refine ⟨fun _ => ?_, fun h => (h hb_mem).elim⟩
            have hc := hcols b; rw [hsymm_b] at hc
            simp only [show r.val < k + 1 from Nat.lt_succ_self k, ↓reduceIte] at hc
            rcases hc.1 ⟨⟨0, by omega⟩, by show 0 < k; omega⟩ with ⟨i, ⟨hi, hmem⟩, hiu⟩
            refine ⟨i, ⟨by rwa [hsymm_b], Finset.mem_filter.mpr ⟨hmem, hi⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩; rw [hsymm_b] at hx
            exact hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩
        · have hne_k : (w.symm j).val ≠ k := fun heq =>
            hjb (by rw [← w.apply_symm_apply j, show w.symm j = r from Fin.ext heq])
          have hS_iff : j ∈ (if first then S else insert b S) \ rowOf k P ↔ j ∈ S ∧ j ∉ rowOf k P := by
            by_cases hk0 : k = 0 <;> simp [first, hk0, hjb]
          by_cases hjk : (w.symm j).val < k
          · simp only [hjk, ↓reduceIte]
            have hc := hcols j; simp only [Nat.lt_succ_of_lt hjk, ↓reduceIte] at hc
            refine ⟨?_, ?_, ?_⟩
            · intro hex; rcases hc.1 hex with ⟨i, ⟨hi, hmem⟩, hiu⟩
              refine ⟨i, ⟨hi, Finset.mem_filter.mpr ⟨hmem, lt_trans hi hjk⟩⟩, ?_⟩
              rintro x ⟨hx, hxm⟩; exact hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩
            · intro hjT; rcases hS_iff.mp hjT with ⟨hjS, hjC⟩
              rcases hc.2.1 hjS with ⟨i, ⟨hi, hmem⟩, hiu⟩
              have hi_lt : i.val < k := by
                have h1 : i.val < k + 1 := (hrows (i, j) hmem).1
                by_contra hge
                exact hjC ((hC_mem j).mpr (by have : i = r := Fin.ext (show i.val = k by omega); exact this ▸ hmem))
              refine ⟨i, ⟨hi, Finset.mem_filter.mpr ⟨hmem, hi_lt⟩⟩, ?_⟩
              rintro x ⟨hx, hxm⟩; exact hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩
            · intro hjT; rintro ⟨i, ⟨hi, hmem⟩⟩
              have hmemP := (Finset.mem_filter.mp hmem).1
              have hjS : j ∈ S := by by_contra hn; exact hc.2.2 hn ⟨i, hi, hmemP⟩
              have hjC : j ∈ rowOf k P := by by_contra hn; exact hjT (hS_iff.mpr ⟨hjS, hn⟩)
              rcases hc.2.1 hjS with ⟨_, _, hiu⟩
              have hi_r : i = r := (hiu i ⟨hi, hmemP⟩).trans
                (hiu r ⟨show (w.symm j).val < k from hjk, (hC_mem j).mp hjC⟩).symm
              have hlt : i.val < k := (Finset.mem_filter.mp hmem).2
              rw [hi_r] at hlt; exact lt_irrefl k hlt
          · simp only [hjk, ↓reduceIte]
            have hgt : k < (w.symm j).val := by omega
            have hc := hcols j; simp only [show ¬ (w.symm j).val < k + 1 by omega, ↓reduceIte] at hc
            refine ⟨?_, ?_⟩
            · intro hjT; rcases hS_iff.mp hjT with ⟨hjS, hjC⟩
              rcases hc.1 hjS with ⟨i, ⟨hi, hmem⟩, hiu⟩
              have hi_lt : i.val < k := by
                have h1 : i.val < k + 1 := (hrows (i, j) hmem).1
                by_contra hge
                exact hjC ((hC_mem j).mpr (by have : i = r := Fin.ext (show i.val = k by omega); exact this ▸ hmem))
              refine ⟨i, ⟨hi, Finset.mem_filter.mpr ⟨hmem, hi_lt⟩⟩, ?_⟩
              rintro x ⟨hx, hxm⟩; exact hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩
            · intro hjT; rintro ⟨i, ⟨hi, hmem⟩⟩
              have hmemP := (Finset.mem_filter.mp hmem).1
              have hjS : j ∈ S := by by_contra hn; exact hc.2 hn ⟨i, hi, hmemP⟩
              have hjC : j ∈ rowOf k P := by by_contra hn; exact hjT (hS_iff.mpr ⟨hjS, hn⟩)
              rcases hc.1 hjS with ⟨_, _, hiu⟩
              have hi_r : i = r := (hiu i ⟨hi, hmemP⟩).trans
                (hiu r ⟨show k < (w.symm j).val from hgt, (hC_mem j).mp hjC⟩).symm
              have hlt : i.val < k := (Finset.mem_filter.mp hmem).2
              rw [hi_r] at hlt; exact lt_irrefl k hlt
    · rintro ⟨hb_not_S, hC_rc, hC_sub_S, ⟨hrows', hrm', hcols'⟩, hPeq⟩
      rcases (mem_rowChoices_iff b (rowOf k P)).mp hC_rc with ⟨hb_not_C, hC_mw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp; rw [hPeq] at hp
        rcases Finset.mem_union.mp hp with h | h
        · rcases hrows' p h with ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
          exact ⟨Nat.lt_succ_self k, fun (heq : j = b) => hb_not_C (heq ▸ hj)⟩
      · intro i hi
        by_cases heq : i.val = k
        · have hir : i = r := Fin.ext heq; subst hir
          convert hC_mw using 1; ext j; exact (hC_mem j).symm
        · have hilt : i.val < k := by omega
          convert hrm' i hilt using 1; ext j; simp only [Finset.mem_filter, hilt, and_true]
      · intro j
        by_cases hjb : j = b
        · subst hjb
          have hc' := hcols' b
          have hnotk : ¬ (w.symm b).val < k := by rw [hsymm_b]; exact lt_irrefl k
          simp only [hnotk, ↓reduceIte] at hc'
          rw [hsymm_b]; simp only [show r.val < k + 1 from Nat.lt_succ_self k, ↓reduceIte]
          refine ⟨?_, fun h => (hb_not_S h).elim, fun _ => ?_⟩
          · intro hex
            have hk0 : k ≠ 0 := by rcases hex with ⟨i, hi⟩; have : i.val < k := hi; omega
            rcases hc'.1 (by simp [first, hk0, hb_not_C]) with ⟨i, ⟨hi, hmem⟩, hiu⟩
            rw [hsymm_b] at hi
            refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
            rintro x ⟨hx, hxm⟩; exact hiu x ⟨by rwa [hsymm_b], Finset.mem_filter.mpr ⟨hxm, hx⟩⟩
          · rintro ⟨i, ⟨hi, hmem⟩⟩; rw [hPeq] at hmem
            rcases Finset.mem_union.mp hmem with h | h
            · have hlt : i.val < k := (hrows' (i, b) h).1; have hgt : k < i.val := hi; omega
            · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
              have : r = i := (Prod.mk.inj heq).1; rw [← this] at hi; exact lt_irrefl r hi
        · have hne_k : (w.symm j).val ≠ k := fun heq =>
            hjb (by rw [← w.apply_symm_apply j, show w.symm j = r from Fin.ext heq])
          have hS_iff : j ∈ (if first then S else insert b S) \ rowOf k P ↔ j ∈ S ∧ j ∉ rowOf k P := by
            by_cases hk0 : k = 0 <;> simp [first, hk0, hjb]
          by_cases hjk : (w.symm j).val < k
          · have hc' := hcols' j; simp only [hjk, ↓reduceIte] at hc'
            simp only [Nat.lt_succ_of_lt hjk, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · intro hex; rcases hc'.1 hex with ⟨i, ⟨hi, hmem⟩, hiu⟩
              refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
              rintro x ⟨hx, hxm⟩; exact hiu x ⟨hx, Finset.mem_filter.mpr ⟨hxm, lt_trans hx hjk⟩⟩
            · intro hjS
              by_cases hjC : j ∈ rowOf k P
              · refine ⟨r, ⟨show (w.symm j).val < k from hjk, (hC_mem j).mp hjC⟩, ?_⟩
                rintro x ⟨hx, hxm⟩; by_contra hxr
                have hxlt : x.val < k := by
                  rw [hPeq] at hxm; rcases Finset.mem_union.mp hxm with h | h
                  · exact (hrows' (x, j) h).1
                  · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
                    exact absurd (Prod.mk.inj heq).1.symm hxr
                exact hc'.2.2 (fun hT => (hS_iff.mp hT).2 hjC)
                  ⟨x, hx, Finset.mem_filter.mpr ⟨hxm, hxlt⟩⟩
              · rcases hc'.2.1 (hS_iff.mpr ⟨hjS, hjC⟩) with ⟨i, ⟨hi, hmem⟩, hiu⟩
                refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
                rintro x ⟨hx, hxm⟩
                have hxlt : x.val < k := by
                  rw [hPeq] at hxm; rcases Finset.mem_union.mp hxm with h | h
                  · exact (hrows' (x, j) h).1
                  · rcases Finset.mem_image.mp h with ⟨j', hj', heq⟩
                    exact (hjC ((Prod.mk.inj heq).2 ▸ hj')).elim
                exact hiu x ⟨hx, Finset.mem_filter.mpr ⟨hxm, hxlt⟩⟩
            · intro hjS; rintro ⟨i, ⟨hi, hmem⟩⟩; rw [hPeq] at hmem
              rcases Finset.mem_union.mp hmem with h | h
              · exact hc'.2.2 (fun hT => hjS (hS_iff.mp hT).1) ⟨i, hi, h⟩
              · rcases Finset.mem_image.mp h with ⟨j', hj', heq⟩
                exact hjS (hC_sub_S ((Prod.mk.inj heq).2 ▸ hj'))
          · have hgt : k < (w.symm j).val := by omega
            have hc' := hcols' j; simp only [hjk, ↓reduceIte] at hc'
            simp only [show ¬ (w.symm j).val < k + 1 by omega, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · intro hjS
              by_cases hjC : j ∈ rowOf k P
              · refine ⟨r, ⟨show k < (w.symm j).val from hgt, (hC_mem j).mp hjC⟩, ?_⟩
                rintro x ⟨hx, hxm⟩; by_contra hxr
                have hxlt : x.val < k := by
                  rw [hPeq] at hxm; rcases Finset.mem_union.mp hxm with h | h
                  · exact (hrows' (x, j) h).1
                  · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
                    exact absurd (Prod.mk.inj heq).1.symm hxr
                exact hc'.2 (fun hT => (hS_iff.mp hT).2 hjC)
                  ⟨x, hx, Finset.mem_filter.mpr ⟨hxm, hxlt⟩⟩
              · rcases hc'.1 (hS_iff.mpr ⟨hjS, hjC⟩) with ⟨i, ⟨hi, hmem⟩, hiu⟩
                refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
                rintro x ⟨hx, hxm⟩
                have hxlt : x.val < k := by
                  rw [hPeq] at hxm; rcases Finset.mem_union.mp hxm with h | h
                  · exact (hrows' (x, j) h).1
                  · rcases Finset.mem_image.mp h with ⟨j', hj', heq⟩
                    exact (hjC ((Prod.mk.inj heq).2 ▸ hj')).elim
                exact hiu x ⟨hx, Finset.mem_filter.mpr ⟨hxm, hxlt⟩⟩
            · intro hjS; rintro ⟨i, ⟨hi, hmem⟩⟩; rw [hPeq] at hmem
              rcases Finset.mem_union.mp hmem with h | h
              · exact hc'.2 (fun hT => hjS (hS_iff.mp hT).1) ⟨i, hi, h⟩
              · rcases Finset.mem_image.mp h with ⟨j', hj', heq⟩
                exact hjS (hC_sub_S ((Prod.mk.inj heq).2 ▸ hj'))
  change Fintype.card {P : Finset (Fin N × Fin N) // partialComplete w (k + 1) P S} =
    if b ∈ S then 0
    else ∑ C ∈ (rowChoices b).filter (fun C => C ⊆ S),
      Fintype.card {P' : Finset (Fin N × Fin N) //
        partialComplete w k P' ((if first then S else insert b S) \ C)}
  by_cases hbS : b ∈ S
  · simp only [hbS, ↓reduceIte]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨P, hP⟩ => ((hbij P).mp hP).1 hbS⟩
  · simp only [hbS, ↓reduceIte]
    have hfilt_eq : ∀ (C : Finset (Fin N)) (P' : Finset (Fin N × Fin N)),
        (∀ p ∈ P', p.1.val < k) →
        rowOf k (P' ∪ C.image (fun j => (r, j))) = C ∧
        (P' ∪ C.image (fun j => (r, j))).filter (fun p => p.1.val < k) = P' := by
      intro C P' hP'
      constructor
      · ext j; simp only [rowOf, Finset.mem_image, Finset.mem_filter, Finset.mem_union, Prod.exists]
        constructor
        · rintro ⟨i, j', ⟨hmem, hi⟩, rfl⟩
          rcases hmem with h | ⟨j'', hj'', heq⟩
          · have hlt : i.val < k := hP' (i, j') h; omega
          · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact hj''
        · intro hj; exact ⟨r, j, ⟨Or.inr ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      · ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨h | ⟨_, _, heq⟩, hlt⟩
          · exact h
          · have : r = i := (Prod.mk.inj heq).1; rw [← this] at hlt; exact (lt_irrefl k hlt).elim
        · intro h; exact ⟨Or.inl h, hP' (i, j) h⟩
    let e : {P : Finset (Fin N × Fin N) // partialComplete w (k + 1) P S} ≃
        Σ C : {C : Finset (Fin N) // C ∈ (rowChoices b).filter (fun C => C ⊆ S)},
          {P' : Finset (Fin N × Fin N) //
            partialComplete w k P' ((if first then S else insert b S) \ C.1)} :=
      { toFun := fun ⟨P, hP⟩ =>
          have h := (hbij P).mp hP
          ⟨⟨rowOf k P, Finset.mem_filter.mpr ⟨h.2.1, h.2.2.1⟩⟩,
           ⟨P.filter (fun p => p.1.val < k), h.2.2.2.1⟩⟩
        invFun := fun ⟨⟨C, hC⟩, ⟨P', hP'⟩⟩ =>
          let P := P' ∪ C.image (fun j => (r, j))
          have hf := hfilt_eq C P' (fun p hp => (hP'.1 p hp).1)
          ⟨P, (hbij P).mpr ⟨hbS, by
            rw [hf.1, hf.2]
            exact ⟨(Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2, hP', rfl⟩⟩⟩
        left_inv := fun ⟨P, hP⟩ => Subtype.ext ((hbij P).mp hP).2.2.2.2.symm
        right_inv := fun ⟨⟨C, hC⟩, ⟨P', hP'⟩⟩ => by
          have hf := hfilt_eq C P' (fun p hp => (hP'.1 p hp).1)
          have hfun : ∀ (A B : Finset (Fin N)) (hAB : A = B)
              (Q₁ Q₂ : Finset (Fin N × Fin N))
              (hQ₁ : partialComplete w k Q₁ ((if first then S else insert b S) \ A))
              (hQ₂ : partialComplete w k Q₂ ((if first then S else insert b S) \ B)),
              Q₁ = Q₂ →
              (⟨Q₁, hQ₁⟩ : {P' // partialComplete w k P' ((if first then S else insert b S) \ A)}) ≍
              (⟨Q₂, hQ₂⟩ : {P' // partialComplete w k P' ((if first then S else insert b S) \ B)}) := by
            rintro _ _ rfl _ _ _ _ rfl; rfl
          exact Sigma.ext (Subtype.ext hf.1) (hfun _ _ hf.1 _ _ _ _ hf.2) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    exact Finset.sum_coe_sort ((rowChoices b).filter (fun C => C ⊆ S))
      (fun C => Fintype.card {P' : Finset (Fin N × Fin N) //
        partialComplete w k P' ((if first then S else insert b S) \ C)})

/-- Clean induction for `scanGo` in append order. -/
private lemma scanGo_append (first : Bool) (as bs : List (Fin N)) (f : Finset (Fin N) → ℕ) :
    scanGo first (as ++ bs) f =
      scanGo (if as.isEmpty then first else false) bs (scanGo first as f) := by
  induction as generalizing first f with
  | nil => simp [scanGo]
  | cons a as ih =>
    simp only [List.cons_append, scanGo, List.isEmpty_cons]
    rw [ih]; cases as <;> simp

lemma scanTop_take_eq_countPartial (w : Equiv.Perm (Fin N)) (k : ℕ) (hk : k ≤ N) :
    scanTop ((List.finRange k).map (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
      countPartial w k := by
  induction k with
  | zero =>
    funext S; simp only [List.finRange_zero, List.map_nil, scanTop, scanGo, countPartial_zero]
  | succ k ih =>
    have hkle : k ≤ N := Nat.le_of_succ_le hk
    have hklt : k < N := hk
    have hmap :
        (List.finRange (k + 1)).map (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        (List.finRange k).map (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hkle⟩) ++ [w ⟨k, hklt⟩] := by
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      simp [Function.comp_def]
    unfold scanTop; rw [hmap, scanGo_append]
    rw [show scanGo true ((List.finRange k).map (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hkle⟩))
        (fun S => if S = ∅ then 1 else 0) = countPartial w k from ih hkle]
    rw [show (if ((List.finRange k).map (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hkle⟩)).isEmpty
        then true else false) = decide (k = 0) by cases k <;> simp]
    funext S; simp only [scanGo]; exact (countPartial_succ w k hklt S).symm

/-- Row reversal `i ↦ N - 1 - i` on `Fin N`. -/
def revFin : Equiv.Perm (Fin N) := Fin.revPerm

private lemma revFin_val (x : Fin N) : (revFin x).val = 14 - x.val := by
  have hx := x.isLt
  change N - (x.val + 1) = 14 - x.val
  dsimp only [N]; omega

private lemma revFin_invol (x : Fin N) : revFin (revFin x) = x := by
  simp [revFin, Fin.revPerm]

private lemma revFin_lt_iff (a b : Fin N) : revFin a < revFin b ↔ b < a := by
  have ha := a.isLt; have hb := b.isLt
  simp only [Fin.lt_def, revFin_val, N] at ha hb ⊢; omega

private lemma revFin_lt_left (a b : Fin N) : revFin a < b ↔ revFin b < a := by
  have := revFin_lt_iff a (revFin b); simpa [revFin_invol] using this

private lemma lt_revFin_right (a b : Fin N) : a < revFin b ↔ b < revFin a := by
  have := revFin_lt_iff (revFin a) b; simpa [revFin_invol] using this

private def revP (P : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  P.image (fun p => (revFin p.1, p.2))

private lemma mem_revP (P : Finset (Fin N × Fin N)) (i j : Fin N) :
    (i, j) ∈ revP P ↔ (revFin i, j) ∈ P := by
  simp only [revP, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨i', j', h, heq⟩
    rcases Prod.mk.inj heq with ⟨hi, hj⟩
    have : i' = revFin i := by rw [← hi, revFin_invol]
    subst this; subst hj; exact h
  · intro h; exact ⟨revFin i, j, h, by simp [revFin_invol]⟩

private lemma revP_invol (P : Finset (Fin N × Fin N)) : revP (revP P) = P := by
  ext ⟨i, j⟩; rw [mem_revP, mem_revP, revFin_invol]

private lemma revFin_trans_symm (w : Equiv.Perm (Fin N)) (j : Fin N) :
    (revFin.trans w).symm j = revFin (w.symm j) := by
  apply (revFin.trans w).injective
  simp [Equiv.trans_apply, revFin_invol]

/-- Helper: reversing a `meetsWords` predicate reverses the strict sides cleanly. -/
private lemma meetsWords_rev (b : Fin N) (p : Fin N → Prop) :
    meetsWords (revFin b) (fun i => p (revFin i)) ↔ meetsWords b p := by
  unfold meetsWords
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · rintro ⟨i₀, hi₀⟩
      rcases h2 ⟨revFin i₀, (revFin_lt_iff _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨revFin i, ⟨(revFin_lt_left _ _).mpr hi, hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (revFin x) ⟨(revFin_lt_iff _ _).mpr hx, by simpa [revFin_invol] using hxp⟩
      simpa [revFin_invol] using congrArg revFin this
    · rintro ⟨i₀, hi₀⟩
      rcases h1 ⟨revFin i₀, (revFin_lt_iff _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨revFin i, ⟨(lt_revFin_right _ _).mpr hi, hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (revFin x) ⟨(revFin_lt_iff _ _).mpr hx, by simpa [revFin_invol] using hxp⟩
      simpa [revFin_invol] using congrArg revFin this
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · rintro ⟨i₀, hi₀⟩
      rcases h2 ⟨revFin i₀, (lt_revFin_right _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨revFin i, ⟨(revFin_lt_iff _ _).mpr (by simpa [revFin_invol] using hi), by simpa [revFin_invol] using hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (revFin x) ⟨(lt_revFin_right _ _).mpr hx, hxp⟩
      simpa [revFin_invol] using congrArg revFin this
    · rintro ⟨i₀, hi₀⟩
      rcases h1 ⟨revFin i₀, (revFin_lt_left _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨revFin i, ⟨(revFin_lt_iff _ _).mpr (by simpa [revFin_invol] using hi), by simpa [revFin_invol] using hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (revFin x) ⟨(revFin_lt_left _ _).mpr hx, hxp⟩
      simpa [revFin_invol] using congrArg revFin this

/-- Horizontal reflection preserves `rookCount`. -/
lemma rookCount_revRow (w : Equiv.Perm (Fin N)) :
    rookCount (revFin.trans w) = rookCount w := by
  unfold rookCount
  have hcomplete : ∀ P, complete (revFin.trans w) P ↔ complete w (revP P) := by
    intro P; unfold complete
    have hblk : (∀ i, (i, (revFin.trans w) i) ∉ P) ↔ (∀ i, (i, w i) ∉ revP P) := by
      constructor
      · intro h i hi; rw [mem_revP] at hi; exact h (revFin i) (by simpa [Equiv.trans_apply, revFin_invol] using hi)
      · intro h i hi; exact h (revFin i) ((mem_revP P (revFin i) _).mpr (by simpa [Equiv.trans_apply, revFin_invol] using hi))
    have hrow : (∀ i, meetsWords ((revFin.trans w) i) (fun j => (i, j) ∈ P)) ↔
        (∀ i, meetsWords (w i) (fun j => (i, j) ∈ revP P)) := by
      constructor
      · intro h i; convert h (revFin i) using 1
        · simp [Equiv.trans_apply, revFin_invol]
        · ext j; exact mem_revP P i j
      · intro h i; convert h (revFin i) using 1
        · simp [Equiv.trans_apply]
        · ext j; rw [mem_revP, revFin_invol]
    have hcol : (∀ j, meetsWords ((revFin.trans w).symm j) (fun i => (i, j) ∈ P)) ↔
        (∀ j, meetsWords (w.symm j) (fun i => (i, j) ∈ revP P)) := by
      refine forall_congr' fun j => ?_
      rw [revFin_trans_symm]
      have : (fun i => (i, j) ∈ P) = (fun i => (revFin i, j) ∈ revP P) := by
        funext i; exact propext (by rw [mem_revP, revFin_invol])
      rw [this]; exact meetsWords_rev (w.symm j) (fun i => (i, j) ∈ revP P)
    rw [hblk, hrow, hcol]
  let e : {P : Finset (Fin N × Fin N) // complete (revFin.trans w) P} ≃
      {P : Finset (Fin N × Fin N) // complete w P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨revP P, (hcomplete P).mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨revP P, (hcomplete (revP P)).mpr (by rwa [revP_invol])⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (revP_invol P)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (revP_invol P) }
  exact Fintype.card_congr e

/-- Vertical reflection `j ↦ N - 1 - j` preserves `rookCount`. -/
lemma rookCount_revCol (w : Equiv.Perm (Fin N)) :
    rookCount (w.trans revFin) = rookCount w := by
  unfold rookCount
  let mapP (P : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
    P.image (fun p => (p.1, revFin p.2))
  have hmem : ∀ P i j, (i, j) ∈ mapP P ↔ (i, revFin j) ∈ P := by
    intro P i j; simp only [mapP, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨i', j', h, heq⟩; rcases Prod.mk.inj heq with ⟨hi, hj⟩
      subst hi; have : j' = revFin j := by rw [← hj, revFin_invol]
      exact this ▸ h
    · intro h; exact ⟨i, revFin j, h, by simp [revFin_invol]⟩
  have hinv : ∀ P, mapP (mapP P) = P := fun P => by ext ⟨i, j⟩; rw [hmem, hmem, revFin_invol]
  have hsymm : ∀ j, (w.trans revFin).symm j = w.symm (revFin j) := fun j => by
    apply (w.trans revFin).injective; simp [Equiv.trans_apply, revFin_invol]
  have hcomplete : ∀ P, complete (w.trans revFin) P ↔ complete w (mapP P) := by
    intro P; unfold complete
    have hblk : (∀ i, (i, (w.trans revFin) i) ∉ P) ↔ (∀ i, (i, w i) ∉ mapP P) := by
      constructor
      · intro h i hi; rw [hmem] at hi; exact h i hi
      · intro h i hi; exact h i ((hmem P i (w i)).mpr (by simpa [Equiv.trans_apply] using hi))
    have hrow : (∀ i, meetsWords ((w.trans revFin) i) (fun j => (i, j) ∈ P)) ↔
        (∀ i, meetsWords (w i) (fun j => (i, j) ∈ mapP P)) := by
      refine forall_congr' fun i => ?_
      change meetsWords (revFin (w i)) (fun j => (i, j) ∈ P) ↔ meetsWords (w i) (fun j => (i, j) ∈ mapP P)
      have : (fun j => (i, j) ∈ P) = (fun j => (i, revFin j) ∈ mapP P) := by
        funext j; exact propext (by rw [hmem, revFin_invol])
      rw [this]; exact meetsWords_rev (w i) (fun j => (i, j) ∈ mapP P)
    have hcol : (∀ j, meetsWords ((w.trans revFin).symm j) (fun i => (i, j) ∈ P)) ↔
        (∀ j, meetsWords (w.symm j) (fun i => (i, j) ∈ mapP P)) := by
      constructor
      · intro h j; convert h (revFin j) using 1
        · rw [hsymm, revFin_invol]
        · ext i; exact hmem P i j
      · intro h j; rw [hsymm]; convert h (revFin j) using 1
        ext i; rw [hmem, revFin_invol]
    rw [hblk, hrow, hcol]
  let e : {P : Finset (Fin N × Fin N) // complete (w.trans revFin) P} ≃
      {P : Finset (Fin N × Fin N) // complete w P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨mapP P, (hcomplete P).mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨mapP P, (hcomplete (mapP P)).mpr (by rwa [hinv P])⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (hinv P)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (hinv P) }
  exact Fintype.card_congr e

/-- Exact complementary-cut identity at row 7 (top 7 rows paired with reversed bottom 8 rows). -/
theorem complementary_cut (w : Equiv.Perm (Fin N)) :
    rookCount w = ∑ S : Finset (Fin N), countPartial w 7 S * countPartial (revFin.trans w) 8 Sᶜ := by
  have hiff : ∀ (P : Finset (Fin N × Fin N)),
      complete w P ↔
      ∃ S : Finset (Fin N),
        partialComplete w 7 (P.filter (fun p => p.1.val < 7)) S ∧
        partialComplete (revFin.trans w) 8 ((revP P).filter (fun p => p.1.val < 8)) Sᶜ := by
    intro P
    constructor
    · rintro ⟨hblk, hrow, hcol⟩
      let S : Finset (Fin N) := Finset.univ.filter fun j =>
        if (w.symm j).val < 7 then ∃ i : Fin N, w.symm j < i ∧ i.val < 7 ∧ (i, j) ∈ P
        else ∃ i : Fin N, i.val < 7 ∧ (i, j) ∈ P
      refine ⟨S, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
        exact ⟨hlt, fun heq => hblk p.1 (by rwa [← heq])⟩
      · intro i hi; convert hrow i using 1; ext j; simp only [Finset.mem_filter, hi, and_true]
      · intro j; have hc := hcol j
        by_cases h7 : (w.symm j).val < 7
        · simp only [h7, ↓reduceIte]
          have hS : j ∈ S ↔ ∃ i : Fin N, w.symm j < i ∧ i.val < 7 ∧ (i, j) ∈ P := by simp [S, h7]
          refine ⟨?_, ?_, ?_⟩
          · intro hex; rcases hc.1 hex with ⟨i, ⟨hi, hmem⟩, hiu⟩
            refine ⟨i, ⟨hi, Finset.mem_filter.mpr ⟨hmem, lt_trans hi h7⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩; exact hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩
          · intro hjS; rcases hS.mp hjS with ⟨i, hi, hi7, hmem⟩
            rcases hc.2 ⟨i, hi⟩ with ⟨_, _, hiu⟩
            refine ⟨i, ⟨hi, Finset.mem_filter.mpr ⟨hmem, hi7⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩; exact (hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩).trans (hiu i ⟨hi, hmem⟩).symm
          · intro hjS; rintro ⟨i, ⟨hi, hmem⟩⟩
            exact hjS (hS.mpr ⟨i, hi, (Finset.mem_filter.mp hmem).2, (Finset.mem_filter.mp hmem).1⟩)
        · simp only [h7, ↓reduceIte]
          have hS : j ∈ S ↔ ∃ i : Fin N, i.val < 7 ∧ (i, j) ∈ P := by simp [S, h7]
          refine ⟨?_, ?_⟩
          · intro hjS; rcases hS.mp hjS with ⟨i, hi7, hmem⟩
            have hi_lt : i < w.symm j := by show i.val < (w.symm j).val; omega
            rcases hc.1 ⟨i, hi_lt⟩ with ⟨_, _, hiu⟩
            refine ⟨i, ⟨hi_lt, Finset.mem_filter.mpr ⟨hmem, hi7⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩; exact (hiu x ⟨hx, (Finset.mem_filter.mp hxm).1⟩).trans (hiu i ⟨hi_lt, hmem⟩).symm
          · intro hjS; rintro ⟨i, ⟨_, hmem⟩⟩
            exact hjS (hS.mpr ⟨i, (Finset.mem_filter.mp hmem).2, (Finset.mem_filter.mp hmem).1⟩)
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpR, hlt⟩
        exact ⟨hlt, fun heq => hblk (revFin p.1) (by
          have hpP := (mem_revP P p.1 p.2).mp hpR
          rwa [heq] at hpP)⟩
      · intro i hi; convert hrow (revFin i) using 1
        · rfl
        · funext j; exact propext (by simp only [Finset.mem_filter, hi, and_true]; exact mem_revP P i j)
      · intro j; rw [revFin_trans_symm]; have hc := hcol j
        by_cases h7 : (w.symm j).val < 7
        · have hnot8 : ¬ (revFin (w.symm j)).val < 8 := by rw [revFin_val]; omega
          simp only [hnot8, ↓reduceIte, Finset.mem_compl]
          have hS : j ∈ S ↔ ∃ i : Fin N, w.symm j < i ∧ i.val < 7 ∧ (i, j) ∈ P := by simp [S, h7]
          refine ⟨?_, ?_⟩
          · intro hjNS
            rcases hc.2 ⟨⟨14, by dsimp [N]; omega⟩, by show (w.symm j).val < 14; omega⟩ with ⟨i, ⟨hi, hmem⟩, hiu⟩
            have hi_ge7 : 7 ≤ i.val := by by_contra hlt; exact hjNS (hS.mpr ⟨i, hi, by omega, hmem⟩)
            refine ⟨revFin i, ⟨by rw [Fin.lt_def, revFin_val, revFin_val]; have := i.isLt; omega,
              Finset.mem_filter.mpr ⟨(mem_revP P (revFin i) j).mpr (by simpa [revFin_invol] using hmem),
                by rw [revFin_val]; omega⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩
            have hlt' : w.symm j < revFin x := by
              rw [Fin.lt_def] at hx ⊢; rw [revFin_val] at hx ⊢; have := x.isLt; omega
            have := hiu (revFin x) ⟨hlt', (mem_revP P x j).mp (Finset.mem_filter.mp hxm).1⟩
            simpa [revFin_invol] using congrArg revFin this
          · intro hjNS; rintro ⟨x, ⟨hx, hxm⟩⟩
            have hP' := (mem_revP P x j).mp (Finset.mem_filter.mp hxm).1
            have hlt' : w.symm j < revFin x := by
              rw [Fin.lt_def] at hx ⊢; rw [revFin_val] at hx ⊢; have := x.isLt; omega
            have hx8 : x.val < 8 := (Finset.mem_filter.mp hxm).2
            rcases hS.mp (not_not.mp hjNS) with ⟨i, hi, hi7, hmem⟩
            rcases hc.2 ⟨i, hi⟩ with ⟨_, _, hiu⟩
            have := congrArg Fin.val ((hiu (revFin x) ⟨hlt', hP'⟩).trans (hiu i ⟨hi, hmem⟩).symm)
            rw [revFin_val] at this; omega
        · have hlt8 : (revFin (w.symm j)).val < 8 := by rw [revFin_val]; have := (w.symm j).isLt; omega
          simp only [hlt8, ↓reduceIte, Finset.mem_compl]
          have hS : j ∈ S ↔ ∃ i : Fin N, i.val < 7 ∧ (i, j) ∈ P := by simp [S, h7]
          refine ⟨?_, ?_, ?_⟩
          · intro hex
            have hex2 : ∃ i : Fin N, w.symm j < i := by
              rcases hex with ⟨i, hi⟩
              exact ⟨revFin i, by rw [Fin.lt_def, revFin_val]; rw [Fin.lt_def, revFin_val] at hi; have := i.isLt; omega⟩
            rcases hc.2 hex2 with ⟨i, ⟨hi, hmem⟩, hiu⟩
            refine ⟨revFin i, ⟨(revFin_lt_iff _ _).mpr hi,
              Finset.mem_filter.mpr ⟨(mem_revP P (revFin i) j).mpr (by simpa [revFin_invol] using hmem),
                by rw [revFin_val]; have : (w.symm j).val < i.val := hi; omega⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩
            have hlt' : w.symm j < revFin x := by
              rw [Fin.lt_def] at hx ⊢; rw [revFin_val] at hx ⊢; have := x.isLt; omega
            have := hiu (revFin x) ⟨hlt', (mem_revP P x j).mp (Finset.mem_filter.mp hxm).1⟩
            simpa [revFin_invol] using congrArg revFin this
          · intro hjNS
            rcases hc.1 ⟨⟨0, by dsimp [N]; omega⟩, by show 0 < (w.symm j).val; omega⟩ with ⟨i, ⟨hi, hmem⟩, hiu⟩
            have hi_ge7 : 7 ≤ i.val := by by_contra hlt; exact hjNS (hS.mpr ⟨i, by omega, hmem⟩)
            refine ⟨revFin i, ⟨(revFin_lt_iff _ _).mpr hi,
              Finset.mem_filter.mpr ⟨(mem_revP P (revFin i) j).mpr (by simpa [revFin_invol] using hmem),
                by rw [revFin_val]; omega⟩⟩, ?_⟩
            rintro x ⟨hx, hxm⟩
            have hlt' : revFin x < w.symm j := by
              rw [Fin.lt_def] at hx ⊢; rw [revFin_val] at hx ⊢; have := x.isLt; omega
            have := hiu (revFin x) ⟨hlt', (mem_revP P x j).mp (Finset.mem_filter.mp hxm).1⟩
            simpa [revFin_invol] using congrArg revFin this
          · intro hjNS; rintro ⟨x, ⟨hx, hxm⟩⟩
            have hP' := (mem_revP P x j).mp (Finset.mem_filter.mp hxm).1
            have hlt' : revFin x < w.symm j := by
              rw [Fin.lt_def] at hx ⊢; rw [revFin_val] at hx ⊢; have := x.isLt; omega
            have hx8 : x.val < 8 := (Finset.mem_filter.mp hxm).2
            rcases hS.mp (not_not.mp hjNS) with ⟨i, hi7, hmem⟩
            rcases hc.1 ⟨i, by show i.val < (w.symm j).val; omega⟩ with ⟨_, _, hiu⟩
            have := congrArg Fin.val ((hiu (revFin x) ⟨hlt', hP'⟩).trans (hiu i ⟨by show i.val < (w.symm j).val; omega, hmem⟩).symm)
            rw [revFin_val] at this; omega
    · rintro ⟨S, hP1, hP2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        by_cases h7 : i.val < 7
        · exact (hP1.1 (i, w i) (Finset.mem_filter.mpr ⟨hi, h7⟩)).2 rfl
        · have hmem2 : (revFin i, w i) ∈ (revP P).filter (fun p => p.1.val < 8) :=
            Finset.mem_filter.mpr ⟨(mem_revP P (revFin i) (w i)).mpr (by simpa [revFin_invol] using hi),
              by rw [revFin_val]; omega⟩
          exact (hP2.1 (revFin i, w i) hmem2).2 (by simp [Equiv.trans_apply, revFin_invol])
      · intro i
        by_cases h7 : i.val < 7
        · convert hP1.2.1 i h7 using 1; ext j; simp only [Finset.mem_filter, h7, and_true]
        · convert hP2.2.1 (revFin i) (by rw [revFin_val]; omega) using 1
          · simp [Equiv.trans_apply, revFin_invol]
          · ext j; simp only [Finset.mem_filter, show (revFin i).val < 8 by rw [revFin_val]; omega, and_true]
            rw [mem_revP, revFin_invol]
      · intro j; have hc1 := hP1.2.2 j; have hc2 := hP2.2.2 j; rw [revFin_trans_symm] at hc2
        by_cases h7 : (w.symm j).val < 7
        · have hnot8 : ¬ (revFin (w.symm j)).val < 8 := by rw [revFin_val]; omega
          simp only [h7, ↓reduceIte] at hc1; simp only [hnot8, ↓reduceIte, Finset.mem_compl] at hc2
          refine ⟨?_, ?_⟩
          · intro hex; rcases hc1.1 hex with ⟨i, ⟨hi, hmem⟩, hiu⟩
            refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
            rintro x ⟨hx, hxm⟩; exact hiu x ⟨hx, Finset.mem_filter.mpr ⟨hxm, lt_trans hx h7⟩⟩
          · intro _
            by_cases hjS : j ∈ S
            · rcases hc1.2.1 hjS with ⟨i, ⟨hi, hmem⟩, hiu⟩
              refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
              rintro x ⟨hx, hxm⟩
              by_cases hx7 : x.val < 7
              · exact hiu x ⟨hx, Finset.mem_filter.mpr ⟨hxm, hx7⟩⟩
              · exfalso
                exact hc2.2 (not_not.mpr hjS) ⟨revFin x,
                  by rw [Fin.lt_def, revFin_val, revFin_val]; have : (w.symm j).val < x.val := hx; omega,
                  Finset.mem_filter.mpr ⟨(mem_revP P (revFin x) j).mpr (by simpa [revFin_invol] using hxm),
                    by rw [revFin_val]; omega⟩⟩
            · rcases hc2.1 hjS with ⟨i, ⟨hi, hmem⟩, hiu⟩
              refine ⟨revFin i, ⟨(lt_revFin_right _ _).mp hi,
                (mem_revP P i j).mp (Finset.mem_filter.mp hmem).1⟩, ?_⟩
              rintro x ⟨hx, hxm⟩
              by_cases hx7 : x.val < 7
              · exfalso; exact hc1.2.2 hjS ⟨x, hx, Finset.mem_filter.mpr ⟨hxm, hx7⟩⟩
              · have := hiu (revFin x) ⟨(revFin_lt_iff _ _).mpr hx,
                  Finset.mem_filter.mpr ⟨(mem_revP P (revFin x) j).mpr (by simpa [revFin_invol] using hxm),
                    by rw [revFin_val]; omega⟩⟩
                simpa [revFin_invol] using congrArg revFin this
        · have hlt8 : (revFin (w.symm j)).val < 8 := by rw [revFin_val]; have := (w.symm j).isLt; omega
          simp only [h7, ↓reduceIte] at hc1; simp only [hlt8, ↓reduceIte, Finset.mem_compl] at hc2
          refine ⟨?_, ?_⟩
          · intro _
            by_cases hjS : j ∈ S
            · rcases hc1.1 hjS with ⟨i, ⟨hi, hmem⟩, hiu⟩
              refine ⟨i, ⟨hi, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
              rintro x ⟨hx, hxm⟩
              by_cases hx7 : x.val < 7
              · exact hiu x ⟨hx, Finset.mem_filter.mpr ⟨hxm, hx7⟩⟩
              · exfalso
                exact hc2.2.2 (not_not.mpr hjS) ⟨revFin x,
                  (revFin_lt_iff _ _).mpr hx,
                  Finset.mem_filter.mpr ⟨(mem_revP P (revFin x) j).mpr (by simpa [revFin_invol] using hxm),
                    by rw [revFin_val]; omega⟩⟩
            · rcases hc2.2.1 hjS with ⟨i, ⟨hi, hmem⟩, hiu⟩
              refine ⟨revFin i, ⟨(revFin_lt_left _ _).mp hi,
                (mem_revP P i j).mp (Finset.mem_filter.mp hmem).1⟩, ?_⟩
              rintro x ⟨hx, hxm⟩
              by_cases hx7 : x.val < 7
              · exfalso; exact hc1.2 hjS ⟨x, hx, Finset.mem_filter.mpr ⟨hxm, hx7⟩⟩
              · have := hiu (revFin x) ⟨(revFin_lt_iff _ _).mpr hx,
                  Finset.mem_filter.mpr ⟨(mem_revP P (revFin x) j).mpr (by simpa [revFin_invol] using hxm),
                    by rw [revFin_val]; omega⟩⟩
                simpa [revFin_invol] using congrArg revFin this
          · intro hex
            have hex2 : ∃ i : Fin N, i < revFin (w.symm j) := by
              rcases hex with ⟨i, hi⟩
              exact ⟨revFin i, (revFin_lt_iff _ _).mpr hi⟩
            rcases hc2.1 hex2 with ⟨i, ⟨hi, hmem⟩, hiu⟩
            refine ⟨revFin i, ⟨(lt_revFin_right _ _).mp hi,
              (mem_revP P i j).mp (Finset.mem_filter.mp hmem).1⟩, ?_⟩
            rintro x ⟨hx, hxm⟩
            have hlt_x : revFin x < revFin (w.symm j) := (revFin_lt_iff _ _).mpr hx
            have hmem_x : (revFin x, j) ∈ (revP P).filter (fun p => p.1.val < 8) :=
              Finset.mem_filter.mpr ⟨(mem_revP P (revFin x) j).mpr (by simpa [revFin_invol] using hxm),
                by rw [revFin_val]; have := x.isLt; omega⟩
            have := hiu (revFin x) ⟨hlt_x, hmem_x⟩
            simpa [revFin_invol] using congrArg revFin this
  have hS_uniq : ∀ (P : Finset (Fin N × Fin N)) (S₁ S₂ : Finset (Fin N)),
      partialComplete w 7 (P.filter (fun p => p.1.val < 7)) S₁ →
      partialComplete w 7 (P.filter (fun p => p.1.val < 7)) S₂ → S₁ = S₂ := by
    intro P S₁ S₂ h1 h2; ext j
    have hc1 := h1.2.2 j; have hc2 := h2.2.2 j
    by_cases h7 : (w.symm j).val < 7
    · simp only [h7, ↓reduceIte] at hc1 hc2
      exact ⟨fun h => by by_contra hn; rcases hc1.2.1 h with ⟨i, hi, _⟩; exact hc2.2.2 hn ⟨i, hi⟩,
             fun h => by by_contra hn; rcases hc2.2.1 h with ⟨i, hi, _⟩; exact hc1.2.2 hn ⟨i, hi⟩⟩
    · simp only [h7, ↓reduceIte] at hc1 hc2
      exact ⟨fun h => by by_contra hn; rcases hc1.1 h with ⟨i, hi, _⟩; exact hc2.2 hn ⟨i, hi⟩,
             fun h => by by_contra hn; rcases hc2.1 h with ⟨i, hi, _⟩; exact hc1.2 hn ⟨i, hi⟩⟩
  have hsplit_eq : ∀ (P₁ P₂ : Finset (Fin N × Fin N)),
      (∀ p ∈ P₁, p.1.val < 7) → (∀ p ∈ P₂, p.1.val < 8) →
      (P₁ ∪ revP P₂).filter (fun p => p.1.val < 7) = P₁ ∧
      (revP (P₁ ∪ revP P₂)).filter (fun p => p.1.val < 8) = P₂ := by
    intro P₁ P₂ h1 h2; constructor
    · ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact h
        · have hlt2 : (revFin i).val < 8 := h2 (revFin i, j) ((mem_revP P₂ i j).mp h)
          rw [revFin_val] at hlt2; omega
      · intro h; exact ⟨Or.inl h, h1 (i, j) h⟩
    · ext ⟨i, j⟩; simp only [Finset.mem_filter, mem_revP, Finset.mem_union, revFin_invol]
      constructor
      · rintro ⟨h | h, hlt⟩
        · have hlt1 : (revFin i).val < 7 := h1 (revFin i, j) h; rw [revFin_val] at hlt1; omega
        · exact h
      · intro h; exact ⟨Or.inr h, h2 (i, j) h⟩
  unfold rookCount countPartial
  let e : {P : Finset (Fin N × Fin N) // complete w P} ≃
      Σ S : Finset (Fin N),
        {P₁ : Finset (Fin N × Fin N) // partialComplete w 7 P₁ S} ×
        {P₂ : Finset (Fin N × Fin N) // partialComplete (revFin.trans w) 8 P₂ Sᶜ} :=
    { toFun := fun ⟨P, hP⟩ =>
        let hex := (hiff P).mp hP
        ⟨hex.choose, ⟨_, hex.choose_spec.1⟩, ⟨_, hex.choose_spec.2⟩⟩
      invFun := fun ⟨S, ⟨P₁, hP1⟩, ⟨P₂, hP2⟩⟩ =>
        have hf := hsplit_eq P₁ P₂ (fun p hp => (hP1.1 p hp).1) (fun p hp => (hP2.1 p hp).1)
        ⟨P₁ ∪ revP P₂, (hiff (P₁ ∪ revP P₂)).mpr ⟨S, by rw [hf.1]; exact hP1, by rw [hf.2]; exact hP2⟩⟩
      left_inv := fun ⟨P, _⟩ => by
        apply Subtype.ext; ext ⟨i, j⟩
        simp only [Finset.mem_union, mem_revP, Finset.mem_filter, revFin_invol]
        by_cases h7 : i.val < 7
        · simp [h7, show ¬ (revFin i).val < 8 by rw [revFin_val]; omega]
        · simp [h7, show (revFin i).val < 8 by rw [revFin_val]; omega]
      right_inv := fun ⟨S, ⟨P₁, hP1⟩, ⟨P₂, hP2⟩⟩ => by
        have hf := hsplit_eq P₁ P₂ (fun p hp => (hP1.1 p hp).1) (fun p hp => (hP2.1 p hp).1)
        have hcomp : complete w (P₁ ∪ revP P₂) :=
          (hiff (P₁ ∪ revP P₂)).mpr ⟨S, by rw [hf.1]; exact hP1, by rw [hf.2]; exact hP2⟩
        let hex := (hiff (P₁ ∪ revP P₂)).mp hcomp
        have hSeq : hex.choose = S := hS_uniq (P₁ ∪ revP P₂) hex.choose S hex.choose_spec.1 (by rw [hf.1]; exact hP1)
        have hfun : ∀ (A B : Finset (Fin N)) (hAB : A = B)
            (Q₁ Q₁' Q₂ Q₂' : Finset (Fin N × Fin N))
            (h1 : partialComplete w 7 Q₁ A) (h1' : partialComplete w 7 Q₁' B)
            (h2 : partialComplete (revFin.trans w) 8 Q₂ Aᶜ)
            (h2' : partialComplete (revFin.trans w) 8 Q₂' Bᶜ),
            Q₁ = Q₁' → Q₂ = Q₂' →
            ((⟨Q₁, h1⟩, ⟨Q₂, h2⟩) :
              {P₁ // partialComplete w 7 P₁ A} × {P₂ // partialComplete (revFin.trans w) 8 P₂ Aᶜ}) ≍
            ((⟨Q₁', h1'⟩, ⟨Q₂', h2'⟩) :
              {P₁ // partialComplete w 7 P₁ B} × {P₂ // partialComplete (revFin.trans w) 8 P₂ Bᶜ}) := by
          rintro _ _ rfl _ _ _ _ _ _ _ _ rfl rfl; rfl
        exact Sigma.ext hSeq (hfun _ _ hSeq _ _ _ _ _ _ _ _ hf.1 hf.2) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun S _ => Fintype.card_prod _ _

/-- The set of `7` black columns appearing in rows `0..6`. -/
def topSet (w : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  (Finset.univ.filter (fun i : Fin N => i.val < 7)).image w

lemma card_topSet (w : Equiv.Perm (Fin N)) : (topSet w).card = 7 := by
  unfold topSet
  rw [Finset.card_image_of_injective _ w.injective]
  decide +kernel

/-- The `1,716` canonical cut sets: `7 ∉ T`, `|T| = 7`, and `|T ∩ {0..6}| ≥ 4`. -/
def isCanonicalCut (T : Finset (Fin N)) : Prop :=
  (⟨7, by decide⟩ : Fin N) ∉ T ∧ T.card = 7 ∧ 4 ≤ (T.filter (fun j : Fin N => j.val < 7)).card

/-- Horizontal & vertical reflections reduce every `w ∈ S_15` to a canonical cut. -/
theorem exists_canonical_cut (w : Equiv.Perm (Fin N)) :
    ∃ w' : Equiv.Perm (Fin N), rookCount w' = rookCount w ∧ isCanonicalCut (topSet w') := by
  have hnot7 : ∃ w₁ : Equiv.Perm (Fin N), rookCount w₁ = rookCount w ∧
      (⟨7, by decide⟩ : Fin N) ∉ topSet w₁ := by
    by_cases h7 : (⟨7, by decide⟩ : Fin N) ∉ topSet w
    · exact ⟨w, rfl, h7⟩
    · refine ⟨revFin.trans w, rookCount_revRow w, ?_⟩
      intro hmem
      simp only [topSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem h7
      push Not at h7
      rcases hmem with ⟨i, hi7, hiEq⟩
      rcases h7 with ⟨j, hj7, hjEq⟩
      have hrij : revFin i = j := w.injective (hiEq.trans hjEq.symm)
      have hval := congrArg Fin.val hrij
      rw [revFin_val] at hval; omega
  rcases hnot7 with ⟨w₁, hrc1, h7_1⟩
  by_cases hs : 4 ≤ ((topSet w₁).filter (fun j : Fin N => j.val < 7)).card
  · exact ⟨w₁, hrc1, h7_1, card_topSet w₁, hs⟩
  · refine ⟨w₁.trans revFin, (rookCount_revCol w₁).trans hrc1, ?_, card_topSet _, ?_⟩
    · intro hmem
      simp only [topSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.trans_apply] at hmem
      rcases hmem with ⟨i, hi7, hiEq⟩
      have hwi : w₁ i = ⟨7, by decide⟩ := by
        have := congrArg revFin hiEq
        rw [revFin_invol] at this
        simpa [show revFin ⟨7, by decide⟩ = ⟨7, by decide⟩ by decide +kernel] using this
      exact h7_1 (by simp only [topSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi7, hwi⟩)
    · have hpart : ((topSet w₁).filter (fun j : Fin N => j.val < 7)).card +
          ((topSet w₁).filter (fun j : Fin N => 7 < j.val)).card = 7 := by
        have hdisj : Disjoint ((topSet w₁).filter (fun j : Fin N => j.val < 7))
            ((topSet w₁).filter (fun j : Fin N => 7 < j.val)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hunion : (topSet w₁).filter (fun j : Fin N => j.val < 7) ∪
            (topSet w₁).filter (fun j : Fin N => 7 < j.val) = topSet w₁ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            have hne : j.val ≠ 7 := fun heq => h7_1 (by have : j = ⟨7, by decide⟩ := Fin.ext heq; exact this ▸ h)
            by_cases hlt : j.val < 7
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion, card_topSet]
      have hbij_gt : ((topSet (w₁.trans revFin)).filter (fun j : Fin N => j.val < 7)).card =
          ((topSet w₁).filter (fun j : Fin N => 7 < j.val)).card := by
        refine Finset.card_bij (fun j _ => revFin j) ?_ ?_ ?_
        · intro j hj
          simp only [topSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Equiv.trans_apply] at hj ⊢
          rcases hj.1 with ⟨i, hi7, hiEq⟩
          exact ⟨⟨i, hi7, by rw [← hiEq, revFin_invol]⟩, by rw [revFin_val]; omega⟩
        · intro a _ b _ hab; exact revFin.injective hab
        · intro j hj
          simp only [topSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Equiv.trans_apply] at hj ⊢
          rcases hj.1 with ⟨i, hi7, hiEq⟩
          exact ⟨revFin j, ⟨⟨i, hi7, by rw [hiEq]⟩, by rw [revFin_val]; have := j.isLt; omega⟩, revFin_invol j⟩
      rw [hbij_gt]; omega

end MaxRook15

-- SWAR Nat Lane Engine + SWAR rowStep + product_bound Soundness Library
-- Pure kernel-ready proofs (minimal imports, zero double quotes, complete proofs).

namespace SwarSound

open scoped BigOperators Classical

/-! ### Part A: Generic `W`-bit SWAR lane engine (`lane`, `packedLe`, `packedMax`) -/

def lane (W x i : Nat) : Nat := (x >>> (W * i)) &&& ((1 <<< W) - 1)

def mkGuard (W : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (1 <<< (W - 1)) ||| (mkGuard W n <<< W)

def mkFull (W n : Nat) : Nat := (1 <<< (W * n)) - 1

def packedLe (v u g : Nat) : Bool := (((u ||| g) - v) &&& g) == g

def packedMax (W a b g full : Nat) : Nat :=
  let d := ((a ||| g) - b) &&& g
  let m := (d - (d >>> (W - 1))) ||| d
  (a &&& m) ||| (b &&& (full ^^^ m))

lemma lane_eq_div_mod (W x i : Nat) : lane W x i = (x / (2 ^ W) ^ i) % 2 ^ W := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow, show (1 <<< W) - 1 = 2 ^ W - 1 by simp [Nat.shiftLeft_eq],
    Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul]

lemma lane_lt (W x i : Nat) : lane W x i < 2 ^ W := by
  rw [lane_eq_div_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))

lemma lane_zero (W i : Nat) : lane W 0 i = 0 := by
  simp [lane_eq_div_mod]

lemma lane_succ (W x i : Nat) : lane W x (i + 1) = lane W (x / 2 ^ W) i := by
  rw [lane_eq_div_mod, lane_eq_div_mod, Nat.div_div_eq_div_mul, Nat.pow_succ']

lemma testBit_lane (W x i t : Nat) :
    (lane W x i).testBit t = if t < W then x.testBit (W * i + t) else false := by
  unfold lane
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    show (1 <<< W) - 1 = 2 ^ W - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
  by_cases h : t < W <;> simp [h]

lemma eq_of_lane_eq {W a b : Nat} (hW : 1 ≤ W) (h : ∀ i, lane W a i = lane W b i) : a = b := by
  apply Nat.eq_of_testBit_eq; intro k
  have hdiv : W * (k / W) + k % W = k := Nat.div_add_mod k W
  have hmod : k % W < W := Nat.mod_lt k (by omega)
  have ht := congrArg (fun z => z.testBit (k % W)) (h (k / W))
  rw [testBit_lane, testBit_lane, if_pos hmod, if_pos hmod, hdiv] at ht
  exact ht

lemma lt_two_pow_of_testBit_eq_false {x n : Nat}
    (h : ∀ k, n ≤ k → x.testBit k = false) : x < 2 ^ n := by
  induction n generalizing x with
  | zero =>
    have hx : x = 0 := Nat.eq_of_testBit_eq fun k => by rw [h k (Nat.zero_le _), Nat.zero_testBit]
    subst hx; simp
  | succ n ih =>
    have hdiv : x / 2 < 2 ^ n := ih fun k hk => by
      rw [← Nat.testBit_succ]; exact h (k + 1) (by omega)
    rw [Nat.pow_succ]
    omega

lemma or_eq_add_of_and_eq_zero {a b : Nat} (h : a &&& b = 0) : a ||| b = a + b := by
  have htb0 : ∀ x : Nat, x.testBit 0 = decide (x % 2 = 1) := fun x => Nat.testBit_zero x
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have ha0 : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hb0 : b % 2 < 2 := Nat.mod_lt b (by omega)
      have ht0 := congrArg (fun z => z.testBit 0) h
      rw [Nat.testBit_and, Nat.zero_testBit, htb0 a, htb0 b] at ht0
      have hbit_add : a % 2 + b % 2 < 2 := by
        by_contra hge
        have h1a : a % 2 = 1 := by omega
        have h1b : b % 2 = 1 := by omega
        simp [h1a, h1b] at ht0
      have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_and, h,
          Nat.zero_testBit, Nat.zero_testBit]
      have hih := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) hdiv_and
      have hmod_or : (a ||| b) % 2 = a % 2 + b % 2 := by
        have h1 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        rw [htb0 (a ||| b), htb0 a, htb0 b] at h1
        have h1m : (a ||| b) % 2 = 1 ↔ (a % 2 = 1 ∨ b % 2 = 1) := by
          have := congrArg (· = true) h1
          simp [Bool.or_eq_true, decide_eq_true_eq] at this ⊢
        have hm : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
        omega
      have hdiv_or : (a ||| b) / 2 = a / 2 + b / 2 := by
        rw [← hih]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_or]
      have hre1 : a ||| b = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := (Nat.div_add_mod (a ||| b) 2).symm
      have hre2 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have hre3 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      omega

lemma pow_sub_one_add_self {W : Nat} (hW : 1 ≤ W) :
    2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
  have h1 : W = (W - 1) + 1 := by omega
  have h2 : 2 ^ W = 2 ^ (W - 1) * 2 := by conv_lhs => rw [h1, Nat.pow_succ]
  omega

lemma lt_pow_iff_lane_zero {W n x : Nat} (hW : 1 ≤ W) :
    x < 2 ^ (W * n) ↔ ∀ i, n ≤ i → lane W x i = 0 := by
  constructor
  · intro hx i hi
    rw [lane_eq_div_mod]
    have hpow : 2 ^ (W * n) ≤ (2 ^ W) ^ i := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left W hi)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow), Nat.zero_mod]
  · intro hz
    apply lt_two_pow_of_testBit_eq_false
    intro k hk
    have hq : n ≤ k / W := by
      by_contra hlt
      have : k / W + 1 ≤ n := by omega
      have h1 : W * (k / W) + k % W = k := Nat.div_add_mod k W
      have h2 : k % W < W := Nat.mod_lt k (by omega)
      have h3 : W * (k / W + 1) ≤ W * n := Nat.mul_le_mul_left W this
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega
    have hmod : k % W < W := Nat.mod_lt k (by omega)
    have ht := congrArg (fun z => z.testBit (k % W)) (hz (k / W) hq)
    rw [testBit_lane, if_pos hmod, Nat.div_add_mod, Nat.zero_testBit] at ht
    exact ht

lemma lane_or (W a b i : Nat) : lane W (a ||| b) i = (lane W a i) ||| (lane W b i) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, testBit_lane, testBit_lane, testBit_lane, Nat.testBit_or]
  split_ifs <;> simp

lemma lane_and (W a b i : Nat) : lane W (a &&& b) i = (lane W a i) &&& (lane W b i) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, testBit_lane, testBit_lane, testBit_lane, Nat.testBit_and]
  split_ifs <;> simp

lemma lane_xor (W a b i : Nat) : lane W (a ^^^ b) i = (lane W a i) ^^^ (lane W b i) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, testBit_lane, testBit_lane, testBit_lane, Nat.testBit_xor]
  split_ifs <;> simp

lemma lane_shiftLeft_lane (W a s i : Nat) :
    lane W (a <<< (W * s)) i = if s ≤ i then lane W a (i - s) else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane]
  by_cases ht : t < W
  · rw [if_pos ht, Nat.testBit_shiftLeft]
    by_cases hs : s ≤ i
    · rw [if_pos hs, testBit_lane, if_pos ht]
      have hle : W * s ≤ W * i + t := by
        have := Nat.mul_le_mul_left W hs; omega
      have hsub : W * i + t - W * s = W * (i - s) + t := by
        rw [Nat.mul_sub]; have := Nat.mul_le_mul_left W hs; omega
      simp [hle, hsub]
    · rw [if_neg hs, Nat.zero_testBit]
      have hlt : W * i + t < W * s := by
        have h1 : i + 1 ≤ s := by omega
        have h2 : W * (i + 1) ≤ W * s := Nat.mul_le_mul_left W h1
        rw [Nat.mul_add, Nat.mul_one] at h2; omega
      simp [show ¬ W * s ≤ W * i + t by omega]
  · rw [if_neg ht]
    split_ifs
    · rw [testBit_lane, if_neg ht]
    · exact Nat.zero_testBit t |>.symm

lemma lane_shiftRight_lane (W a s i : Nat) :
    lane W (a >>> (W * s)) i = lane W a (i + s) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane, testBit_lane]
  split_ifs
  · rw [Nat.testBit_shiftRight]; congr 1; rw [Nat.mul_add]; omega
  · rfl

lemma lane_add_of_no_carry {W a b : Nat} (hW : 1 ≤ W)
    (hnc : ∀ i, lane W a i + lane W b i < 2 ^ W) (i : Nat) :
    lane W (a + b) i = lane W a i + lane W b i := by
  set B := 2 ^ W
  have hB : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW; simpa [B] using this
  induction i generalizing a b with
  | zero =>
    have h0 : a % B + b % B < B := by simpa [lane_eq_div_mod, B] using hnc 0
    simp only [lane_eq_div_mod, Nat.pow_zero, Nat.div_one]
    have ha : a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
    have hb : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
    have hsum : a + b = B * (a / B + b / B) + (a % B + b % B) := by
      rw [Nat.mul_add]; omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  | succ i' ih =>
    have h0 : a % B + b % B < B := by simpa [lane_eq_div_mod, B] using hnc 0
    have hdiv : (a + b) / B = a / B + b / B := by
      have ha : a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
      have hb : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
      have hsum : a + b = B * (a / B + b / B) + (a % B + b % B) := by
        rw [Nat.mul_add]; omega
      rw [hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, Nat.add_zero]
    rw [lane_succ, lane_succ, lane_succ, hdiv]
    exact ih (fun j => by simpa [lane_succ] using hnc (j + 1))

lemma lane_mul_const_of_no_carry {W a c : Nat} (hW : 1 ≤ W)
    (hnc : ∀ i, lane W a i * c < 2 ^ W) (i : Nat) :
    lane W (a * c) i = lane W a i * c := by
  induction c generalizing i with
  | zero => simp [lane_zero]
  | succ c' ih =>
    rw [Nat.mul_succ, lane_add_of_no_carry hW]
    · rw [ih (fun j => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ c')) (hnc j)) i, Nat.mul_succ]
    · intro j
      rw [ih (fun k => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ c')) (hnc k)) j]
      simpa [Nat.mul_succ] using hnc j

/-- Shared base-`2^W` expansion lane extraction lemma: zero carries when `∀ j < m, f j < 2^W`! -/
lemma lane_sum_range_pow {W : Nat} (hW : 1 ≤ W) (f : Nat → Nat) (m : Nat)
    (hlt : ∀ j, j < m → f j < 2 ^ W) (i : Nat) :
    lane W ((Finset.range m).sum (fun j => f j * (2 ^ W) ^ j)) i =
      if i < m then f i else 0 := by
  have hterm : ∀ (k j : Nat), f k < 2 ^ W → lane W (f k * (2 ^ W) ^ k) j = if j = k then f k else 0 := by
    intro k j hfk
    rw [show f k * (2 ^ W) ^ k = f k <<< (W * k) by rw [Nat.shiftLeft_eq, Nat.pow_mul],
      lane_shiftLeft_lane]
    by_cases hkj : k ≤ j
    · rw [if_pos hkj]
      cases hsub : j - k with
      | zero =>
        rw [if_pos (by omega), lane_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hfk]
      | succ t =>
        rw [if_neg (by omega), lane_eq_div_mod]
        have hpow : 2 ^ W ≤ (2 ^ W) ^ (t + 1) := by
          rw [Nat.pow_succ']; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by omega)))
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hfk hpow), Nat.zero_mod]
    · rw [if_neg hkj, if_neg (by omega)]
  induction m generalizing i with
  | zero => simp [lane_zero]
  | succ m ih =>
    have hlt_m : ∀ j, j < m → f j < 2 ^ W := fun j hj => hlt j (Nat.lt_succ_of_lt hj)
    have hfm : f m < 2 ^ W := hlt m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, lane_add_of_no_carry hW]
    · rw [ih hlt_m i, hterm m i hfm]
      by_cases h1 : i < m
      · simp [h1, show i ≠ m by omega, show i < m + 1 by omega]
      · by_cases h2 : i = m
        · subst h2; simp
        · simp [h1, h2, show ¬ i < m + 1 by omega]
    · intro j
      rw [ih hlt_m j, hterm m j hfm]
      by_cases h1 : j < m
      · simp [h1, show j ≠ m by omega, hlt_m j h1]
      · by_cases h2 : j = m
        · subst h2; simp [hfm]
        · simp [h1, h2]; exact Nat.pow_pos (by omega)

lemma lane_mkGuard (W n i : Nat) (hW : 1 ≤ W) :
    lane W (mkGuard W n) i = if i < n then 2 ^ (W - 1) else 0 := by
  induction n generalizing i with
  | zero => simp [mkGuard, lane_zero]
  | succ n ih =>
    simp only [mkGuard]
    rw [lane_or, show (mkGuard W n <<< W) = (mkGuard W n <<< (W * 1)) by simp, lane_shiftLeft_lane]
    have hbit : lane W (1 <<< (W - 1)) i = if i = 0 then 2 ^ (W - 1) else 0 := by
      have hlt : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
      cases i with
      | zero =>
        simp only [ite_true, lane_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.mod_eq_of_lt hlt
      | succ i' =>
        simp only [Nat.succ_ne_zero, ite_false, lane_eq_div_mod, Nat.shiftLeft_eq, Nat.one_mul]
        have hpow : 2 ^ W ≤ (2 ^ W) ^ (i' + 1) := by
          rw [Nat.pow_succ']; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by omega)))
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow), Nat.zero_mod]
    rw [hbit]
    cases i with
    | zero => simp
    | succ i' =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.zero_or, show 1 ≤ i' + 1 by omega, ite_true,
        Nat.add_sub_cancel, ih i']
      by_cases h : i' < n <;> simp [h, show (i' + 1 < n + 1) ↔ i' < n by omega]

lemma lane_mkFull (W n i : Nat) (_hW : 1 ≤ W) :
    lane W (mkFull W n) i = if i < n then 2 ^ W - 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane]
  unfold mkFull
  rw [show (1 <<< (W * n)) - 1 = 2 ^ (W * n) - 1 by simp [Nat.shiftLeft_eq]]
  by_cases ht : t < W
  · rw [if_pos ht, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · have h1 : W * i + t < W * n := by
        have : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W hi
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      rw [if_pos hi, Nat.testBit_two_pow_sub_one, decide_eq_true h1, decide_eq_true ht]
    · have h1 : ¬ W * i + t < W * n := by
        have : W * n ≤ W * i := Nat.mul_le_mul_left W (by omega); omega
      rw [if_neg hi, Nat.zero_testBit, decide_eq_false h1]
  · rw [if_neg ht]
    split_ifs
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_false ht]
    · exact (Nat.zero_testBit t).symm

/-- Guard-bit zero check `(x &&& mkGuard W n = 0)` iff every lane `i < n` is `< 2^(W - 1)`. -/
lemma and_mkGuard_eq_zero_iff {W n x : Nat} (hW : 1 ≤ W) :
    x &&& mkGuard W n = 0 ↔ ∀ i, i < n → lane W x i < 2 ^ (W - 1) := by
  constructor
  · intro h0 i hi
    have hl := congrArg (fun z => lane W z i) h0
    rw [lane_and, lane_zero, lane_mkGuard W n i hW, if_pos hi] at hl
    have htb : (lane W x i).testBit (W - 1) = false := by
      have ht := congrArg (fun z => z.testBit (W - 1)) hl
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at ht
      exact ht
    apply lt_two_pow_of_testBit_eq_false
    intro k hk
    by_cases hkeq : k = W - 1
    · subst hkeq; exact htb
    · have hkW : W ≤ k := by omega
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt W x i) (Nat.pow_le_pow_right (by omega) hkW))
  · intro hlt
    apply eq_of_lane_eq hW; intro i
    rw [lane_and, lane_zero, lane_mkGuard W n i hW]
    split_ifs with hi
    · apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases ht : t = W - 1
      · subst ht
        have : (lane W x i).testBit (W - 1) = false := Nat.testBit_lt_two_pow (hlt i hi)
        simp [this]
      · simp [show W - 1 ≠ t by omega]
    · simp

/-- Fundamental borrow-free SWAR subtraction lemma:
If `∀ i < n, b_i < 2^(W-1)` and `a_i < 2^(W-1)` (and `a, b < 2^(W*n)`), then
`lane W ((a ||| g) - b) i = (lane W a i + 2^(W-1)) - lane W b i` for all `i < n` (and `0` for `i ≥ n`)! -/
lemma lane_swar_sub {W n a b : Nat} (hW : 1 ≤ W)
    (ha_lt : a < 2 ^ (W * n)) (hb_lt : b < 2 ^ (W * n))
    (ha_g : a &&& mkGuard W n = 0) (hb_g : b &&& mkGuard W n = 0) :
    b ≤ a ||| mkGuard W n ∧
    ∀ i, lane W ((a ||| mkGuard W n) - b) i =
      if i < n then lane W a i + 2 ^ (W - 1) - lane W b i else 0 := by
  set g := mkGuard W n
  have ha_lane : ∀ i, i < n → lane W a i < 2 ^ (W - 1) := (and_mkGuard_eq_zero_iff hW).mp ha_g
  have hb_lane : ∀ i, i < n → lane W b i < 2 ^ (W - 1) := (and_mkGuard_eq_zero_iff hW).mp hb_g
  have ha_hi : ∀ i, n ≤ i → lane W a i = 0 := (lt_pow_iff_lane_zero hW).mp ha_lt
  have hb_hi : ∀ i, n ≤ i → lane W b i = 0 := (lt_pow_iff_lane_zero hW).mp hb_lt
  have hpowW : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := pow_sub_one_add_self hW
  have ha_or_g : a ||| g = a + g := or_eq_add_of_and_eq_zero ha_g
  have hlane_ag : ∀ i, lane W (a ||| g) i = if i < n then lane W a i + 2 ^ (W - 1) else 0 := by
    intro i
    rw [ha_or_g, lane_add_of_no_carry hW]
    · rw [lane_mkGuard W n i hW]
      split_ifs with hi
      · rfl
      · rw [ha_hi i (by omega), Nat.zero_add]
    · intro j
      rw [lane_mkGuard W n j hW]
      split_ifs with hj
      · have := ha_lane j hj; omega
      · rw [ha_hi j (by omega)]; exact Nat.pow_pos (by omega)
  let dVal (i : Nat) : Nat := if i < n then lane W a i + 2 ^ (W - 1) - lane W b i else 0
  let d : Nat := (Finset.range n).sum (fun i => dVal i * (2 ^ W) ^ i)
  have hdVal_lt : ∀ i, dVal i < 2 ^ W := by
    intro i; dsimp only [dVal]; split_ifs with hi
    · have := ha_lane i hi; omega
    · exact Nat.pow_pos (by omega)
  have hlane_d : ∀ i, lane W d i = dVal i := by
    intro i; rw [lane_sum_range_pow hW dVal n (fun j _ => hdVal_lt j) i]
    dsimp only [dVal]; split_ifs <;> rfl
  have hadd : d + b = a ||| g := by
    apply eq_of_lane_eq hW; intro i
    rw [lane_add_of_no_carry hW, hlane_d i, hlane_ag i]
    · dsimp only [dVal]; split_ifs with hi
      · have := hb_lane i hi; omega
      · rw [hb_hi i (by omega), Nat.zero_add]
    · intro j; rw [hlane_d j]; dsimp only [dVal]; split_ifs with hj
      · have := ha_lane j hj; have := hb_lane j hj; omega
      · rw [hb_hi j (by omega)]; exact Nat.pow_pos (by omega)
  refine ⟨by omega, fun i => ?_⟩
  have hsub_eq : (a ||| g) - b = d := by omega
  rw [hsub_eq, hlane_d i]

/-- Shared guard-bit extraction helper for both `packedLe` and `packedMax`! -/
lemma and_guard_bit_eq {W a b : Nat} (hW : 1 ≤ W)
    (ha : a < 2 ^ (W - 1)) (hb : b < 2 ^ (W - 1)) :
    (a + 2 ^ (W - 1) - b) &&& 2 ^ (W - 1) =
      if b ≤ a then 2 ^ (W - 1) else 0 := by
  have hpowW : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := pow_sub_one_add_self hW
  set diff := a + 2 ^ (W - 1) - b
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases ht : t = W - 1
  · subst ht
    simp only [decide_true, Bool.and_true]
    by_cases hle : b ≤ a
    · rw [if_pos hle, Nat.testBit_two_pow_self]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hq : diff / 2 ^ (W - 1) = 1 :=
        Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; omega) (by omega)
      rw [hq]; rfl
    · rw [if_neg hle, Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow (by omega : diff < 2 ^ (W - 1))
  · have hne : W - 1 ≠ t := fun h => ht h.symm
    simp only [decide_eq_false hne, Bool.and_false]
    split_ifs
    · rw [Nat.testBit_two_pow, decide_eq_false hne]
    · exact (Nat.zero_testBit t).symm

/-- Soundness of `packedLe`: `packedLe v u (mkGuard W n) = true ↔ ∀ i < n, lane W v i ≤ lane W u i`! -/
theorem packedLe_eq_true_iff {W n v u : Nat} (hW : 1 ≤ W)
    (hv_lt : v < 2 ^ (W * n)) (hu_lt : u < 2 ^ (W * n))
    (hv_g : v &&& mkGuard W n = 0) (hu_g : u &&& mkGuard W n = 0) :
    packedLe v u (mkGuard W n) = true ↔ ∀ i, i < n → lane W v i ≤ lane W u i := by
  have hsub := (lane_swar_sub hW hu_lt hv_lt hu_g hv_g).2
  have hu_lane := (and_mkGuard_eq_zero_iff hW).mp hu_g
  have hv_lane := (and_mkGuard_eq_zero_iff hW).mp hv_g
  unfold packedLe
  rw [beq_iff_eq]
  constructor
  · intro heq i hi
    have hl := congrArg (fun z => lane W z i) heq
    rw [lane_and, hsub i, lane_mkGuard W n i hW] at hl
    simp only [hi, ite_true] at hl
    rw [and_guard_bit_eq hW (hu_lane i hi) (hv_lane i hi)] at hl
    by_contra hnot
    rw [if_neg hnot] at hl
    have : 0 < 2 ^ (W - 1) := Nat.pow_pos (by omega)
    omega
  · intro hle
    apply eq_of_lane_eq hW; intro i
    rw [lane_and, hsub i, lane_mkGuard W n i hW]
    by_cases hi : i < n
    · simp only [hi, ite_true]
      rw [and_guard_bit_eq hW (hu_lane i hi) (hv_lane i hi), if_pos (hle i hi)]
    · simp [hi]

/-- Soundness of `packedMax`: exact coordinatewise `max` on all `n` lanes, preserving guard bits and `< 2^(W*n)`! -/
theorem packedMax_spec {W n a b : Nat} (hW : 1 ≤ W)
    (ha_lt : a < 2 ^ (W * n)) (hb_lt : b < 2 ^ (W * n))
    (ha_g : a &&& mkGuard W n = 0) (hb_g : b &&& mkGuard W n = 0) :
    let res := packedMax W a b (mkGuard W n) (mkFull W n)
    res < 2 ^ (W * n) ∧ res &&& mkGuard W n = 0 ∧
    ∀ i, lane W res i = max (lane W a i) (lane W b i) := by
  set g := mkGuard W n
  set full := mkFull W n
  have hsub := (lane_swar_sub hW ha_lt hb_lt ha_g hb_g).2
  have ha_lane := (and_mkGuard_eq_zero_iff hW).mp ha_g
  have hb_lane := (and_mkGuard_eq_zero_iff hW).mp hb_g
  have ha_hi := (lt_pow_iff_lane_zero hW).mp ha_lt
  have hb_hi := (lt_pow_iff_lane_zero hW).mp hb_lt
  set d := ((a ||| g) - b) &&& g
  have hd_lane : ∀ i, lane W d i = if i < n ∧ lane W b i ≤ lane W a i then 2 ^ (W - 1) else 0 := by
    intro i
    dsimp only [d]; rw [lane_and, hsub i, lane_mkGuard W n i hW]
    by_cases hi : i < n
    · simp only [hi, ite_true, true_and]
      exact and_guard_bit_eq hW (ha_lane i hi) (hb_lane i hi)
    · simp [hi]
  have h1_tb : ∀ t : Nat, t ≠ 0 → (1 : Nat).testBit t = false := fun t ht => by
    apply Nat.testBit_lt_two_pow
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd_shr : ∀ i, lane W (d >>> (W - 1)) i = if i < n ∧ lane W b i ≤ lane W a i then 1 else 0 := by
    intro i
    apply Nat.eq_of_testBit_eq; intro t
    rw [testBit_lane]
    by_cases ht : t < W
    · rw [if_pos ht, Nat.testBit_shiftRight]
      by_cases ht0 : t = 0
      · subst ht0
        have htb := congrArg (fun z => z.testBit (W - 1)) (hd_lane i)
        rw [testBit_lane, if_pos (by omega)] at htb
        simp only [Nat.add_zero]
        rw [Nat.add_comm (W - 1), htb]
        split_ifs <;> simp
      · have hidx : W - 1 + (W * i + t) = W * (i + 1) + (t - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hidx]
        have htb := congrArg (fun z => z.testBit (t - 1)) (hd_lane (i + 1))
        rw [testBit_lane, if_pos (by omega)] at htb
        rw [htb]
        split_ifs
        · rw [Nat.testBit_two_pow, decide_eq_false (by omega), h1_tb t ht0]
        · rw [Nat.testBit_two_pow, decide_eq_false (by omega), Nat.zero_testBit]
        · rw [Nat.zero_testBit, h1_tb t ht0]
        · rw [Nat.zero_testBit, Nat.zero_testBit]
    · rw [if_neg ht]
      split_ifs
      · exact (h1_tb t (by omega)).symm
      · exact (Nat.zero_testBit t).symm
  have hd_sub : ∀ i, lane W (d - (d >>> (W - 1))) i =
      if i < n ∧ lane W b i ≤ lane W a i then 2 ^ (W - 1) - 1 else 0 := by
    let qVal (i : Nat) : Nat := if i < n ∧ lane W b i ≤ lane W a i then 2 ^ (W - 1) - 1 else 0
    let q : Nat := (Finset.range n).sum (fun i => qVal i * (2 ^ W) ^ i)
    have hq_lt : ∀ i, qVal i < 2 ^ W := by
      intro i; dsimp only [qVal]; split_ifs
      · have : 2 ^ (W - 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
        have : 0 < 2 ^ (W - 1) := Nat.pow_pos (by omega); omega
      · exact Nat.pow_pos (by omega)
    have hlane_q : ∀ i, lane W q i = qVal i := by
      intro i; rw [lane_sum_range_pow hW qVal n (fun j _ => hq_lt j) i]
      dsimp only [qVal]; split_ifs <;> simp_all
    have hadd : q + (d >>> (W - 1)) = d := by
      apply eq_of_lane_eq hW; intro i
      rw [lane_add_of_no_carry hW, hlane_q i, hd_shr i, hd_lane i]
      · dsimp only [qVal]; split_ifs
        · have : 1 ≤ 2 ^ (W - 1) := Nat.pow_pos (by omega); omega
        · rfl
      · intro j; rw [hlane_q j, hd_shr j]; dsimp only [qVal]; split_ifs
        · have : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
          have : 1 ≤ 2 ^ (W - 1) := Nat.pow_pos (by omega); omega
        · exact Nat.pow_pos (by omega)
    have hq_eq : d - (d >>> (W - 1)) = q := by omega
    intro i; rw [hq_eq, hlane_q i]
  set m := (d - (d >>> (W - 1))) ||| d
  have hm_lane : ∀ i, lane W m i = if i < n ∧ lane W b i ≤ lane W a i then 2 ^ W - 1 else 0 := by
    intro i
    dsimp only [m]; rw [lane_or, hd_sub i, hd_lane i]
    split_ifs with h
    · apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases ht1 : t < W - 1
      · simp [ht1, show t < W by omega]
      · by_cases ht2 : t = W - 1
        · subst ht2; simp [show W - 1 < W by omega]
        · simp [ht1, show W - 1 ≠ t by omega, show ¬ t < W by omega]
    · simp
  have hres_lane : ∀ i, lane W (packedMax W a b g full) i = max (lane W a i) (lane W b i) := by
    intro i
    unfold packedMax
    change lane W ((a &&& m) ||| (b &&& (full ^^^ m))) i = max (lane W a i) (lane W b i)
    rw [lane_or, lane_and, lane_and, lane_xor, hm_lane i, lane_mkFull W n i hW]
    by_cases hi : i < n
    · rw [if_pos hi]
      by_cases hle : lane W b i ≤ lane W a i
      · simp only [hi, hle, and_self, ite_true, Nat.xor_self, Nat.and_zero, Nat.or_zero]
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt W a i), max_eq_left hle]
      · simp only [hi, hle, and_false, ite_false, Nat.and_zero, Nat.xor_zero, Nat.zero_or]
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt W b i), max_eq_right (by omega)]
    · simp [hi, ha_hi i (by omega), hb_hi i (by omega)]
  refine ⟨?_, ?_, hres_lane⟩
  · rw [lt_pow_iff_lane_zero hW]
    intro i hi; rw [hres_lane i, ha_hi i hi, hb_hi i hi]; simp
  · rw [and_mkGuard_eq_zero_iff hW]
    intro i hi; rw [hres_lane i]; exact max_lt (ha_lane i hi) (hb_lane i hi)

/-! ### Part B: SWAR `rowStep` (`mkMask`, `sumLeft`, `sumHidden`, `compressSWAR`) -/

/-- Generic lane mask builder: lane `u < lanes` gets `2^W - 1` iff `P u = true`, else `0`. -/
def mkMaskGo (W : Nat) (P : Nat → Bool) (u acc : Nat) : Nat → Nat
  | 0 => acc
  | r + 1 =>
      let acc' := if P u then acc ||| (((1 <<< W) - 1) <<< (W * u)) else acc
      mkMaskGo W P (u + 1) acc' r

def mkMask (W lanes : Nat) (P : Nat → Bool) : Nat := mkMaskGo W P 0 0 lanes

lemma lane_mkMaskGo (W : Nat) (_hW : 1 ≤ W) (P : Nat → Bool) (u acc rem i : Nat) :
    lane W (mkMaskGo W P u acc rem) i =
      if u ≤ i ∧ i < u + rem then
        if P i then 2 ^ W - 1 else lane W acc i
      else lane W acc i := by
  induction rem generalizing u acc with
  | zero =>
    simp only [mkMaskGo, Nat.add_zero]
    have : ¬ (u ≤ i ∧ i < u) := by omega
    simp [this]
  | succ r ih =>
    simp only [mkMaskGo]
    rw [ih (u + 1) _]
    have hacc' : lane W (if P u then acc ||| (((1 <<< W) - 1) <<< (W * u)) else acc) i =
        if i = u ∧ P u then 2 ^ W - 1 else lane W acc i := by
      by_cases hp : P u = true
      · rw [if_pos hp, lane_or, lane_shiftLeft_lane]
        by_cases hiu : i = u
        · subst hiu
          simp only [Nat.le_refl, ite_true, Nat.sub_self, hp, and_self]
          have hl : lane W ((1 <<< W) - 1) 0 = 2 ^ W - 1 := by
            rw [lane_eq_div_mod, Nat.pow_zero, Nat.div_one, show (1 <<< W) - 1 = 2 ^ W - 1 by simp [Nat.shiftLeft_eq]]
            exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega))
          rw [hl]
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
          by_cases ht : t < W
          · simp [ht]
          · have hlt_t : lane W acc i < 2 ^ t :=
              lt_of_lt_of_le (lane_lt W acc i) (Nat.pow_le_pow_right (by omega) (by omega))
            simp [ht, Nat.testBit_lt_two_pow hlt_t]
        · have hfalse : ¬ (i = u ∧ P u = true) := fun h => hiu h.1
          rw [if_neg hfalse]
          by_cases hle : u ≤ i
          · rw [if_pos hle]
            have hgt : 1 ≤ i - u := by omega
            have hl : lane W ((1 <<< W) - 1) (i - u) = 0 := by
              rw [lane_eq_div_mod, show (1 <<< W) - 1 = 2 ^ W - 1 by simp [Nat.shiftLeft_eq]]
              have hpow : 2 ^ W ≤ (2 ^ W) ^ (i - u) := by
                conv_lhs => rw [← Nat.pow_one (2 ^ W)]
                exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hgt
              rw [Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) hpow), Nat.zero_mod]
            rw [hl, Nat.or_zero]
          · rw [if_neg hle, Nat.or_zero]
      · rw [if_neg hp]
        have hfalse : ¬ (i = u ∧ P u = true) := fun h => hp h.2
        rw [if_neg hfalse]
    rw [hacc']
    by_cases hiu : i = u
    · subst hiu
      have h1 : ¬ (i + 1 ≤ i ∧ i < i + 1 + r) := by omega
      have h2 : i ≤ i ∧ i < i + (r + 1) := by omega
      simp only [h1, ite_false, h2, ite_true, true_and]
    · have hiff : (u + 1 ≤ i ∧ i < u + 1 + r) ↔ (u ≤ i ∧ i < u + (r + 1)) := by omega
      simp only [hiu, false_and, ite_false]
      by_cases h : u + 1 ≤ i ∧ i < u + 1 + r
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun x => h (hiff.mpr x))]

lemma lane_and_mkMask {W lanes : Nat} (hW : 1 ≤ W) (P : Nat → Bool) (x i : Nat) :
    lane W (x &&& mkMask W lanes P) i = if i < lanes ∧ P i then lane W x i else 0 := by
  rw [lane_and, mkMask, lane_mkMaskGo W hW P 0 0 lanes i, lane_zero]
  simp only [Nat.zero_le, true_and, Nat.zero_add]
  by_cases hi : i < lanes
  · rw [if_pos hi]
    by_cases hp : P i
    · simp only [hi, hp, and_self, ite_true]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt W x i)]
    · simp [hi, hp]
  · simp [hi]

/-- SWAR `sumShift` covering both `sumLeft` and `sumRight` from `swar_s7.lean`! -/
def sumShift (W : Nat) (notM : List Nat) (x j : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      let nj := notM.getD j 0
      ((x &&& nj) <<< (W * (1 <<< j))) + sumShift W notM x (j + 1) r

/-- Exact lane semantics of `sumShift`: sums `lane W x (u ^^^ (1 <<< k))` over `k ∈ [j, j + cnt)` with `u.testBit k = true`! -/
lemma lane_sumShift {W lanes : Nat} (hW : 1 ≤ W) (notM : List Nat) (x j cnt : Nat)
    (hnotM : ∀ k, j ≤ k → k < j + cnt → notM.getD k 0 = mkMask W lanes (fun u => !u.testBit k))
    (hcap : ∀ u, (Finset.Ico j (j + cnt)).sum (fun k =>
      if u.testBit k ∧ (u ^^^ (1 <<< k)) < lanes then lane W x (u ^^^ (1 <<< k)) else 0) < 2 ^ W)
    (u : Nat) :
    lane W (sumShift W notM x j cnt) u =
      (Finset.Ico j (j + cnt)).sum (fun k =>
        if u.testBit k ∧ (u ^^^ (1 <<< k)) < lanes then lane W x (u ^^^ (1 <<< k)) else 0) := by
  induction cnt generalizing j u with
  | zero => simp [sumShift, lane_zero]
  | succ r ih =>
    simp only [sumShift]
    have hnot_j : notM.getD j 0 = mkMask W lanes (fun v => !v.testBit j) := hnotM j (Nat.le_refl _) (by omega)
    have hterm_lane : ∀ v, lane W ((x &&& notM.getD j 0) <<< (W * (1 <<< j))) v =
        if v.testBit j ∧ (v ^^^ (1 <<< j)) < lanes then lane W x (v ^^^ (1 <<< j)) else 0 := by
      intro v
      rw [lane_shiftLeft_lane, hnot_j, lane_and_mkMask hW]
      by_cases htb : v.testBit j = true
      · have hge : 1 <<< j ≤ v := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          by_contra hlt
          have := Nat.testBit_lt_two_pow (by omega : v < 2 ^ j)
          rw [htb] at this; cases this
        have hsub_xor : v - (1 <<< j) = v ^^^ (1 <<< j) := by
          have h1 : (v ^^^ (1 <<< j)) &&& (1 <<< j) = 0 := by
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            by_cases htj : j = t
            · subst htj; simp [htb]
            · simp [htj]
          have h2 : (v ^^^ (1 <<< j)) ||| (1 <<< j) = v := by
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_or, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            by_cases htj : j = t
            · subst htj; simp [htb]
            · simp [htj]
          have h3 := or_eq_add_of_and_eq_zero h1
          rw [h2] at h3; omega
        rw [if_pos hge, hsub_xor]
        simp [htb]
      · have hbf : v.testBit j = false := Bool.eq_false_iff.mpr htb
        simp only [hbf, Bool.false_eq_true, false_and, ite_false]
        split_ifs with hge hcond
        · exfalso
          have hbit_sub : (v - (1 <<< j)).testBit j = true := by
            have hge2 : 2 ^ j ≤ v := by simpa [Nat.shiftLeft_eq] using hge
            have hdiv : (v - 2 ^ j) / 2 ^ j = v / 2 ^ j - 1 := by
              have hadd : (v - 2 ^ j) + 2 ^ j = v := Nat.sub_add_cancel hge2
              have hdiv2 : ((v - 2 ^ j) + 2 ^ j) / 2 ^ j = (v - 2 ^ j) / 2 ^ j + 1 :=
                Nat.add_div_right _ (Nat.pow_pos (by omega))
              rw [hadd] at hdiv2; rw [hdiv2, Nat.add_sub_cancel]
            have htb_iff : ∀ x : Nat, x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := fun x => by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
              have hm : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
              by_cases h1 : (x / 2 ^ j) % 2 = 1 <;> simp [h1] <;> omega
            have hv_even : (v / 2 ^ j) % 2 = 0 := by
              rw [htb_iff] at hbf
              have hm : (v / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
              by_cases h1 : (v / 2 ^ j) % 2 = 1
              · simp [h1] at hbf
              · omega
            have hv_pos : 1 ≤ v / 2 ^ j := Nat.div_pos hge2 (Nat.pow_pos (by omega))
            rw [Nat.shiftLeft_eq, Nat.one_mul, htb_iff, hdiv]
            have : (v / 2 ^ j - 1) % 2 = 1 := by omega
            simp [this]
          simp [hbit_sub] at hcond
        · rfl
        · rfl
    have hIco : Finset.Ico j (j + (r + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + r)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hih := ih (j + 1) (fun k hk1 hk2 => hnotM k (by omega) (by omega)) (fun v => by
      have hv := hcap v
      rw [hIco, Finset.sum_insert (by simp)] at hv
      omega) u
    rw [lane_add_of_no_carry hW, hterm_lane u, hih, hIco, Finset.sum_insert (by simp)]
    intro v
    rw [hterm_lane v]
    have hihv := ih (j + 1) (fun k hk1 hk2 => hnotM k (by omega) (by omega)) (fun w => by
      have hw := hcap w
      rw [hIco, Finset.sum_insert (by simp)] at hw
      omega) v
    rw [hihv]
    have hv := hcap v
    rw [hIco, Finset.sum_insert (by simp)] at hv
    exact hv

/-- SWAR `sumHidden` from `swar_s7.lean`: multiplies popcount-`p` lanes by `rPrev - p + 1`! -/
def sumHidden (popM : List Nat) (x rPrev hLen p : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      let add :=
        if p <= rPrev then
          let kh := rPrev - p
          if kh < hLen then (x &&& (popM.getD p 0)) * (kh + 1) else 0
        else 0
      add + sumHidden popM x rPrev hLen (p + 1) r

lemma lane_sumHidden {W lanes : Nat} (hW : 1 ≤ W) (popFn : Nat → Nat)
    (popM : List Nat) (x rPrev hLen p cnt : Nat)
    (hpopM : ∀ q, p ≤ q → q < p + cnt → popM.getD q 0 = mkMask W lanes (fun u => popFn u == q))
    (hcap : ∀ u, u < lanes → p ≤ popFn u → popFn u < p + cnt →
      popFn u ≤ rPrev → rPrev - popFn u < hLen → lane W x u * (rPrev - popFn u + 1) < 2 ^ W)
    (u : Nat) :
    lane W (sumHidden popM x rPrev hLen p cnt) u =
      if u < lanes ∧ p ≤ popFn u ∧ popFn u < p + cnt ∧ popFn u ≤ rPrev ∧ rPrev - popFn u < hLen then
        lane W x u * (rPrev - popFn u + 1)
      else 0 := by
  induction cnt generalizing p u with
  | zero =>
    simp only [sumHidden, lane_zero, Nat.add_zero]
    rw [if_neg (by omega)]
  | succ r ih =>
    simp only [sumHidden]
    have hpm : popM.getD p 0 = mkMask W lanes (fun v => popFn v == p) := hpopM p (Nat.le_refl _) (by omega)
    set term := if p ≤ rPrev then if rPrev - p < hLen then (x &&& popM.getD p 0) * (rPrev - p + 1) else 0 else 0
    have hterm_lane : ∀ v, lane W term v =
        if v < lanes ∧ popFn v = p ∧ p ≤ rPrev ∧ rPrev - p < hLen then lane W x v * (rPrev - p + 1) else 0 := by
      intro v
      dsimp only [term]
      by_cases h1 : p ≤ rPrev
      · by_cases h2 : rPrev - p < hLen
        · simp only [h1, h2, ite_true, hpm]
          rw [lane_mul_const_of_no_carry hW]
          · rw [lane_and_mkMask hW]
            by_cases hv : v < lanes ∧ popFn v = p
            · simp [hv.1, hv.2]
            · have hnot1 : ¬ (v < lanes ∧ (popFn v == p) = true) := fun h => hv ⟨h.1, beq_iff_eq.mp h.2⟩
              rw [if_neg hnot1, Nat.zero_mul, if_neg (by tauto)]
          · intro w
            rw [lane_and_mkMask hW]
            by_cases hw : w < lanes ∧ (popFn w == p) = true
            · rw [if_pos hw]
              have hpw : popFn w = p := beq_iff_eq.mp hw.2
              simpa [hpw] using hcap w hw.1 (by omega) (by omega) (by omega) (by omega)
            · rw [if_neg hw, Nat.zero_mul]; exact Nat.pow_pos (by omega)
        · simp [h1, h2, lane_zero]
      · simp [h1, lane_zero]
    have hih : ∀ v, lane W (sumHidden popM x rPrev hLen (p + 1) r) v =
        if v < lanes ∧ p + 1 ≤ popFn v ∧ popFn v < p + 1 + r ∧ popFn v ≤ rPrev ∧ rPrev - popFn v < hLen then
          lane W x v * (rPrev - popFn v + 1)
        else 0 := fun v => ih (p + 1) (fun q hq1 hq2 => hpopM q (by omega) (by omega))
      (fun w hw1 hw2 hw3 hw4 hw5 => hcap w hw1 (by omega) (by omega) hw4 hw5) v
    rw [lane_add_of_no_carry hW, hterm_lane u, hih u]
    · by_cases hu : u < lanes ∧ popFn u = p ∧ p ≤ rPrev ∧ rPrev - p < hLen
      · have hnot : ¬ (u < lanes ∧ p + 1 ≤ popFn u ∧ popFn u < p + 1 + r ∧ popFn u ≤ rPrev ∧ rPrev - popFn u < hLen) := by omega
        have hcond : u < lanes ∧ p ≤ popFn u ∧ popFn u < p + (r + 1) ∧ popFn u ≤ rPrev ∧ rPrev - popFn u < hLen := by omega
        rw [if_pos hu, if_neg hnot, if_pos hcond, Nat.add_zero, hu.2.1]
      · rw [if_neg hu, Nat.zero_add]
        have hiff : (u < lanes ∧ p + 1 ≤ popFn u ∧ popFn u < p + 1 + r ∧ popFn u ≤ rPrev ∧ rPrev - popFn u < hLen) ↔
            (u < lanes ∧ p ≤ popFn u ∧ popFn u < p + (r + 1) ∧ popFn u ≤ rPrev ∧ rPrev - popFn u < hLen) := by
          constructor <;> intro h
          · exact ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩
          · refine ⟨h.1, ?_, by omega, h.2.2.2.1, h.2.2.2.2⟩
            by_contra hlt; apply hu; exact ⟨h.1, by omega, by omega, by omega⟩
        by_cases h : u < lanes ∧ p + 1 ≤ popFn u ∧ popFn u < p + 1 + r ∧ popFn u ≤ rPrev ∧ rPrev - popFn u < hLen
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun x => h (hiff.mpr x))]
    · intro v
      rw [hterm_lane v, hih v]
      by_cases hv : v < lanes ∧ popFn v = p ∧ p ≤ rPrev ∧ rPrev - p < hLen
      · have hnot : ¬ (v < lanes ∧ p + 1 ≤ popFn v ∧ popFn v < p + 1 + r ∧ popFn v ≤ rPrev ∧ rPrev - popFn v < hLen) := by omega
        rw [if_pos hv, if_neg hnot, Nat.add_zero]
        simpa [hv.2.1] using hcap v hv.1 (by omega) (by omega) (by omega) (by omega)
      · rw [if_neg hv, Nat.zero_add]
        split_ifs with h2
        · exact hcap v h2.1 (by omega) (by omega) h2.2.2.2.1 h2.2.2.2.2
        · exact Nat.pow_pos (by omega)

/-! ### Part C: `read_coefficient`, `compressSWAR_eq_sum`, `projected_join`, and `product_bound` -/

/-- Extract the exact coefficient of `D ^ target` from `∑ p ∈ I, w p * D ^ (e p)` when `∑ p ∈ I, w p < D`! -/
theorem read_coefficient {ι : Type*} (I : Finset ι) (w e : ι → Nat) (D target : Nat)
    (hsmall : ∑ p ∈ I, w p < D) :
    ((∑ p ∈ I, w p * D ^ e p) / D ^ target) % D =
      ∑ p ∈ I.filter (fun p => e p = target), w p := by
  have hDpos : 0 < D := by
    have : 0 ≤ ∑ p ∈ I, w p := Nat.zero_le _; omega
  have hDp : 0 < D ^ target := Nat.pow_pos hDpos
  let lo := I.filter (fun p => e p < target)
  let eqS := I.filter (fun p => e p = target)
  let hi := I.filter (fun p => target < e p)
  have hpart : ∑ p ∈ I, w p * D ^ e p =
      (∑ p ∈ lo, w p * D ^ e p) + (∑ p ∈ eqS, w p) * D ^ target +
      (∑ p ∈ hi, w p * D ^ (e p - target - 1)) * D ^ (target + 1) := by
    have hdisj1 : Disjoint lo eqS := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hdisj2 : Disjoint (lo ∪ eqS) hi := Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp hb).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (lo ∪ eqS) ∪ hi = I := by
      ext p; simp only [lo, eqS, hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy (e p) target with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr ⟨h, h3⟩
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    congr 1
    · congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by
        have hgt : target < e p := (Finset.mem_filter.mp hp).2
        rw [Nat.mul_assoc, ← Nat.pow_add]
        congr 2; omega
  have hlo_lt : ∑ p ∈ lo, w p * D ^ e p < D ^ target := by
    cases target with
    | zero =>
      have hemp : lo = ∅ := by ext p; simp [lo]
      simp [hemp]
    | succ t =>
      have h1 : ∑ p ∈ lo, w p * D ^ e p ≤ ∑ p ∈ lo, w p * D ^ t :=
        Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hDpos (by have := (Finset.mem_filter.mp hp).2; omega))
      rw [← Finset.sum_mul] at h1
      have h2 : ∑ p ∈ lo, w p ≤ ∑ p ∈ I, w p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h3 : (∑ p ∈ lo, w p) * D ^ t < D * D ^ t := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 hsmall) (Nat.pow_pos hDpos)
      rw [Nat.pow_succ']
      exact lt_of_le_of_lt h1 h3
  have heq_lt : ∑ p ∈ eqS, w p < D :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hsmall
  rw [hpart, Nat.pow_succ]
  set A := ∑ p ∈ lo, w p * D ^ e p
  set B := ∑ p ∈ eqS, w p
  set C := ∑ p ∈ hi, w p * D ^ (e p - target - 1)
  have hre : A + B * D ^ target + C * (D ^ target * D) = A + (B + C * D) * D ^ target := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm D (D ^ target), ← Nat.mul_assoc]; omega
  rw [hre, Nat.add_mul_div_right _ _ hDp, Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt heq_lt]

/-- Soundness of `compressSWAR` (horizontal lane sum via ONE `Nat.mul` with `allOnes`!) from `swar_s7.lean`! -/
theorem compressSWAR_eq_sum {W lanes y : Nat} (hW : 1 ≤ W) (hlanes : 1 ≤ lanes)
    (hy_lt : y < 2 ^ (W * lanes))
    (hsum_lt : (Finset.range lanes).sum (fun u => lane W y u) < 2 ^ W) :
    let allOnes := ((1 <<< (lanes * W)) - 1) / ((1 <<< W) - 1)
    (((y * allOnes) >>> ((lanes - 1) * W)) &&& ((1 <<< W) - 1)) =
      (Finset.range lanes).sum (fun u => lane W y u) := by
  set D := 2 ^ W
  have hD : 2 ≤ D := by
    have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW; simpa [D] using this
  have hgeom : (Finset.range lanes).sum (fun i => D ^ i) * (D - 1) = D ^ lanes - 1 := by
    clear hy_lt hsum_lt hlanes
    induction lanes with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_sub, Nat.mul_one, Nat.pow_succ]
      have h1 : 1 ≤ D ^ n := Nat.pow_pos (by omega)
      have h2 : D ^ n ≤ D ^ n * D := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hallOnes : ((1 <<< (lanes * W)) - 1) / ((1 <<< W) - 1) = (Finset.range lanes).sum (fun i => D ^ i) := by
    rw [show (1 <<< (lanes * W)) - 1 = D ^ lanes - 1 by simp [D, Nat.shiftLeft_eq, Nat.mul_comm, Nat.pow_mul],
        show (1 <<< W) - 1 = D - 1 by simp [D, Nat.shiftLeft_eq], ← hgeom, Nat.mul_div_cancel _ (by omega)]
  have hy_expand : y = (Finset.range lanes).sum (fun u => lane W y u * D ^ u) := by
    apply eq_of_lane_eq hW; intro i
    rw [lane_sum_range_pow hW (fun u => lane W y u) lanes (fun j _ => lane_lt W y j) i]
    by_cases hi : i < lanes
    · rw [if_pos hi]
    · rw [if_neg hi]; exact (lt_pow_iff_lane_zero hW).mp hy_lt i (by omega)
  -- Express `y * allOnes` as a double sum over `I = range lanes ×ˢ range lanes` and apply `read_coefficient`!
  dsimp only
  rw [hallOnes, show ((1 <<< W) - 1) = D - 1 by simp [D, Nat.shiftLeft_eq],
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ ((lanes - 1) * W) = D ^ (lanes - 1) by simp [D, Nat.mul_comm, Nat.pow_mul]]
  -- Actually `∑ p ∈ range lanes ×ˢ range lanes, w p = lanes * ∑ y_u` might exceed `D`;
  -- instead sum ONLY over `u < lanes` and `i < lanes`: Notice `read_coefficient` only needs `∑_{u+i < lanes-1}`!
  -- Even simpler: compute `(y * allOnes)` directly via `y * ∑_{i=0}^{lanes-1} D^i = ∑_{u, i} y_u * D^{u+i}`
  -- grouped by `k = u + i`: for `k = lanes - 1`, `u` ranges over ALL `0..lanes-1` with unique `i = lanes - 1 - u`!
  have hprod : y * (Finset.range lanes).sum (fun i => D ^ i) =
      (Finset.range (2 * lanes)).sum (fun k =>
        ((Finset.range lanes).filter (fun u => u ≤ k ∧ k - u < lanes)).sum (fun u => lane W y u) * D ^ k) := by
    conv_lhs => rw [hy_expand, Finset.sum_mul]
    have h1 : (Finset.range lanes).sum (fun u => lane W y u * D ^ u * (Finset.range lanes).sum (fun i => D ^ i)) =
        ((Finset.range lanes) ×ˢ (Finset.range lanes)).sum (fun p => lane W y p.1 * D ^ (p.1 + p.2)) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2) (t := Finset.range (2 * lanes))
      (fun p hp => by rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Finset.mem_range] at h1 h2 ⊢; omega)]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun u _ => (u, k - u)) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huR, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huR, Finset.mem_range.mpr h2⟩, by omega⟩
    · intro a _ b _ heq; exact (Prod.mk.inj heq).1
    · rintro ⟨u, i⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
      rcases Finset.mem_product.mp hprod with ⟨hu, hi⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨hu, by omega, by rw [Finset.mem_range] at hi; omega⟩, ?_⟩
      ext; rfl; omega
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨_, h1, _⟩; dsimp only; congr 2; omega
  -- Every coefficient `c_k ≤ ∑_{u < lanes} lane W y u < D`, so `y * allOnes` is in base-D with ZERO carries!
  let c (k : Nat) : Nat := ((Finset.range lanes).filter (fun u => u ≤ k ∧ k - u < lanes)).sum (fun u => lane W y u)
  have hc_lt : ∀ k, c k < D := fun k =>
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hsum_lt
  have hbase : ∀ (m : Nat),
      ((Finset.range m).sum (fun k => c k * D ^ k) / D ^ (lanes - 1)) % D =
        if lanes - 1 < m then c (lanes - 1) else 0 := by
    intro m
    have hl := lane_sum_range_pow hW c m (fun j _ => hc_lt j) (lanes - 1)
    simpa [lane_eq_div_mod, D] using hl
  rw [hprod, hbase (2 * lanes), if_pos (by omega)]
  dsimp only [c]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- `projected_join` + `product_bound` (exact match to `corashallit`'s `agent.txt` L83–110)! -/
theorem projected_join {n : Nat} (K L : Finset (Fin n))
    (f g a b : Finset (Fin n) → Nat) (r : Nat)
    (support : ∀ S, f S ≠ 0 → S.card = r)
    (up : ∀ S, f S ≤ a (K ∩ S)) (down : ∀ S, g S ≤ b (L ∩ S))
    (cover : K ∪ L = Finset.univ) (cost : Fin n → Nat) :
    let key := fun U => ∑ i ∈ (K ∩ L) ∩ U, cost i
    let e := fun p : Finset (Fin n) × Finset (Fin n) =>
      (key p.1 + p.1.card) + (key p.2 + (Kᶜ \ p.2).card)
    ∑ S : Finset (Fin n), f S * g Sᶜ ≤
      ∑ p ∈ (K.powerset ×ˢ L.powerset).filter (fun p => e p = (∑ i ∈ K ∩ L, cost i) + r),
        a p.1 * b p.2 := by
  intro key e
  -- Map each `S` with `f S ≠ 0` injectively to `(K ∩ S, L ∩ Sᶜ)` in the filtered product!
  have hmaps : ∀ S : Finset (Fin n), f S ≠ 0 →
      (K ∩ S, L ∩ Sᶜ) ∈ (K.powerset ×ˢ L.powerset).filter (fun p => e p = (∑ i ∈ K ∩ L, cost i) + r) := by
    intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
      Finset.mem_powerset.mpr Finset.inter_subset_left⟩, ?_⟩
    dsimp only [e, key]
    -- 1. `((K ∩ L) ∩ (K ∩ S))` and `((K ∩ L) ∩ (L ∩ Sᶜ))` partition `K ∩ L`!
    have hdisj : Disjoint ((K ∩ L) ∩ (K ∩ S)) ((K ∩ L) ∩ (L ∩ Sᶜ)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hiS : i ∈ S := (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2
      have hiSc : i ∈ Sᶜ := (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      exact (Finset.mem_compl.mp hiSc) hiS
    have hunion : ((K ∩ L) ∩ (K ∩ S)) ∪ ((K ∩ L) ∩ (L ∩ Sᶜ)) = K ∩ L := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    have hkey_sum : (∑ i ∈ (K ∩ L) ∩ (K ∩ S), cost i) + (∑ i ∈ (K ∩ L) ∩ (L ∩ Sᶜ), cost i) =
        ∑ i ∈ K ∩ L, cost i := by
      rw [← Finset.sum_union hdisj, hunion]
    -- 2. `Kᶜ \ (L ∩ Sᶜ) = Kᶜ ∩ S` (since `Kᶜ ⊆ L` from `K ∪ L = univ`)!
    have hKc_sub_L : Kᶜ ⊆ L := by
      intro i hi
      have hmem : i ∈ K ∪ L := cover.symm ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hmem).resolve_left (Finset.mem_compl.mp hi)
    have hKc_eq : Kᶜ \ (L ∩ Sᶜ) = Kᶜ ∩ S := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
      constructor
      · rintro ⟨hiNK, hnot⟩
        refine ⟨hiNK, ?_⟩
        by_contra hiNS
        exact hnot ⟨hKc_sub_L (Finset.mem_compl.mpr hiNK), hiNS⟩
      · rintro ⟨hiNK, hiS⟩
        exact ⟨hiNK, fun h => h.2 hiS⟩
    have hcard_sum : (K ∩ S).card + (Kᶜ \ (L ∩ Sᶜ)).card = S.card := by
      rw [hKc_eq]
      have hd : Disjoint (K ∩ S) (Kᶜ ∩ S) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
      have hu : (K ∩ S) ∪ (Kᶜ ∩ S) = S := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hSr : S.card = r := support S hS
    omega
  have hinj : ∀ S1 S2 : Finset (Fin n),
      (K ∩ S1, L ∩ S1ᶜ) = (K ∩ S2, L ∩ S2ᶜ) → S1 = S2 := by
    intro S1 S2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext i
    have hmem : i ∈ K ∪ L := cover.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hmem with hiK | hiL
    · have hm := congrArg (fun X => i ∈ X) h1
      simpa [hiK] using hm
    · have hm := congrArg (fun X => i ∈ X) h2
      simp only [Finset.mem_inter, Finset.mem_compl, hiL, true_and] at hm
      exact not_iff_not.mp hm.to_iff
  let I0 := Finset.univ.filter (fun S : Finset (Fin n) => f S ≠ 0)
  have hLHS : ∑ S : Finset (Fin n), f S * g Sᶜ = ∑ S ∈ I0, f S * g Sᶜ := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro S _ hnot
    have hf0 : f S = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
    simp [hf0]
  rw [hLHS]
  calc ∑ S ∈ I0, f S * g Sᶜ
      ≤ ∑ S ∈ I0, a (K ∩ S) * b (L ∩ Sᶜ) :=
        Finset.sum_le_sum fun S _ => Nat.mul_le_mul (up S) (down Sᶜ)
    _ = ∑ p ∈ I0.image (fun S => (K ∩ S, L ∩ Sᶜ)), a p.1 * b p.2 := by
        rw [Finset.sum_image (fun S1 _ S2 _ h => hinj S1 S2 h)]
    _ ≤ ∑ p ∈ (K.powerset ×ˢ L.powerset).filter (fun p => e p = (∑ i ∈ K ∩ L, cost i) + r),
          a p.1 * b p.2 := by
        refine Finset.sum_le_sum_of_subset ?_
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
        exact hmaps S (Finset.mem_filter.mp hS).2

/-- `product_bound`: ONE GMP `Nat.mul` bounds the entire `2^n` complementary join! -/
theorem product_bound {n : Nat} (K L : Finset (Fin n))
    (f g a b : Finset (Fin n) → Nat) (r D : Nat)
    (support : ∀ S, f S ≠ 0 → S.card = r)
    (up : ∀ S, f S ≤ a (K ∩ S)) (down : ∀ S, g S ≤ b (L ∩ S))
    (cover : K ∪ L = Finset.univ) (cost : Fin n → Nat)
    (small : (∑ U ∈ K.powerset, a U) * (∑ V ∈ L.powerset, b V) < D) :
    let key := fun U => ∑ i ∈ (K ∩ L) ∩ U, cost i
    let x := ∑ U ∈ K.powerset, a U * D ^ (key U + U.card)
    let y := ∑ V ∈ L.powerset, b V * D ^ (key V + (Kᶜ \ V).card)
    ∑ S : Finset (Fin n), f S * g Sᶜ ≤ (x * y / D ^ ((∑ i ∈ K ∩ L, cost i) + r)) % D := by
  intro key x y
  let I := K.powerset ×ˢ L.powerset
  let w := fun p : Finset (Fin n) × Finset (Fin n) => a p.1 * b p.2
  let e := fun p : Finset (Fin n) × Finset (Fin n) =>
    (key p.1 + p.1.card) + (key p.2 + (Kᶜ \ p.2).card)
  have h : ∑ p ∈ I, w p < D := by
    simpa only [I, w, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul] using small
  have eq : x * y = ∑ p ∈ I, w p * D ^ e p := by
    unfold x y I w e
    rw [Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl; intro U _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro V _
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_add]
  rw [eq, read_coefficient I w e D _ h]
  exact projected_join K L f g a b r support up down cover cost

/-! ### Part D: Generic Adjoint (Backward) DP Soundness (`1,587 / 1,716` cuts at ZERO branching!) -/

/-- Generic adjoint-step soundness: if `⟨step c v, w⟩ = ⟨v, adjStep c w⟩` and `adjStep` is monotone,
then any backward subset-DP envelope `ψ` satisfying `ψ (Q ∪ {c}) ≤ ...` gives
`⟨scan (c_0 :: ... :: c_{k-1}) v0, w_end⟩ ≤ ⟨v0, ψ Q0⟩`! -/
theorem adjoint_chain_le {ι α : Type*} [Fintype ι] [DecidableEq α]
    (step : Finset α → α → (ι → Nat) → (ι → Nat))
    (adjStep : Finset α → α → (ι → Nat) → (ι → Nat))
    (hadj : ∀ (Q : Finset α) (c : α) (v w : ι → Nat),
      (∑ i : ι, step Q c v i * w i) = ∑ j : ι, v j * adjStep Q c w j)
    (_hmono : ∀ (Q : Finset α) (c : α) {w1 w2 : ι → Nat},
      (∀ i, w1 i ≤ w2 i) → ∀ j, adjStep Q c w1 j ≤ adjStep Q c w2 j)
    (ψ : Finset α → ι → Nat) (wEnd : ι → Nat) (A : Finset α)
    (hbase : ∀ i, wEnd i ≤ ψ A i)
    (hstep : ∀ (Q : Finset α) (c : α), Q ⊆ A → c ∈ A → c ∉ Q →
      ∀ j, adjStep Q c (ψ (insert c Q)) j ≤ ψ Q j) :
    ∀ (Q : Finset α) (cs : List α) (v : ι → Nat),
      Q ⊆ A → cs.Nodup → (∀ c ∈ cs, c ∈ A ∧ c ∉ Q) →
      (Q ∪ cs.toFinset = A) →
      (∑ i : ι, (cs.foldl (fun (acc : Finset α × (ι → Nat)) c => (insert c acc.1, step acc.1 c acc.2)) (Q, v)).2 i * wEnd i) ≤
      ∑ j : ι, v j * ψ Q j := by
  intro Q cs
  induction cs generalizing Q with
  | nil =>
    intro v _ _ _ hU
    simp only [List.toFinset_nil, Finset.union_empty] at hU
    subst hU
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hbase i)
  | cons c rest ih =>
    intro v hQA hnd hmem hU
    have hc_in_A : c ∈ A := (hmem c List.mem_cons_self).1
    have hc_not_Q : c ∉ Q := (hmem c List.mem_cons_self).2
    have hnd' := List.nodup_cons.mp hnd
    have hQ'_sub : insert c Q ⊆ A := Finset.insert_subset hc_in_A hQA
    have hmem' : ∀ x ∈ rest, x ∈ A ∧ x ∉ insert c Q := by
      intro x hx
      refine ⟨(hmem x (List.mem_cons_of_mem _ hx)).1, ?_⟩
      intro hmem_ins
      rcases Finset.mem_insert.mp hmem_ins with rfl | hxQ
      · exact hnd'.1 hx
      · exact (hmem x (List.mem_cons_of_mem _ hx)).2 hxQ
    have hU' : insert c Q ∪ rest.toFinset = A := by
      rw [← hU, List.toFinset_cons]
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hih := ih (insert c Q) (step Q c v) hQ'_sub hnd'.2 hmem' hU'
    calc ∑ i : ι, ((c :: rest).foldl (fun (acc : Finset α × (ι → Nat)) x => (insert x acc.1, step acc.1 x acc.2)) (Q, v)).2 i * wEnd i
        ≤ ∑ i : ι, step Q c v i * ψ (insert c Q) i := hih
      _ = ∑ j : ι, v j * adjStep Q c (ψ (insert c Q)) j := hadj Q c v (ψ (insert c Q))
      _ ≤ ∑ j : ι, v j * ψ Q j :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hstep Q c hQA hc_in_A hc_not_Q j)

/-! ### Part E: `O(1)` `geomOnes` / `runMask` & `O(log K)` `spread` / `collapse` Soundness (`swar_run_env_test.lean`) -/

def geomOnes (n step : Nat) : Nat :=
  if n == 0 then 0 else ((1 <<< (n * step)) - 1) / ((1 <<< step) - 1)

def runMask (W lanes stride d v : Nat) : Nat :=
  if v >= d then 0 else
  let period := d * stride
  let nBlocks := (lanes + period - 1) / period
  let block := ((1 <<< (W * stride)) - 1) <<< (W * v * stride)
  (block * geomOnes nBlocks (W * period)) &&& ((1 <<< (W * lanes)) - 1)

def spreadGo (K B pad : Nat) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, j + 1 =>
      let half := 1 <<< j
      let slotW := 2 * half * (B + pad)
      let nSlots := (K + 2 * half - 1) / (2 * half)
      let g := geomOnes nSlots slotW
      let loM := ((1 <<< (half * B)) - 1) * g
      let hiM := (((1 <<< (half * B)) - 1) <<< (half * B)) * g
      spreadGo K B pad ((cur &&& loM) ||| ((cur &&& hiM) <<< (half * pad))) j

def collapseGo (K B pad : Nat) : Nat → Nat → Nat → Nat
  | cur, _, 0 => cur
  | cur, j, r + 1 =>
      let half := 1 <<< j
      let slotW := 2 * half * (B + pad)
      let nSlots := (K + 2 * half - 1) / (2 * half)
      let g := geomOnes nSlots slotW
      let loM := ((1 <<< (half * B)) - 1) * g
      let hiM := (((1 <<< (half * B)) - 1) <<< (half * (B + pad))) * g
      collapseGo K B pad ((cur &&& loM) + ((cur &&& hiM) >>> (half * pad))) (j + 1) r

lemma geomOnes_eq_sum (n step : Nat) (hs : 1 ≤ step) :
    geomOnes n step = (Finset.range n).sum (fun i => (2 ^ step) ^ i) := by
  unfold geomOnes
  cases n with
  | zero => simp
  | succ m =>
    have hne : (m + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m)
    rw [hne, if_neg Bool.false_ne_true]
    set D := 2 ^ step
    have hD : 2 ≤ D := by
      have : 2 ^ 1 ≤ 2 ^ step := Nat.pow_le_pow_right (by omega) hs; simpa [D] using this
    have hgeom : ∀ k, (Finset.range k).sum (fun i => D ^ i) * (D - 1) = D ^ k - 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_sub, Nat.mul_one, Nat.pow_succ]
        have h1 : 1 ≤ D ^ k := Nat.pow_pos (by omega)
        have h2 : D ^ k ≤ D ^ k * D := Nat.le_mul_of_pos_right _ (by omega)
        omega
    rw [show (1 <<< ((m + 1) * step)) - 1 = D ^ (m + 1) - 1 by simp [D, Nat.shiftLeft_eq, Nat.mul_comm, Nat.pow_mul],
        show (1 <<< step) - 1 = D - 1 by simp [D, Nat.shiftLeft_eq],
        ← hgeom (m + 1), Nat.mul_div_cancel _ (by omega)]

lemma testBit_mul_geomOnes {n step block : Nat} (hs : 1 ≤ step) (hblk : block < 2 ^ step) (k : Nat) :
    (block * geomOnes n step).testBit k = (decide (k / step < n) && block.testBit (k % step)) := by
  rw [geomOnes_eq_sum n step hs, Finset.mul_sum]
  have hl := lane_sum_range_pow hs (fun _ => block) n (fun _ _ => hblk) (k / step)
  have hmod : k % step < step := Nat.mod_lt k (by omega)
  have htb := congrArg (fun z => z.testBit (k % step)) hl
  rw [testBit_lane, if_pos hmod, Nat.div_add_mod] at htb
  rw [htb]
  by_cases hq : k / step < n
  · simp [hq]
  · simp [hq]

lemma lane_runMask {W lanes stride d v : Nat} (hW : 1 ≤ W) (hstr : 1 ≤ stride) (hd : 1 ≤ d)
    (hv : v < d) (i : Nat) :
    lane W (runMask W lanes stride d v) i =
      if i < lanes ∧ (i / stride) % d = v then 2 ^ W - 1 else 0 := by
  unfold runMask
  have hnv : ¬ v ≥ d := by omega
  rw [if_neg hnv]
  set period := d * stride
  have hp_pos : 1 ≤ period := Nat.mul_pos hd hstr
  set nBlocks := (lanes + period - 1) / period
  set block := ((1 <<< (W * stride)) - 1) <<< (W * v * stride)
  have hblk_lt : block < 2 ^ (W * period) := by
    dsimp only [block]
    rw [Nat.shiftLeft_eq, show (1 <<< (W * stride)) - 1 = 2 ^ (W * stride) - 1 by simp [Nat.shiftLeft_eq]]
    have h1 : (2 ^ (W * stride) - 1) * 2 ^ (W * v * stride) < 2 ^ (W * stride) * 2 ^ (W * v * stride) :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos (by omega))
    have h2 : 2 ^ (W * stride) * 2 ^ (W * v * stride) ≤ 2 ^ (W * period) := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have hvs : (v + 1) * stride ≤ d * stride := Nat.mul_le_mul_right stride hv
      have : W * stride + W * v * stride = W * ((v + 1) * stride) := by
        rw [Nat.mul_assoc W v stride, ← Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [this]; exact Nat.mul_le_mul_left W hvs
    exact lt_of_lt_of_le h1 h2
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane]
  by_cases ht : t < W
  · rw [if_pos ht, Nat.testBit_and, testBit_mul_geomOnes (Nat.mul_pos hW hp_pos) hblk_lt,
      show (1 <<< (W * lanes)) - 1 = 2 ^ (W * lanes) - 1 by simp [Nat.shiftLeft_eq],
      Nat.testBit_two_pow_sub_one]
    have hbit_lt : W * i + t < W * lanes ↔ i < lanes := by
      constructor
      · intro hlt; by_contra hge
        have : W * lanes ≤ W * i := Nat.mul_le_mul_left W (by omega); omega
      · intro hi
        have : W * (i + 1) ≤ W * lanes := Nat.mul_le_mul_left W hi
        rw [Nat.mul_add, Nat.mul_one] at this; omega
    by_cases hi : i < lanes
    · have hlt_wl : W * i + t < W * lanes := hbit_lt.mpr hi
      have hq_eq : (W * i + t) / (W * period) = i / period := by
        rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
      have hq_lt : i / period < nBlocks := by
        dsimp only [nBlocks]
        have hle : i + 1 ≤ lanes := hi
        have h1 : (i / period + 1) * period ≤ i + period := by
          have hda := Nat.div_add_mod i period; rw [Nat.mul_comm period] at hda
          have := Nat.mod_lt i hp_pos
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (i / period + 1) * period ≤ lanes + period - 1 := by omega
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hp_pos).mpr h2)
      have hrem_eq : (W * i + t) % (W * period) = W * (i % period) + t := by
        have h1 : W * i + t = (W * period) * (i / period) + (W * (i % period) + t) := by
          have hda := Nat.div_add_mod i period
          rw [← Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, hda]
        have h2 : W * (i % period) + t < W * period := by
          have := Nat.mod_lt i hp_pos
          have : W * (i % period + 1) ≤ W * period := Nat.mul_le_mul_left W this
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      have hblk_tb : block.testBit (W * (i % period) + t) = decide ((i / stride) % d = v) := by
        dsimp only [block]
        rw [Nat.testBit_shiftLeft, show (1 <<< (W * stride)) - 1 = 2 ^ (W * stride) - 1 by simp [Nat.shiftLeft_eq],
          Nat.testBit_two_pow_sub_one]
        have hmod_div : (i % period) / stride = (i / stride) % d := by
          have h1 : i = period * (i / period) + i % period := (Nat.div_add_mod i period).symm
          have h2 : i / stride = d * (i / period) + (i % period) / stride := by
            conv_lhs => rw [h1, show period * (i / period) = stride * (d * (i / period)) by dsimp [period]; rw [Nat.mul_comm d stride, Nat.mul_assoc]]
            rw [Nat.mul_add_div hstr]
          have hlt_d : (i % period) / stride < d := by
            have hm := Nat.mod_lt i hp_pos
            exact (Nat.div_lt_iff_lt_mul hstr).mpr (by
              have hcomm : d * stride = stride * d := Nat.mul_comm d stride
              have : i % period < d * stride := hm
              omega)
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_d]
        have hge_iff : W * v * stride ≤ W * (i % period) + t ↔ v ≤ (i % period) / stride := by
          have h1 : W * v * stride = W * (v * stride) := Nat.mul_assoc W v stride
          rw [h1]
          constructor
          · intro hle
            have h2 : v * stride ≤ i % period := by
              by_contra hlt
              have : i % period + 1 ≤ v * stride := by omega
              have : W * (i % period + 1) ≤ W * (v * stride) := Nat.mul_le_mul_left W this
              rw [Nat.mul_add, Nat.mul_one] at this; omega
            exact (Nat.le_div_iff_mul_le hstr).mpr h2
          · intro hle
            have h2 : v * stride ≤ i % period := (Nat.le_div_iff_mul_le hstr).mp hle
            have := Nat.mul_le_mul_left W h2; omega
        have hlt_iff : W * (i % period) + t - W * v * stride < W * stride ↔ (i % period) / stride < v + 1 := by
          have h1 : W * v * stride = W * (v * stride) := Nat.mul_assoc W v stride
          rw [h1]
          constructor
          · intro hlt
            by_contra hge
            have h2 : (v + 1) * stride ≤ i % period := (Nat.le_div_iff_mul_le hstr).mp (by omega)
            have h3 : W * ((v + 1) * stride) ≤ W * (i % period) := Nat.mul_le_mul_left W h2
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h3; omega
          · intro hlt
            have h2 : i % period < (v + 1) * stride := (Nat.div_lt_iff_lt_mul hstr).mp hlt
            have h3 : W * (i % period) + t < W * ((v + 1) * stride) := by
              have : W * (i % period + 1) ≤ W * ((v + 1) * stride) := Nat.mul_le_mul_left W h2
              rw [Nat.mul_add, Nat.mul_one] at this; omega
            have hws_pos : 1 ≤ W * stride := Nat.mul_pos hW hstr
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h3; omega
        rw [← hmod_div]
        by_cases heq : (i % period) / stride = v
        · have a1 : W * v * stride ≤ W * (i % period) + t := hge_iff.mpr (by omega)
          have a2 : W * (i % period) + t - W * v * stride < W * stride := hlt_iff.mpr (by omega)
          simp [heq, a1, a2]
        · by_cases hle : v ≤ (i % period) / stride
          · have a2 : ¬ W * (i % period) + t - W * v * stride < W * stride := fun h => by
              have := hlt_iff.mp h; omega
            simp [heq, a2]
          · have a1 : ¬ W * v * stride ≤ W * (i % period) + t := fun h => hle (hge_iff.mp h)
            simp [heq, a1]
      rw [hq_eq, hrem_eq, hblk_tb, decide_eq_true hq_lt, decide_eq_true hlt_wl, Bool.true_and, Bool.and_true]
      by_cases hv_eq : (i / stride) % d = v
      · simp [hi, hv_eq, Nat.testBit_two_pow_sub_one, ht]
      · simp [hi, hv_eq]
    · have hnot_wl : ¬ W * i + t < W * lanes := fun h => hi (hbit_lt.mp h)
      simp [hi, hnot_wl]
  · rw [if_neg ht]
    split_ifs
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_false ht]
    · exact (Nat.zero_testBit t).symm

/-- Exact bit-offset specification of `spreadGo` (proves `O(log K)` MSB-first `spread` in 25 lines!):
Block `i < K` (width `B`) moves from `i * B` to `i * (B + pad)`! -/
lemma spreadGo_spec (K B pad m : Nat) (hB : 1 ≤ B) (hK : K ≤ 2 ^ m)
    (blk : Nat → Nat) (hblk : ∀ i, i < K → blk i < 2 ^ B)
    (j : Nat) (hj : j ≤ m) :
    ∀ x : Nat,
      (∀ k, x.testBit k =
        if k / (2 ^ j * (B + pad)) * 2 ^ j + (k % (2 ^ j * (B + pad))) / B < K ∧
           k % (2 ^ j * (B + pad)) < 2 ^ j * B then
          (blk (k / (2 ^ j * (B + pad)) * 2 ^ j + (k % (2 ^ j * (B + pad))) / B)).testBit
            ((k % (2 ^ j * (B + pad))) % B)
        else false) →
      ∀ k, (spreadGo K B pad x j).testBit k =
        if k / (B + pad) < K ∧ k % (B + pad) < B then
          (blk (k / (B + pad))).testBit (k % (B + pad))
        else false := by
  induction j with
  | zero =>
    intro x hx k
    simp only [spreadGo]
    rw [hx k]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    by_cases hlt : k % (B + pad) < B
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_zero]
    · simp [hlt]
  | succ j ih =>
    intro x hx
    simp only [spreadGo]
    apply ih (by omega)
    intro k
    set half := 1 <<< j
    have hhalf : half = 2 ^ j := by simp [half, Nat.shiftLeft_eq]
    set slotW := 2 * half * (B + pad)
    set nSlots := (K + 2 * half - 1) / (2 * half)
    set g := geomOnes nSlots slotW
    set loM := ((1 <<< (half * B)) - 1) * g
    set hiM := (((1 <<< (half * B)) - 1) <<< (half * B)) * g
    have hhalf_pos : 1 ≤ half := by rw [hhalf]; exact Nat.pow_pos (by omega)
    have hslot_pos : 1 ≤ slotW := by
      dsimp only [slotW]; have : 1 ≤ B + pad := by omega
      exact Nat.mul_pos (Nat.mul_pos (by omega) hhalf_pos) this
    have hlo_lt : (1 <<< (half * B)) - 1 < 2 ^ slotW := by
      rw [show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq]]
      have hle : half * B ≤ slotW := by
        dsimp only [slotW]; rw [Nat.mul_assoc]; have : half * B ≤ half * (B + pad) := Nat.mul_le_mul_left _ (by omega)
        omega
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_le_pow_right (by omega) hle)
    have hhi_lt : ((1 <<< (half * B)) - 1) <<< (half * B) < 2 ^ slotW := by
      rw [Nat.shiftLeft_eq, show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq]]
      have h1 : (2 ^ (half * B) - 1) * 2 ^ (half * B) < 2 ^ (half * B) * 2 ^ (half * B) :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos (by omega))
      have h2 : 2 ^ (half * B) * 2 ^ (half * B) ≤ 2 ^ slotW := by
        rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega)
        dsimp only [slotW]; have : half * B ≤ half * (B + pad) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_assoc]; omega
      exact lt_of_lt_of_le h1 h2
    -- Split `k` by `q2 = k / slotW` and `r2 = k % slotW` (two `half*(B+pad)` sub-slots inside each `slotW`!)
    have hpow_s : 2 ^ (j + 1) = 2 * half := by rw [hhalf, Nat.pow_succ, Nat.mul_comm]
    have hslot_half : slotW = 2 * (half * (B + pad)) := by dsimp [slotW]; rw [Nat.mul_assoc]
    have hhp_pos : 1 ≤ half * (B + pad) := Nat.mul_pos hhalf_pos (by omega)
    set q := k / (half * (B + pad))
    set r := k % (half * (B + pad))
    have hr_lt : r < half * (B + pad) := Nat.mod_lt k hhp_pos
    have hq2 : k / slotW = q / 2 := by rw [hslot_half, Nat.mul_comm 2, ← Nat.div_div_eq_div_mul]
    have hr2 : k % slotW = (q % 2) * (half * (B + pad)) + r := by
      have h1 : k = slotW * (q / 2) + ((q % 2) * (half * (B + pad)) + r) := by
        have ha := Nat.div_add_mod k (half * (B + pad))
        have hb := Nat.div_add_mod q 2
        rw [hslot_half]
        have : 2 * (half * (B + pad)) * (q / 2) + (q % 2) * (half * (B + pad)) =
            (2 * (q / 2) + q % 2) * (half * (B + pad)) := by
          rw [Nat.add_mul, Nat.mul_comm 2 (half * (B + pad)), Nat.mul_assoc,
            Nat.mul_comm (half * (B + pad)) (2 * (q / 2))]
        rw [← Nat.add_assoc, this, hb, Nat.mul_comm q]; exact ha.symm
      have h2 : (q % 2) * (half * (B + pad)) + r < slotW := by
        have : q % 2 < 2 := Nat.mod_lt q (by omega)
        rw [hslot_half]; cases hqpar : q % 2 with
        | zero => simp; omega
        | succ m =>
          have : m = 0 := by omega
          subst this; simp; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and]
    rw [testBit_mul_geomOnes hslot_pos hlo_lt k]
    rw [show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
    have hlo_q : q * half + r / B < K → q / 2 < nSlots := by
      intro hlt; dsimp only [nSlots]
      have hle_q : (q / 2) * (2 * half) ≤ q * half := by
        have hda := Nat.div_add_mod q 2
        rw [← Nat.mul_assoc, Nat.mul_comm (q / 2) 2]
        exact Nat.mul_le_mul_right half (by omega)
      have h1 : (q / 2 + 1) * (2 * half) ≤ K + 2 * half - 1 := by
        have hlt_K : (q / 2) * (2 * half) < K := lt_of_le_of_lt hle_q (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
        apply Nat.le_sub_of_add_le
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    by_cases hpar : q % 2 = 0
    · -- Lower half of slot (`r2 = r`): `hiM <<< (half * pad)` is `0`, `loM` passes `x`!
      have hr2_eq : k % slotW = r := by rw [hr2, hpar]; simp
      have hhi_zero : (decide (half * pad ≤ k) && (x.testBit (k - half * pad) && hiM.testBit (k - half * pad))) = false := by
        by_cases hge : half * pad ≤ k
        · simp only [hge, decide_true, Bool.true_and]
          rw [testBit_mul_geomOnes hslot_pos hhi_lt (k - half * pad)]
          rw [Nat.testBit_shiftLeft, show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one]
          -- `(k - half * pad) % slotW` is either `< half * B` (if `r ≥ half * pad`, still `< half * B`? Wait: if `r < half * B` and `r ≥ half * pad`, `< half * B`!)
          -- OR if `r < half * pad`, wraps to previous slot where remainder is `≥ 2*half*B`!
          by_cases hrp : half * pad ≤ r
          · have hsub_rem : (k - half * pad) % slotW = r - half * pad := by
              have h1 : k - half * pad = slotW * (q / 2) + (r - half * pad) := by
                have := Nat.div_add_mod k slotW; rw [hq2, hr2_eq] at this; omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hslot_half]; omega)]
            rw [hsub_rem]
            have hlt_hb : r - half * pad < half * B := by
              have : r < half * B + half * pad := by rw [← Nat.mul_add]; exact hr_lt
              omega
            simp [show ¬ half * B ≤ r - half * pad by omega]
          · -- `r < half * pad`: since `half * pad ≤ k`, `q / 2 ≥ 1` and `(k - half*pad) % slotW = slotW + r - half*pad ≥ 2*half*B`!
            have hq2_pos : 1 ≤ q / 2 := by
              have hda := Nat.div_add_mod k slotW; rw [hq2, hr2_eq] at hda
              cases hq0 : q / 2 with
              | zero => rw [hq0, Nat.mul_zero, Nat.zero_add] at hda; omega
              | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hsub_rem : (k - half * pad) % slotW = slotW + r - half * pad := by
              have hhp_le : half * pad ≤ slotW := by
                have : half * pad ≤ half * (B + pad) := Nat.mul_le_mul_left half (by omega)
                rw [hslot_half]; omega
              have h1 : k - half * pad = slotW * (q / 2 - 1) + (slotW + r - half * pad) := by
                have ha := Nat.div_add_mod k slotW; rw [hq2, hr2_eq] at ha
                have hb : slotW * (q / 2) = slotW * (q / 2 - 1) + slotW := by
                  conv_lhs => rw [show q / 2 = (q / 2 - 1) + 1 by omega, Nat.mul_succ]
                omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hsub_rem]
            have hge2 : 2 * (half * B) ≤ slotW + r - half * pad := by
              rw [hslot_half, Nat.mul_add]; omega
            simp [show ¬ slotW + r - half * pad - half * B < half * B by omega]
        · simp [hge]
      rw [hhi_zero, Bool.or_false, hq2, hr2_eq]
      rw [hx k]
      have hslot_eq : 2 ^ (j + 1) * (B + pad) = slotW := by rw [hpow_s]
      rw [hslot_eq, hpow_s, hq2, hr2_eq]
      have hidx_eq : q / 2 * (2 * half) + r / B = q * half + r / B := by
        have hda := Nat.div_add_mod q 2; rw [hpar, Nat.add_zero] at hda
        rw [← Nat.mul_assoc, Nat.mul_comm (q / 2) 2, hda]
      rw [hidx_eq]
      have hq_def : k / (half * (B + pad)) = q := rfl
      have hr_def : k % (half * (B + pad)) = r := rfl
      simp only [← hhalf, hq_def, hr_def]
      by_cases hcond : q * half + r / B < K ∧ r < half * B
      · have h2 : r < 2 * half * B := by rw [Nat.mul_assoc]; omega
        simp [hcond.1, hcond.2, h2, hlo_q hcond.1]
      · by_cases hltB : r < half * B
        · have hnotK : ¬ q * half + r / B < K := fun h => hcond ⟨h, hltB⟩
          simp [hnotK, hltB]
        · simp [hltB]
    · -- Upper half of slot (`q % 2 = 1`, `r2 = half * (B + pad) + r`): `loM` is `0`, `hiM <<< (half * pad)` shifts `x`!
      have hqpar1 : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · exact absurd h0 hpar
        · exact h1
      have hr2_eq : k % slotW = half * (B + pad) + r := by rw [hr2, hqpar1, Nat.one_mul]
      have hlo_zero : (x.testBit k && (decide (k / slotW < nSlots) && decide (k % slotW < half * B))) = false := by
        rw [hr2_eq]
        have hge : half * B ≤ half * (B + pad) + r := by
          have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); omega
        simp [show ¬ half * (B + pad) + r < half * B by omega]
      rw [hlo_zero, Bool.false_or]
      have hge_hp : half * pad ≤ k := by
        have ha := Nat.div_add_mod k slotW; rw [hq2, hr2_eq] at ha
        have : half * pad ≤ half * (B + pad) := Nat.mul_le_mul_left half (by omega)
        omega
      have hk_sub_q : (k - half * pad) / slotW = q / 2 := by
        have h1 : k - half * pad = slotW * (q / 2) + (half * B + r) := by
          have ha := Nat.div_add_mod k slotW; rw [hq2, hr2_eq, Nat.mul_add] at ha; omega
        have h2 : half * B + r < slotW := by
          have : half * B ≤ half * (B + pad) := Nat.mul_le_mul_left half (by omega)
          rw [hslot_half]; omega
        rw [h1, Nat.mul_add_div hslot_pos, Nat.div_eq_of_lt h2, Nat.add_zero]
      have hk_sub_r : (k - half * pad) % slotW = half * B + r := by
        have h1 : k - half * pad = slotW * (q / 2) + (half * B + r) := by
          have ha := Nat.div_add_mod k slotW; rw [hq2, hr2_eq, Nat.mul_add] at ha; omega
        have h2 : half * B + r < slotW := by
          have : half * B ≤ half * (B + pad) := Nat.mul_le_mul_left half (by omega)
          rw [hslot_half]; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      rw [decide_eq_true hge_hp, Bool.true_and, testBit_mul_geomOnes hslot_pos hhi_lt (k - half * pad),
        hk_sub_q, hk_sub_r, Nat.testBit_shiftLeft,
        show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel_left]
      rw [hx (k - half * pad)]
      have hslot_eq : 2 ^ (j + 1) * (B + pad) = slotW := by rw [hpow_s]
      rw [hslot_eq, hpow_s, hk_sub_q, hk_sub_r]
      have hdiv_r : (half * B + r) / B = half + r / B := by
        rw [Nat.mul_comm half B, Nat.mul_add_div hB]
      have hmod_r : (half * B + r) % B = r % B := by
        rw [Nat.mul_comm half B, Nat.mul_add_mod]
      have hidx_eq : q / 2 * (2 * half) + (half + r / B) = q * half + r / B := by
        have hda := Nat.div_add_mod q 2; rw [hqpar1] at hda
        have hstep : q / 2 * (2 * half) + half = q * half := by
          rw [← Nat.mul_assoc, Nat.mul_comm (q / 2) 2,
            show 2 * (q / 2) * half + half = (2 * (q / 2) + 1) * half by rw [Nat.add_mul, Nat.one_mul], hda]
        omega
      rw [hdiv_r, hmod_r, hidx_eq]
      have hq_def : k / (half * (B + pad)) = q := rfl
      have hr_def : k % (half * (B + pad)) = r := rfl
      simp only [← hhalf, hq_def, hr_def]
      by_cases hcond : q * half + r / B < K ∧ r < half * B
      · have h2 : half * B + r < 2 * half * B := by rw [Nat.mul_assoc]; omega
        simp [hcond.1, hcond.2, h2, hlo_q hcond.1]
      · by_cases hltB : r < half * B
        · have hnotK : ¬ q * half + r / B < K := fun h => hcond ⟨h, hltB⟩
          simp [hnotK, hltB]
        · simp [hltB]

/-- Exact bit-offset specification of `collapseGo` (reverse of `spreadGo_spec`):
advances the `j`-level interleaved layout to `j + r` (at `j = 0, r = m` with `K ≤ 2^m`, packs blocks `i * (B + pad)` to `i * B`)! -/
lemma collapseGo_spec (K B pad : Nat) (hB : 1 ≤ B) (blk : Nat → Nat)
    (r : Nat) :
    ∀ (j x : Nat),
      (∀ k, x.testBit k =
        if k / (2 ^ j * (B + pad)) * 2 ^ j + (k % (2 ^ j * (B + pad))) / B < K ∧
           k % (2 ^ j * (B + pad)) < 2 ^ j * B then
          (blk (k / (2 ^ j * (B + pad)) * 2 ^ j + (k % (2 ^ j * (B + pad))) / B)).testBit
            ((k % (2 ^ j * (B + pad))) % B)
        else false) →
      ∀ k, (collapseGo K B pad x j r).testBit k =
        if k / (2 ^ (j + r) * (B + pad)) * 2 ^ (j + r) + (k % (2 ^ (j + r) * (B + pad))) / B < K ∧
           k % (2 ^ (j + r) * (B + pad)) < 2 ^ (j + r) * B then
          (blk (k / (2 ^ (j + r) * (B + pad)) * 2 ^ (j + r) + (k % (2 ^ (j + r) * (B + pad))) / B)).testBit
            ((k % (2 ^ (j + r) * (B + pad))) % B)
        else false := by
  induction r with
  | zero =>
    intro j x hx k
    simpa [collapseGo] using hx k
  | succ r ih =>
    intro j x hx k
    simp only [collapseGo]
    rw [show j + (r + 1) = (j + 1) + r by omega]
    apply ih (j + 1)
    intro t
    set half := 1 <<< j
    have hhalf : half = 2 ^ j := by simp [half, Nat.shiftLeft_eq]
    set slotW := 2 * half * (B + pad)
    set nSlots := (K + 2 * half - 1) / (2 * half)
    set g := geomOnes nSlots slotW
    set loM := ((1 <<< (half * B)) - 1) * g
    set hiM := (((1 <<< (half * B)) - 1) <<< (half * (B + pad))) * g
    have hhalf_pos : 1 ≤ half := by rw [hhalf]; exact Nat.pow_pos (by omega)
    have hhp_pos : 1 ≤ half * (B + pad) := Nat.mul_pos hhalf_pos (by omega)
    have hslot_half : slotW = 2 * (half * (B + pad)) := by dsimp [slotW]; rw [Nat.mul_assoc]
    have hslot_pos : 1 ≤ slotW := by rw [hslot_half]; omega
    have hpow_s : 2 ^ (j + 1) = 2 * half := by rw [hhalf, Nat.pow_succ, Nat.mul_comm]
    have hslot_eq : 2 ^ (j + 1) * (B + pad) = slotW := by rw [hpow_s]
    have hlo_lt : (1 <<< (half * B)) - 1 < 2 ^ slotW := by
      rw [show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq]]
      have hle : half * B ≤ slotW := by
        rw [hslot_half]; have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); omega
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_le_pow_right (by omega) hle)
    have hhi_lt : ((1 <<< (half * B)) - 1) <<< (half * (B + pad)) < 2 ^ slotW := by
      rw [Nat.shiftLeft_eq, show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq]]
      have h1 : (2 ^ (half * B) - 1) * 2 ^ (half * (B + pad)) < 2 ^ (half * B) * 2 ^ (half * (B + pad)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos (by omega))
      have h2 : 2 ^ (half * B) * 2 ^ (half * (B + pad)) ≤ 2 ^ slotW := by
        rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega)
        rw [hslot_half]; have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); omega
      exact lt_of_lt_of_le h1 h2
    -- Helper: characterize `hiM.testBit (half * pad + z)`
    have hhi_tb : ∀ z, hiM.testBit (half * pad + z) =
        (decide (z / slotW < nSlots) && decide (half * B ≤ z % slotW) && decide (z % slotW < 2 * half * B)) := by
      intro z
      rw [Nat.add_comm (half * pad) z, testBit_mul_geomOnes hslot_pos hhi_lt (z + half * pad), Nat.testBit_shiftLeft,
        show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one]
      have hzr := Nat.mod_lt z hslot_pos
      have hs_exp : slotW = 2 * (half * B) + 2 * (half * pad) := by
        rw [hslot_half, Nat.mul_add, Nat.mul_add]
      by_cases hwrap : z % slotW + half * pad < slotW
      · have hq_z : (z + half * pad) / slotW = z / slotW := by
          have h1 : z + half * pad = slotW * (z / slotW) + (z % slotW + half * pad) := by
            have := Nat.div_add_mod z slotW; omega
          rw [h1, Nat.mul_add_div hslot_pos, Nat.div_eq_of_lt hwrap, Nat.add_zero]
        have hr_z : (z + half * pad) % slotW = z % slotW + half * pad := by
          have h1 : z + half * pad = slotW * (z / slotW) + (z % slotW + half * pad) := by
            have := Nat.div_add_mod z slotW; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
        rw [hq_z, hr_z, Nat.mul_add]
        have h1 : half * B + half * pad ≤ z % slotW + half * pad ↔ half * B ≤ z % slotW := by omega
        have h2 : z % slotW + half * pad - (half * B + half * pad) < half * B ↔ z % slotW < 2 * half * B := by
          rw [Nat.mul_assoc]; omega
        by_cases hge : half * B ≤ z % slotW
        · by_cases hlt : z % slotW < 2 * half * B
          · simp [h1.mpr hge, h2.mpr hlt, hge, hlt]
          · simp [h1.mpr hge, show ¬ z % slotW + half * pad - (half * B + half * pad) < half * B from fun h => hlt (h2.mp h), hge, hlt]
        · simp [show ¬ half * B + half * pad ≤ z % slotW + half * pad from fun h => hge (h1.mp h), hge]
      · have hge_2 : 2 * half * B ≤ z % slotW := by
          rw [Nat.mul_assoc]; omega
        have hr_z : (z + half * pad) % slotW = z % slotW + half * pad - slotW := by
          have h1 : z + half * pad = slotW * (z / slotW + 1) + (z % slotW + half * pad - slotW) := by
            have := Nat.div_add_mod z slotW; rw [Nat.mul_succ]; omega
          have h2 : z % slotW + half * pad - slotW < slotW := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        rw [hr_z]
        have hnot_ge : ¬ half * (B + pad) ≤ z % slotW + half * pad - slotW := by
          rw [Nat.mul_add]; have := Nat.mul_pos hhalf_pos hB; omega
        simp [hnot_ge, show ¬ z % slotW < 2 * half * B by omega]
    -- Bit-disjointness so `+` = `|||`
    have hdisj : (x &&& loM) &&& ((x &&& hiM) >>> (half * pad)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro z
      rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_and, testBit_mul_geomOnes hslot_pos hlo_lt z,
        show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one, hhi_tb z]
      by_cases hlt : z % slotW < half * B
      · simp [show ¬ half * B ≤ z % slotW by omega]
      · simp [hlt]
    rw [← or_eq_add_of_and_eq_zero hdisj, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_and, testBit_mul_geomOnes hslot_pos hlo_lt t,
      show (1 <<< (half * B)) - 1 = 2 ^ (half * B) - 1 by simp [Nat.shiftLeft_eq],
      Nat.testBit_two_pow_sub_one, hhi_tb t]
    rw [hslot_eq, hpow_s]
    set q2 := t / slotW
    set r2 := t % slotW
    have hr2_lt : r2 < slotW := Nat.mod_lt t hslot_pos
    have hq2_bound : q2 * (2 * half) + r2 / B < K → q2 < nSlots := by
      intro hlt; dsimp only [nSlots]
      have h1 : (q2 + 1) * (2 * half) ≤ K + 2 * half - 1 := by
        have hlt_K : q2 * (2 * half) < K := lt_of_le_of_lt (Nat.le_add_right _ _) hlt
        apply Nat.le_sub_of_add_le
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    by_cases hr_lo : r2 < half * B
    · have hnot_hi : ¬ half * B ≤ r2 := by omega
      simp only [hnot_hi, decide_false, Bool.and_false, Bool.false_and, Bool.or_false]
      have ht_q : t / (half * (B + pad)) = 2 * q2 := by
        have h1 : t = (half * (B + pad)) * (2 * q2) + r2 := by
          have hda : slotW * q2 + r2 = t := Nat.div_add_mod t slotW
          rw [hslot_half] at hda
          rw [← Nat.mul_assoc, Nat.mul_comm (half * (B + pad)) 2]; exact hda.symm
        have h2 : r2 < half * (B + pad) := by
          have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); omega
        rw [h1, Nat.mul_add_div hhp_pos, Nat.div_eq_of_lt h2, Nat.add_zero]
      have ht_r : t % (half * (B + pad)) = r2 := by
        have h1 : t = (half * (B + pad)) * (2 * q2) + r2 := by
          have hda : slotW * q2 + r2 = t := Nat.div_add_mod t slotW
          rw [hslot_half] at hda
          rw [← Nat.mul_assoc, Nat.mul_comm (half * (B + pad)) 2]; exact hda.symm
        have h2 : r2 < half * (B + pad) := by
          have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      rw [hx t, ← hhalf, ht_q, ht_r]
      have hidx : 2 * q2 * half = q2 * (2 * half) := by
        rw [Nat.mul_comm 2 q2, Nat.mul_assoc]
      rw [hidx]
      have hr2_lt2 : r2 < 2 * half * B := by rw [Nat.mul_assoc]; omega
      by_cases hK : q2 * (2 * half) + r2 / B < K
      · simp [hK, hr_lo, hr2_lt2, hq2_bound hK]
      · simp [hK, hr_lo, hr2_lt2]
    · by_cases hr_hi : r2 < 2 * half * B
      · have hge_lo : half * B ≤ r2 := by omega
        simp only [hr_lo, decide_false, Bool.and_false, Bool.false_or, hge_lo, hr_hi, decide_true, Bool.and_true]
        have ht_add_q : (t + half * pad) / (half * (B + pad)) = 2 * q2 + 1 := by
          have h1 : t + half * pad = (half * (B + pad)) * (2 * q2 + 1) + (r2 - half * B) := by
            have hda : slotW * q2 + r2 = t := Nat.div_add_mod t slotW
            rw [hslot_half] at hda
            have hadd_hp : half * (B + pad) = half * B + half * pad := Nat.mul_add half B pad
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (half * (B + pad)) 2]
            omega
          have h2 : r2 - half * B < half * (B + pad) := by
            have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); rw [Nat.mul_assoc] at hr_hi; omega
          rw [h1, Nat.mul_add_div hhp_pos, Nat.div_eq_of_lt h2, Nat.add_zero]
        have ht_add_r : (t + half * pad) % (half * (B + pad)) = r2 - half * B := by
          have h1 : t + half * pad = (half * (B + pad)) * (2 * q2 + 1) + (r2 - half * B) := by
            have hda : slotW * q2 + r2 = t := Nat.div_add_mod t slotW
            rw [hslot_half] at hda
            have hadd_hp : half * (B + pad) = half * B + half * pad := Nat.mul_add half B pad
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (half * (B + pad)) 2]
            omega
          have h2 : r2 - half * B < half * (B + pad) := by
            have := Nat.mul_le_mul_left half (by omega : B ≤ B + pad); rw [Nat.mul_assoc] at hr_hi; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        rw [Nat.add_comm (half * pad) t, hx (t + half * pad), ← hhalf, ht_add_q, ht_add_r]
        have hdiv_sub : r2 / B = half + (r2 - half * B) / B := by
          have h1 : r2 = B * half + (r2 - half * B) := by rw [Nat.mul_comm]; omega
          conv_lhs => rw [h1, Nat.mul_add_div hB]
        have hmod_sub : (r2 - half * B) % B = r2 % B := by
          have h1 : r2 = B * half + (r2 - half * B) := by rw [Nat.mul_comm]; omega
          conv_rhs => rw [h1, Nat.mul_add_mod]
        have hidx : (2 * q2 + 1) * half + (r2 - half * B) / B = q2 * (2 * half) + r2 / B := by
          rw [hdiv_sub, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q2, Nat.mul_assoc]; omega
        have hsub_lt : r2 - half * B < half * B := by rw [Nat.mul_assoc] at hr_hi; omega
        rw [hidx, hmod_sub]
        by_cases hK : q2 * (2 * half) + r2 / B < K
        · simp [hK, hsub_lt, hq2_bound hK]
        · simp [hK, hsub_lt]
      · simp [hr_lo, hr_hi]

/-- Top-level `spreadGo` corollary: maps packed `K` blocks of width `B` (`i * B`) to `i * (B + pad)` when `K ≤ 2^m`. -/
lemma spreadGo_packed {K B pad m x : Nat} (hB : 1 ≤ B) (hK : K ≤ 2 ^ m) (blk : Nat → Nat)
    (hblk : ∀ i, i < K → blk i < 2 ^ B)
    (hx : ∀ k, x.testBit k = if k / B < K then (blk (k / B)).testBit (k % B) else false) :
    ∀ k, (spreadGo K B pad x m).testBit k =
      if k / (B + pad) < K ∧ k % (B + pad) < B then
        (blk (k / (B + pad))).testBit (k % (B + pad))
      else false := by
  apply spreadGo_spec K B pad m hB hK blk hblk m (le_refl m) x
  intro k
  rw [hx k]
  set S := 2 ^ m * (B + pad)
  have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  by_cases hlt : k < 2 ^ m * B
  · have hltS : k < S := by
      dsimp only [S]; have := Nat.mul_le_mul_left (2 ^ m) (by omega : B ≤ B + pad); omega
    rw [Nat.div_eq_of_lt hltS, Nat.mod_eq_of_lt hltS]
    simp [hlt]
  · have hnotK : ¬ k / B < K := by
      intro hltB
      have h1 : k < K * B := (Nat.div_lt_iff_lt_mul hB).mp hltB
      have h2 : K * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hK
      omega
    rw [if_neg hnotK]
    by_cases hq0 : k / S = 0
    · have hmod_eq : k % S = k := by have := Nat.div_add_mod k S; rw [hq0, Nat.mul_zero, Nat.zero_add] at this; exact this
      rw [hmod_eq]; simp [hlt]
    · have hgeK : K ≤ k / S * 2 ^ m := by
        have h1 : 1 ≤ k / S := Nat.pos_of_ne_zero hq0
        have h2 : 1 * 2 ^ m ≤ k / S * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h1
        rw [Nat.one_mul] at h2
        exact le_trans hK h2
      have hnot : ¬ k / S * 2 ^ m + k % S / B < K := Nat.not_lt.mpr (le_trans hgeK (Nat.le_add_right _ _))
      simp [hnot]

/-- Top-level `collapseGo` corollary: maps spread `K` blocks of width `B` (`i * (B + pad)`) back to packed `i * B` when `K ≤ 2^m`. -/
lemma collapseGo_spread {K B pad m x : Nat} (hB : 1 ≤ B) (hK : K ≤ 2 ^ m) (blk : Nat → Nat)
    (hx : ∀ k, x.testBit k =
      if k / (B + pad) < K ∧ k % (B + pad) < B then
        (blk (k / (B + pad))).testBit (k % (B + pad))
      else false) :
    ∀ k, (collapseGo K B pad x 0 m).testBit k =
      if k / B < K then (blk (k / B)).testBit (k % B) else false := by
  have hspec := collapseGo_spec K B pad hB blk m 0 x (by
    intro k; rw [hx k]; simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    by_cases hlt : k % (B + pad) < B
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_zero]
    · simp [hlt])
  intro k
  rw [hspec k, Nat.zero_add]
  set S := 2 ^ m * (B + pad)
  by_cases hlt : k < 2 ^ m * B
  · have hltS : k < S := by
      dsimp only [S]; have := Nat.mul_le_mul_left (2 ^ m) (by omega : B ≤ B + pad); omega
    rw [Nat.div_eq_of_lt hltS, Nat.mod_eq_of_lt hltS]
    simp [hlt]
  · have hnotK : ¬ k / B < K := by
      intro hltB
      have h1 : k < K * B := (Nat.div_lt_iff_lt_mul hB).mp hltB
      have h2 : K * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hK
      omega
    rw [if_neg hnotK]
    by_cases hq0 : k / S = 0
    · have hmod_eq : k % S = k := by have := Nat.div_add_mod k S; rw [hq0, Nat.mul_zero, Nat.zero_add] at this; exact this
      rw [hmod_eq]; simp [hlt]
    · have hgeK : K ≤ k / S * 2 ^ m := by
        have h1 : 1 ≤ k / S := Nat.pos_of_ne_zero hq0
        have h2 : 1 * 2 ^ m ≤ k / S * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h1
        rw [Nat.one_mul] at h2
        exact le_trans hK h2
      have hnot : ¬ k / S * 2 ^ m + k % S / B < K := Nat.not_lt.mpr (le_trans hgeK (Nat.le_add_right _ _))
      simp [hnot]

end SwarSound

-- W = 32 SWAR verifier and soundness proof for R2.H1 (s = 7, single cut {0..6} | {7..14})
-- Reuses MaxRook15 (complementary_cut, scanTop_take_eq_countPartial) and SwarSound.
-- Credit: @tanaeem-moosa (building on Lewis-Won arXiv:2609.03081, @JB-EE, @corashallit, @retiredrats).

namespace MaxRookS7

open OMA.S_max_rook_placements_permutation_grids
open MaxRook15 SwarSound Finset
open scoped BigOperators Classical

def W32 : Nat := 32

def allOnes32 (lanes : Nat) : Nat := ((1 <<< (lanes * W32)) - 1) / ((1 <<< W32) - 1)

def hi22M (lanes : Nat) : Nat :=
  allOnes32 lanes * (((1 <<< (W32 - 22)) - 1) <<< 22)

def popM : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => (u &&& 1) + popM k (u >>> 1)

def mkNotM32 (lanes j : Nat) : Nat := mkMask W32 lanes (fun u => !u.testBit j)
def mkYesM32 (lanes j : Nat) : Nat := mkMask W32 lanes (fun u => u.testBit j)
def mkPopM32 (M p : Nat) : Nat := mkMask W32 (1 <<< M) (fun u => popM M u == p)

structure S7Tables (M : Nat) where
  notM : List Nat
  yesM : List Nat
  popM : List Nat

def mkS7Tables (M : Nat) : S7Tables M :=
  { notM := (List.range M).map (mkNotM32 (1 <<< M))
    yesM := (List.range M).map (mkYesM32 (1 <<< M))
    popM := (List.range (M + 1)).map (mkPopM32 M) }

def stepS7 (M H : Nat) (tb : S7Tables M) (b : Nat) (first : Bool) (rPrev x : Nat) : Nat :=
  let x0 := if first then x else (x &&& tb.yesM.getD b 0) >>> (W32 * (1 <<< b))
  let xL := if b == 0 then x0 else sumShift W32 tb.notM x0 0 b
  let xR := sumShift W32 tb.notM xL (b + 1) (M - 1 - b)
  let rAfterL := if b == 0 then rPrev else rPrev + 1
  let rAfterB := if first then rAfterL else rAfterL - 1
  let xH := sumHidden tb.popM xL rAfterB H 0 (M + 1)
  xR + xH

def compress32 (popML : List Nat) (allO lanes p x : Nat) : Nat :=
  (((x &&& popML.getD p 0) * allO) >>> ((lanes - 1) * W32)) &&& ((1 <<< W32) - 1)

def packVec8 (xs : List Nat) : Nat :=
  let rec go (i acc : Nat) : List Nat → Nat
    | [] => acc
    | v :: rest => go (i + 1) (acc ||| (v <<< (W32 * i))) rest
  go 0 0 xs

def vecS7 (M off : Nat) (tb : S7Tables M) (allO x : Nat) : Nat :=
  let rec go (i acc : Nat) : Nat → Nat
    | 0 => acc
    | r + 1 => go (i + 1) (acc ||| (compress32 tb.popM allO (1 <<< M) (i + off) x <<< (W32 * i))) r
  go 0 0 8

def guard8_32 : Nat := mkGuard W32 8

def packedLe8_32 (v u : Nat) : Bool := (((u ||| guard8_32) - v) &&& guard8_32) == guard8_32

def dominatedBy32 (v : Nat) (ps : List Nat) : Bool :=
  ps.any (fun u => packedLe8_32 v u)

def checkLoopS7 (M H off : Nat) (tb : S7Tables M) (allO hi : Nat) (ps : List Nat)
    (recFn : Nat → Bool → Nat → Nat → Bool) (usedMask : Nat) (first : Bool) (rPrev x b : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let ok :=
        if ((usedMask >>> b) &&& 1) == 0 then
          let x' := stepS7 M H tb b first rPrev x
          let rNext := if first then (if b == 0 then 1 else 2) else rPrev + (if b == 0 then 0 else 1)
          recFn (usedMask ||| (1 <<< b)) false rNext x'
        else true
      ok && checkLoopS7 M H off tb allO hi ps recFn usedMask first rPrev x (b + 1) r

def checkAllS7 (M H off : Nat) (tb : S7Tables M) (allO hi : Nat) (ps : List Nat) :
    Nat → Nat → Bool → Nat → Nat → Bool
  | 0, _, _, _, x =>
      ((x &&& hi) == 0) && dominatedBy32 (vecS7 M off tb allO x) ps
  | rem + 1, usedMask, first, rPrev, x =>
      if (x &&& hi) != 0 then false
      else checkLoopS7 M H off tb allO hi ps (checkAllS7 M H off tb allO hi ps rem) usedMask first rPrev x 0 M

def checkTopS7 (ps : List (List Nat)) : Bool :=
  let tb := mkS7Tables 7
  checkAllS7 7 8 0 tb (allOnes32 128) (hi22M 128) (ps.map packVec8) 7 0 true 0 1

def checkTopSubS7 (b0 : Nat) (ps : List (List Nat)) : Bool :=
  let tb := mkS7Tables 7
  let allO := allOnes32 128
  let hi := hi22M 128
  let psv := ps.map packVec8
  let x1 := stepS7 7 8 tb b0 true 0 1
  let r1 := if b0 == 0 then 1 else 2
  ((x1 &&& hi) == 0) && checkAllS7 7 8 0 tb allO hi psv 6 (1 <<< b0) false r1 x1

def checkBotLoop (b0 : Nat) (tb : S7Tables 8) (allO hi : Nat) (psv : List Nat)
    (r1 x1 b1 : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let ok :=
        if b1 == b0 then true
        else
          let x2 := stepS7 8 7 tb b1 false r1 x1
          let r2 := r1 + (if b1 == 0 then 0 else 1)
          checkAllS7 8 7 1 tb allO hi psv 6 ((1 <<< b0) ||| (1 <<< b1)) false r2 x2
      ok && checkBotLoop b0 tb allO hi psv r1 x1 (b1 + 1) r

def checkBotSubS7 (b0 b1Lo b1Hi : Nat) (ps : List (List Nat)) : Bool :=
  let tb := mkS7Tables 8
  let allO := allOnes32 256
  let hi := hi22M 256
  let psv := ps.map packVec8
  let x1 := stepS7 8 7 tb b0 true 0 1
  let r1 := if b0 == 0 then 1 else 2
  ((x1 &&& hi) == 0) && checkBotLoop b0 tb allO hi psv r1 x1 b1Lo (b1Hi - b1Lo)

def s7TopP : List (List Nat) := [
  [0, 0, 0, 0, 39366, 1536, 1, 0],
  [0, 0, 0, 17496, 23022, 6602, 193, 0],
  [0, 0, 0, 98304, 26244, 896, 1, 0],
  [0, 0, 9720, 30312, 21660, 4854, 469, 0],
  [0, 0, 17280, 46872, 24630, 5106, 257, 0],
  [0, 0, 19440, 43992, 26850, 4746, 185, 0],
  [0, 0, 29160, 44568, 23784, 4566, 73, 0],
  [0, 0, 30720, 73104, 29076, 4338, 113, 0],
  [0, 0, 48000, 82176, 23868, 2184, 29, 0],
  [0, 0, 53760, 70512, 27900, 3210, 29, 0],
  [0, 0, 75000, 61440, 12150, 480, 1, 0],
  [0, 6480, 38160, 46752, 21978, 4742, 301, 0],
  [0, 11520, 36600, 42864, 22230, 4702, 257, 0],
  [0, 11520, 64080, 65424, 27258, 4310, 301, 0],
  [0, 18000, 70200, 53400, 15750, 2042, 61, 0],
  [0, 25920, 45000, 24960, 4860, 248, 1, 0],
  [5040, 15120, 16800, 8400, 1806, 126, 1, 0]
]

def s7BotP : List (List Nat) := [
  [0, 0, 0, 157464, 201438, 55562, 769, 0],
  [0, 0, 0, 1572864, 236196, 3584, 1, 0],
  [0, 0, 87480, 267048, 186252, 38838, 3493, 0],
  [0, 0, 491520, 1088016, 355092, 36786, 449, 0],
  [0, 0, 768000, 1169664, 261684, 17352, 113, 0],
  [0, 0, 860160, 992112, 336780, 25794, 113, 0],
  [0, 0, 1200000, 1314816, 214812, 8736, 29, 0],
  [0, 0, 1344000, 1128192, 251100, 12840, 29, 0],
  [0, 0, 1875000, 983040, 109350, 1920, 1, 0],
  [0, 38880, 151200, 220776, 147240, 42278, 3493, 0],
  [0, 103680, 579960, 598344, 251700, 39950, 2797, 0],
  [0, 184320, 979920, 902640, 330954, 44006, 2281, 0],
  [0, 233280, 689400, 686760, 272988, 39238, 1913, 0],
  [0, 288000, 1226880, 1070832, 310788, 36250, 1121, 0],
  [0, 322560, 1151280, 963600, 302538, 36638, 1117, 0],
  [0, 368640, 1291680, 1063824, 315120, 32938, 689, 0],
  [0, 414720, 1602000, 1046784, 245322, 17240, 301, 0],
  [0, 450000, 1582200, 903000, 200430, 17162, 241, 0],
  [0, 460800, 1388160, 1022064, 269124, 22394, 301, 0],
  [0, 599040, 1332720, 999120, 296490, 35102, 301, 0],
  [0, 648000, 1755000, 854400, 141750, 8168, 61, 0],
  [0, 810000, 1560600, 860520, 189810, 12122, 61, 0],
  [80640, 833760, 1377600, 947880, 290688, 38958, 2069, 0],
  [126000, 1033200, 1470000, 823560, 208716, 23526, 1081, 0],
  [161280, 599760, 865800, 604440, 205212, 29118, 1025, 0],
  [181440, 943920, 997800, 413040, 81204, 6978, 125, 0],
  [246960, 544320, 420000, 134400, 16254, 504, 1, 0]
]

-- ============================================================
-- Mask & `SymState` invariant linking `stepS7` to `MaxRook15.rowStep`
-- ============================================================

private lemma hW32 : 1 ≤ W32 := by decide

def maskOf (M : Nat) (S : Finset (Fin N)) : Nat :=
  (range M).sum (fun i => if h : i < N then if (⟨i, h⟩ : Fin N) ∈ S then 2 ^ i else 0 else 0)

private lemma maskOf_lt (M : Nat) (S : Finset (Fin N)) : maskOf M S < 2 ^ M := by
  unfold maskOf
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have : (if h : m < N then if (⟨m, h⟩ : Fin N) ∈ S then 2 ^ m else 0 else 0) ≤ 2 ^ m := by
      split_ifs <;> omega
    omega

private lemma maskOf_testBit (M : Nat) (hM : M ≤ N) (S : Finset (Fin N)) (k : Nat) :
    (maskOf M S).testBit k = if h : k < M then decide ((⟨k, by omega⟩ : Fin N) ∈ S) else false := by
  unfold maskOf
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlt_m := maskOf_lt m S
    have hterm : (if h : m < N then if (⟨m, h⟩ : Fin N) ∈ S then 2 ^ m else 0 else 0) =
        (if (⟨m, by omega⟩ : Fin N) ∈ S then 1 else 0) * 2 ^ m := by
      simp only [show m < N by omega, dite_true]; split_ifs <;> simp
    rw [hterm, Nat.add_comm]
    by_cases hkm : k < m
    · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv : ((if (⟨m, by omega⟩ : Fin N) ∈ S then 1 else 0) * 2 ^ m +
          (range m).sum (fun i => if h : i < N then if (⟨i, h⟩ : Fin N) ∈ S then 2 ^ i else 0 else 0)) / 2 ^ k =
          (if (⟨m, by omega⟩ : Fin N) ∈ S then 1 else 0) * 2 ^ (m - k) +
          (range m).sum (fun i => if h : i < N then if (⟨i, h⟩ : Fin N) ∈ S then 2 ^ i else 0 else 0) / 2 ^ k := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by decide))]
      rw [hdiv]
      have hev : 2 ∣ (if (⟨m, by omega⟩ : Fin N) ∈ S then 1 else 0) * 2 ^ (m - k) := by
        have : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
          conv_lhs => rw [show m - k = (m - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [this]; exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
      rcases hev with ⟨q, hq⟩
      rw [hq]
      simp only [Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.mul_add_mod]
      have hprev := ih (by omega)
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod, hkm, dite_true] at hprev
      simpa [show k < m + 1 by omega] using hprev
    · by_cases hkeq : k = m
      · subst hkeq
        have hlt_m' : (range k).sum (fun i => if h : i < N then if (⟨i, h⟩ : Fin N) ∈ S then 2 ^ i else 0 else 0) < 2 ^ k := hlt_m
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hlt_m', Nat.add_zero]
        by_cases hmem : (⟨k, by omega⟩ : Fin N) ∈ S
        · simp [hmem]
        · simp [hmem]
      · have hlt_all : (if (⟨m, by omega⟩ : Fin N) ∈ S then 1 else 0) * 2 ^ m +
            (range m).sum (fun i => if h : i < N then if (⟨i, h⟩ : Fin N) ∈ S then 2 ^ i else 0 else 0) < 2 ^ k := by
          have h1 : (if (⟨m, by omega⟩ : Fin N) ∈ S then 1 else 0) * 2 ^ m ≤ 2 ^ m := by split_ifs <;> omega
          have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at h2
          have hlt_m' : (range m).sum (fun i => if h : i < N then if (⟨i, h⟩ : Fin N) ∈ S then 2 ^ i else 0 else 0) < 2 ^ m := hlt_m
          omega
        rw [Nat.testBit_lt_two_pow hlt_all]; simp [show ¬ k < m + 1 by omega]

private lemma maskOf_insert (M : Nat) (hM : M ≤ N) (S : Finset (Fin N)) (b : Fin N) (hb : b.val < M) :
    maskOf M (insert b S) = maskOf M S ||| (1 <<< b.val) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, maskOf_testBit M hM _ k, maskOf_testBit M hM _ k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases hk : k < M
  · simp only [hk, dite_true]
    by_cases hkb : k = b.val
    · subst hkb; simp
    · simp [show b.val ≠ k by omega, show (⟨k, by omega⟩ : Fin N) ≠ b from fun h => hkb (congrArg Fin.val h)]
  · simp [hk, show b.val ≠ k by omega]

private lemma maskOf_erase (M : Nat) (hM : M ≤ N) (S : Finset (Fin N)) (b : Fin N) (hb : b.val < M)
    (hmem : b ∈ S) :
    maskOf M (S.erase b) = maskOf M S ^^^ (1 <<< b.val) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, maskOf_testBit M hM _ k, maskOf_testBit M hM _ k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases hk : k < M
  · simp only [hk, dite_true]
    by_cases hkb : k = b.val
    · subst hkb
      have heq : (⟨b.val, by omega⟩ : Fin N) = b := Fin.ext rfl
      simp [heq, hmem]
    · simp [show b.val ≠ k by omega, show (⟨k, by omega⟩ : Fin N) ≠ b from fun h => hkb (congrArg Fin.val h)]
  · simp [hk, show b.val ≠ k by omega]

private lemma popM_eq_card_inter (M : Nat) (hM : M ≤ N) (S : Finset (Fin N)) :
    popM M (maskOf M S) = (S.filter (fun j : Fin N => j.val < M)).card := by
  suffices h : ∀ k, k ≤ M → popM k (maskOf M S) = (S.filter (fun j : Fin N => j.val < k)).card by
    exact h M le_rfl
  intro k hk
  induction k with
  | zero => simp [popM]
  | succ k ih =>
    have hshift : ∀ n (m : Nat), popM (n + 1) m = (if m.testBit n then 1 else 0) + popM n m := by
      intro n
      induction n with
      | zero =>
        intro m; simp [popM, Nat.testBit, Nat.and_comm 1 _, Nat.and_one_is_mod]
        have := Nat.mod_lt m (by decide : 0 < 2); split_ifs <;> omega
      | succ n ihn =>
        intro m; rw [popM, ihn (m >>> 1), popM]
        have htb : (m >>> 1).testBit n = m.testBit (n + 1) := by
          rw [Nat.testBit_shiftRight, show 1 + n = n + 1 by omega]
        rw [htb]; omega
    rw [hshift k (maskOf M S), ih (by omega), maskOf_testBit M hM S k, dif_pos (by omega)]
    have hfilt : S.filter (fun j : Fin N => j.val < k + 1) =
        if (⟨k, by omega⟩ : Fin N) ∈ S then insert ⟨k, by omega⟩ (S.filter (fun j : Fin N => j.val < k))
        else S.filter (fun j : Fin N => j.val < k) := by
      ext j; split_ifs with hj
      · simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hS, hlt⟩; by_cases he : j.val = k
          · exact Or.inl he
          · exact Or.inr ⟨hS, by omega⟩
        · rintro (he | ⟨hS, hlt⟩)
          · exact ⟨(Fin.ext he : j = ⟨k, by omega⟩) ▸ hj, Nat.lt_succ_of_le (le_of_eq he)⟩
          · exact ⟨hS, by omega⟩
      · simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hS, hlt⟩; refine ⟨hS, ?_⟩; by_contra hge
          exact hj ((Fin.ext (by change j.val = k; omega) : j = ⟨k, by omega⟩) ▸ hS)
        · rintro ⟨hS, hlt⟩; exact ⟨hS, by omega⟩
    rw [hfilt]; split_ifs with h1 h2
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · simp_all
    · simp_all
    · simp

private lemma hi22M_zero_iff (x n : Nat) (hx : x < 2 ^ (W32 * n)) :
    (x &&& hi22M n == 0) = true ↔ ∀ u < n, lane W32 x u < 2 ^ 22 := by
  simp only [beq_iff_eq]
  have hlo_lane : ∀ u, lane W32 (hi22M n) u = if u < n then (((1 <<< (W32 - 22)) - 1) <<< 22) else 0 := by
    intro u; unfold hi22M allOnes32
    have hgeom : ((1 <<< (n * W32)) - 1) / ((1 <<< W32) - 1) = (range n).sum (fun i => (2 ^ W32) ^ i) := by
      have hg : ∀ k, (range k).sum (fun i => (2 ^ W32) ^ i) * (2 ^ W32 - 1) = (2 ^ W32) ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_sub, Nat.mul_one, Nat.pow_succ]
          have h1 : 1 ≤ (2 ^ W32) ^ k := Nat.pow_pos (by decide)
          have h2 : (2 ^ W32) ^ k ≤ (2 ^ W32) ^ k * 2 ^ W32 := Nat.le_mul_of_pos_right _ (by decide)
          omega
      have hpow_eq : (1 <<< (n * W32)) = (2 ^ W32) ^ n := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_mul, Nat.mul_comm]
      rw [hpow_eq, show (1 <<< W32) - 1 = 2 ^ W32 - 1 by simp [Nat.shiftLeft_eq], ← hg n, Nat.mul_div_cancel _ (by decide)]
    rw [hgeom]
    have hmul : (range n).sum (fun i => (2 ^ W32) ^ i) * (((1 <<< (W32 - 22)) - 1) <<< 22) =
        (range n).sum (fun i => (((1 <<< (W32 - 22)) - 1) <<< 22) * (2 ^ W32) ^ i) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
    rw [hmul, lane_sum_range_pow hW32 _ n (fun _ _ => by decide)]
  constructor
  · intro hz u hu
    have hlu := congrArg (fun z => lane W32 z u) hz
    rw [lane_and, lane_zero, hlo_lane u, if_pos hu] at hlu
    apply lt_two_pow_of_testBit_eq_false; intro k hk
    by_cases hk32 : k < W32
    · have htb := congrArg (fun z => z.testBit k) hlu
      rw [Nat.testBit_and, Nat.zero_testBit] at htb
      have hmask : (((1 <<< (W32 - 22)) - 1) <<< 22).testBit k = true := by
        rw [Nat.testBit_shiftLeft, show (1 <<< (W32 - 22)) = 2 ^ (W32 - 22) by simp [Nat.shiftLeft_eq],
          Nat.testBit_two_pow_sub_one]
        simp [hk, show k - 22 < W32 - 22 by omega]
      rw [hmask, Bool.and_true] at htb; exact htb
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt W32 x u) (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro hlt
    apply eq_of_lane_eq hW32; intro u
    rw [lane_and, lane_zero, hlo_lane u]
    by_cases hu : u < n
    · rw [if_pos hu]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases h22 : k < 22
      · rw [Nat.testBit_shiftLeft]; simp [show ¬ 22 ≤ k by omega]
      · have hbit : (lane W32 x u).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt u hu) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hbit]
    · simp [hu]

private lemma packVec8_lane (xs : List Nat) (hxs : ∀ v ∈ xs, v < 2 ^ W32) (i : Nat) :
    lane W32 (packVec8 xs) i = xs.getD i 0 := by
  have hgo : ∀ (k acc : Nat) (l : List Nat),
      (∀ u, k ≤ u → lane W32 acc u = 0) →
      (∀ v ∈ l, v < 2 ^ W32) →
      ∀ j, lane W32 (packVec8.go k acc l) j = if j < k then lane W32 acc j else l.getD (j - k) 0 := by
    intro k acc l
    induction l generalizing k acc with
    | nil =>
      intro hz _ j; unfold packVec8.go
      by_cases hj : j < k
      · simp [hj]
      · simp [hj, hz j (by omega)]
    | cons v rest ih =>
      intro hz hl j
      have hv : v < 2 ^ W32 := hl v (by simp)
      have hacc' : ∀ u, k + 1 ≤ u → lane W32 (acc ||| (v <<< (W32 * k))) u = 0 := by
        intro u hu
        rw [lane_or, hz u (by omega), lane_shiftLeft_lane, if_pos (by omega)]
        have hv0 : lane W32 v (u - k) = 0 := (lt_pow_iff_lane_zero (n := 1) hW32).mp (by simpa using hv) (u - k) (by omega)
        simp [hv0]
      unfold packVec8.go
      rw [ih (k + 1) _ hacc' (fun w hw => hl w (by simp [hw])) j]
      by_cases hj : j < k
      · simp [hj, show j < k + 1 by omega, lane_or, lane_shiftLeft_lane, show ¬ k ≤ j by omega]
      · by_cases heq : j = k
        · subst heq
          have hv0 : lane W32 v 0 = v := by rw [lane_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv]
          have hj1 : j < j + 1 := Nat.lt_succ_self j
          simp only [hj1, ite_true, lane_or, lane_shiftLeft_lane, hz j le_rfl, Nat.sub_self, hv0, Nat.zero_or, le_rfl, Nat.lt_irrefl, ite_false]
          try rfl
        · have hsub : j - k = (j - (k + 1)) + 1 := by omega
          simp [hj, show ¬ j < k + 1 by omega, hsub]
  have := hgo 0 0 xs (fun _ _ => lane_zero W32 _) hxs i
  simpa [packVec8] using this

private lemma vecS7_lane (M off : Nat) (tb : S7Tables M) (allO x : Nat) (i : Nat) :
    lane W32 (vecS7 M off tb allO x) i =
      if i < 8 then compress32 tb.popM allO (1 <<< M) (i + off) x else 0 := by
  have hgo : ∀ (k acc r : Nat),
      (∀ u, k ≤ u → lane W32 acc u = 0) →
      ∀ j, lane W32 (vecS7.go M off tb allO x k acc r) j =
        if j < k then lane W32 acc j
        else if j < k + r then compress32 tb.popM allO (1 <<< M) (j + off) x else 0 := by
    intro k acc r
    induction r generalizing k acc with
    | zero =>
      intro hz j; unfold vecS7.go
      by_cases hj : j < k
      · simp [hj]
      · simp [hj, hz j (by omega)]
    | succ r ih =>
      intro hz j
      set c := compress32 tb.popM allO (1 <<< M) (k + off) x
      have hc : c < 2 ^ W32 := by
        unfold c compress32
        rw [show (1 <<< W32) - 1 = 2 ^ W32 - 1 by simp [Nat.shiftLeft_eq], Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      have hacc' : ∀ u, k + 1 ≤ u → lane W32 (acc ||| (c <<< (W32 * k))) u = 0 := by
        intro u hu
        rw [lane_or, hz u (by omega), lane_shiftLeft_lane, if_pos (by omega)]
        have hc0 : lane W32 c (u - k) = 0 := (lt_pow_iff_lane_zero (n := 1) hW32).mp (by simpa using hc) (u - k) (by omega)
        simp [hc0]
      unfold vecS7.go
      rw [ih (k + 1) _ hacc' j]
      by_cases hj : j < k
      · simp [hj, show j < k + 1 by omega, lane_or, lane_shiftLeft_lane, show ¬ k ≤ j by omega]
      · by_cases heq : j = k
        · subst heq
          have hc0 : lane W32 c 0 = c := by rw [lane_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hc]
          have hj1 : j < j + 1 := Nat.lt_succ_self j
          simp only [hj1, ite_true, lane_or, lane_shiftLeft_lane, hz j le_rfl, Nat.sub_self, hc0, Nat.zero_or, le_rfl, Nat.lt_irrefl, ite_false]
          rw [if_pos (by omega)]
        · simp [hj, show ¬ j < k + 1 by omega, show j < k + (r + 1) ↔ j < k + 1 + r by omega]
  have := hgo 0 0 8 (fun _ _ => lane_zero W32 _) i
  simpa [vecS7] using this

-- Exact `SymState` invariant linking `stepS7` directly to `MaxRook15.rowStep`!
def SymState (M r : Nat) (f : Finset (Fin N) → Nat) (x : Nat) : Prop :=
  x < 2 ^ (W32 * 2 ^ M) ∧
  (∀ S : Finset (Fin N), f S = if S.card = r then lane W32 x (maskOf M S) else 0)

private lemma mkS7Tables_notM (M k : Nat) (hk : k < M) :
    (mkS7Tables M).notM.getD k 0 = mkMask W32 (2 ^ M) (fun u => !u.testBit k) := by
  simp [mkS7Tables, mkNotM32, List.getD_eq_getElem?_getD, hk, Nat.shiftLeft_eq]

private lemma mkS7Tables_yesM (M k : Nat) (hk : k < M) :
    (mkS7Tables M).yesM.getD k 0 = mkMask W32 (2 ^ M) (fun u => u.testBit k) := by
  simp [mkS7Tables, mkYesM32, List.getD_eq_getElem?_getD, hk, Nat.shiftLeft_eq]

private lemma mkS7Tables_popM (M q : Nat) (hq : q < M + 1) :
    (mkS7Tables M).popM.getD q 0 = mkMask W32 (2 ^ M) (fun u => popM M u == q) := by
  simp [mkS7Tables, mkPopM32, List.getD_eq_getElem?_getD, hq, Nat.shiftLeft_eq]

private lemma lane_x0_stepS7 (M b : Nat) (first : Bool) (x : Nat)
    (hb : b < M) (hfirst_x : first = true → x = 1) (u : Nat) :
    lane W32 (if first then x else (x &&& (mkS7Tables M).yesM.getD b 0) >>> (W32 * (1 <<< b))) u =
      if u < 2 ^ M ∧ u.testBit b = false then
        lane W32 x (if first then u else u ||| (1 <<< b))
      else 0 := by
  cases first
  · simp only [Bool.false_eq_true, ite_false]
    rw [lane_shiftRight_lane, mkS7Tables_yesM M b hb, lane_and_mkMask hW32]
    by_cases htb : u.testBit b = false
    · have hlt_iff : u + (1 <<< b) < 2 ^ M ↔ u < 2 ^ M := by
        have hadd_or : u + (1 <<< b) = u ||| (1 <<< b) := by
          symm; apply or_eq_add_of_and_eq_zero
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          by_cases hbt : b = t
          · subst hbt; simp [htb]
          · simp [hbt]
        rw [hadd_or]
        constructor
        · intro h
          have : u ≤ u ||| (1 <<< b) := Nat.left_le_or
          omega
        · intro h
          apply lt_two_pow_of_testBit_eq_false; intro t ht
          rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          have h1 : u.testBit t = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) ht))
          simp [h1, show b ≠ t by omega]
      have htb_add : (u + (1 <<< b)).testBit b = true := by
        have hadd_or : u + (1 <<< b) = u ||| (1 <<< b) := by
          symm; apply or_eq_add_of_and_eq_zero
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          by_cases hbt : b = t
          · subst hbt; simp [htb]
          · simp [hbt]
        rw [hadd_or, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp
      have hadd_or : u + (1 <<< b) = u ||| (1 <<< b) := by
        symm; apply or_eq_add_of_and_eq_zero
        apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hbt : b = t
        · subst hbt; simp [htb]
        · simp [hbt]
      rw [hadd_or] at hlt_iff
      simp [htb, htb_add, hadd_or, hlt_iff]
    · have htbt : u.testBit b = true := Bool.eq_true_of_not_eq_false htb
      have hbit_add : (u + (1 <<< b)).testBit b = false := by
        have : u + 2 ^ b = 2 ^ b * (u / 2 ^ b + 1) + u % 2 ^ b := by
          have := (Nat.div_add_mod u (2 ^ b)).symm
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod, this,
          Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))),
          Nat.add_zero]
        have hu1 : (u / 2 ^ b) % 2 = 1 := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod] at htbt
          simpa using htbt
        have : (u / 2 ^ b + 1) % 2 = 0 := by omega
        simp [this]
      simp [htbt, hbit_add]
  · simp only [ite_true, hfirst_x rfl]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hl0 : lane W32 1 u = 0 :=
        (lt_pow_iff_lane_zero (n := 1) hW32).mp (by decide : 1 < 2 ^ (W32 * 1)) u (by omega)
      simp [hl0]

private lemma card_suffM (M : Nat) (hM : M ≤ 15) :
    (Finset.univ.filter (fun j : Fin N => M ≤ j.val)).card = N - M := by
  have := Finset.card_bij (fun (j : Fin N) _ => j.val - M)
    (s := Finset.univ.filter (fun j : Fin N => M ≤ j.val)) (t := range (N - M))
    (fun j hj => Finset.mem_range.mpr (by
      have h1 : M ≤ j.val := (Finset.mem_filter.mp hj).2
      have h2 : j.val < 15 := j.isLt
      change j.val - M < 15 - M; omega))
    (fun a ha b hb hab => by
      have h1 : M ≤ a.val := (Finset.mem_filter.mp ha).2
      have h2 : M ≤ b.val := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega))
    (fun k hk => by
      have h1 : k < 15 - M := Finset.mem_range.mp hk
      exact ⟨⟨k + M, by change k + M < 15; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change M ≤ k + M; omega⟩,
        by change k + M - M = k; omega⟩)
  rw [this, Finset.card_range]

private lemma card_le_suffM (M : Nat) (hM : M ≤ 15) (S : Finset (Fin N)) :
    (S.filter (fun j : Fin N => M ≤ j.val)).card ≤ N - M := by
  rw [← card_suffM M hM]
  exact Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩


private lemma stepS7_preserves_SymState (M H : Nat) (hM : M ≤ 8) (hH : H = N - M) (hH_le : H ≤ 8)
    (b : Fin N) (hbM : b.val < M) (first : Bool) (rPrev x : Nat) (f : Finset (Fin N) → Nat)
    (hSym : SymState M rPrev f x)
    (hfirst_x : first = true → x = 1)
    (hr0 : first = true → rPrev = 0)
    (hbound : ∀ u < 2 ^ M, lane W32 x u < 2 ^ 22) :
    let rAfterL := if b.val == 0 then rPrev else rPrev + 1
    let rAfterB := if first then rAfterL else rAfterL - 1
    let rNext := if first then (if b.val == 0 then 1 else 2) else rPrev + (if b.val == 0 then 0 else 1)
    (first = false → 1 ≤ rAfterL) →
    SymState M rNext (rowStep first b f) (stepS7 M H (mkS7Tables M) b.val first rPrev x) := by
  intro rAfterL rAfterB rNext hrL
  set tb := mkS7Tables M
  set x0 := if first then x else (x &&& tb.yesM.getD b.val 0) >>> (W32 * (1 <<< b.val))
  set xL := if b.val == 0 then x0 else sumShift W32 tb.notM x0 0 b.val
  set xR := sumShift W32 tb.notM xL (b.val + 1) (M - 1 - b.val)
  set xH := sumHidden tb.popM xL rAfterB H 0 (M + 1)
  have hx0_lane : ∀ u, lane W32 x0 u =
      if u < 2 ^ M ∧ u.testBit b.val = false then
        lane W32 x (if first then u else u ||| (1 <<< b.val))
      else 0 := lane_x0_stepS7 M b.val first x hbM hfirst_x
  have hx0_lt22 : ∀ u, lane W32 x0 u < 2 ^ 22 := by
    intro u; rw [hx0_lane u]
    by_cases h : u < 2 ^ M ∧ u.testBit b.val = false
    · rw [if_pos h]
      apply hbound
      cases first
      · change u ||| (1 <<< b.val) < 2 ^ M
        apply lt_two_pow_of_testBit_eq_false; intro t ht
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have h1 : u.testBit t = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide) ht))
        simp [h1, show b.val ≠ t by omega]
      · exact h.1
    · rw [if_neg h]; decide
  have hxL_lane : ∀ u, lane W32 xL u =
      if b.val = 0 then lane W32 x0 u
      else (Finset.Ico 0 b.val).sum (fun k =>
        if u.testBit k ∧ (u ^^^ (1 <<< k)) < 2 ^ M then lane W32 x0 (u ^^^ (1 <<< k)) else 0) := by
    intro u; dsimp only [xL]
    by_cases hb0 : b.val = 0
    · simp [hb0]
    · simp only [beq_iff_eq, hb0, ite_false]
      rw [lane_sumShift hW32 tb.notM x0 0 b.val
        (fun k _ hk => mkS7Tables_notM M k (by omega))
        (fun v => by
          calc (Finset.Ico 0 (0 + b.val)).sum (fun k =>
                if v.testBit k ∧ (v ^^^ (1 <<< k)) < 2 ^ M then lane W32 x0 (v ^^^ (1 <<< k)) else 0)
              ≤ (Finset.Ico 0 (0 + b.val)).sum (fun _ => 2 ^ 22) := by
                refine Finset.sum_le_sum fun k _ => ?_
                split_ifs
                · exact le_of_lt (hx0_lt22 _)
                · exact Nat.zero_le _
            _ = b.val * 2 ^ 22 := by simp
            _ < 2 ^ W32 := by
              have h1 : b.val * 2 ^ 22 ≤ 8 * 2 ^ 22 := Nat.mul_le_mul_right _ (by omega)
              have h2 : 8 * 2 ^ 22 < 2 ^ W32 := by decide
              exact lt_of_le_of_lt h1 h2) u]
      simp
  have hxL_lt25 : ∀ u, lane W32 xL u < 2 ^ 25 := by
    intro u; rw [hxL_lane u]; split_ifs with hb0
    · have := hx0_lt22 u; omega
    · calc (Finset.Ico 0 b.val).sum (fun k =>
            if u.testBit k ∧ (u ^^^ (1 <<< k)) < 2 ^ M then lane W32 x0 (u ^^^ (1 <<< k)) else 0)
          ≤ (Finset.Ico 0 b.val).sum (fun _ => 2 ^ 22) := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs
            · exact le_of_lt (hx0_lt22 _)
            · exact Nat.zero_le _
        _ = b.val * 2 ^ 22 := by simp
        _ < 2 ^ 25 := by
          have h1 : b.val * 2 ^ 22 < 8 * 2 ^ 22 := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
          have h2 : 8 * 2 ^ 22 = 2 ^ 25 := by decide
          omega
  have hxL_zero_of_ge : ∀ u, 2 ^ M ≤ u → lane W32 xL u = 0 := by
    intro u hu; rw [hxL_lane u]; split_ifs with hb0
    · rw [hx0_lane u]; simp [show ¬ u < 2 ^ M by omega]
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hkM : k < M := by have := (Finset.mem_Ico.mp hk).2; omega
      split_ifs with hc
      · exfalso
        have hlt : u < 2 ^ M := by
          apply lt_two_pow_of_testBit_eq_false; intro t ht
          have h1 : (u ^^^ (1 <<< k)).testBit t = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hc.2 (Nat.pow_le_pow_right (by decide) ht))
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h1
          simpa [show k ≠ t by omega] using h1
        omega
      · rfl
  have hxR_lane : ∀ u, lane W32 xR u =
      (Finset.Ico (b.val + 1) M).sum (fun k =>
        if u.testBit k ∧ (u ^^^ (1 <<< k)) < 2 ^ M then lane W32 xL (u ^^^ (1 <<< k)) else 0) := by
    intro u; dsimp only [xR]
    have hsum_eq : b.val + 1 + (M - 1 - b.val) = M := by omega
    rw [lane_sumShift hW32 tb.notM xL (b.val + 1) (M - 1 - b.val)
      (fun k _ hk => mkS7Tables_notM M k (by omega))
      (fun v => by
        calc (Finset.Ico (b.val + 1) (b.val + 1 + (M - 1 - b.val))).sum (fun k =>
              if v.testBit k ∧ (v ^^^ (1 <<< k)) < 2 ^ M then lane W32 xL (v ^^^ (1 <<< k)) else 0)
            ≤ (Finset.Ico (b.val + 1) (b.val + 1 + (M - 1 - b.val))).sum (fun _ => 2 ^ 25) := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact le_of_lt (hxL_lt25 _)
              · exact Nat.zero_le _
          _ ≤ M * 2 ^ 25 := by simp [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)
          _ < 2 ^ W32 := by
            have h1 : M * 2 ^ 25 ≤ 8 * 2 ^ 25 := Nat.mul_le_mul_right _ (by omega)
            have h2 : 8 * 2 ^ 25 < 2 ^ W32 := by decide
            exact lt_of_le_of_lt h1 h2) u, hsum_eq]
  have hxR_lt28 : ∀ u, lane W32 xR u < 2 ^ 28 := by
    intro u; rw [hxR_lane u]
    calc (Finset.Ico (b.val + 1) M).sum (fun k =>
          if u.testBit k ∧ (u ^^^ (1 <<< k)) < 2 ^ M then lane W32 xL (u ^^^ (1 <<< k)) else 0)
        ≤ (Finset.Ico (b.val + 1) M).sum (fun _ => 2 ^ 25) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_of_lt (hxL_lt25 _)
          · exact Nat.zero_le _
      _ ≤ 7 * 2 ^ 25 := by
          simp only [Finset.sum_const, Nat.card_Ico, Nat.nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 28 := by decide
  have hxH_lane : ∀ u, lane W32 xH u =
      if u < 2 ^ M ∧ popM M u ≤ rAfterB ∧ rAfterB - popM M u < H
      then lane W32 xL u * (rAfterB - popM M u + 1) else 0 := by
    intro u; dsimp only [xH]
    have hpop_le : ∀ v, popM M v ≤ M := by
      intro v; induction M with
      | zero => simp [popM]
      | succ m ihm =>
        have h : ∀ k z, popM k z ≤ k := by
          intro k; induction k with
          | zero => intro z; simp [popM]
          | succ k ihk =>
            intro z; rw [popM]
            have : z &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
            have := ihk (z >>> 1); omega
        exact h _ v
    rw [lane_sumHidden hW32 (popM M) tb.popM xL rAfterB H 0 (M + 1)
      (fun q _ hq => mkS7Tables_popM M q (by omega))
      (fun v _ _ _ _ hrH => by
        have h1 := hxL_lt25 v
        have h2 : rAfterB - popM M v + 1 ≤ 8 := by omega
        have h3 : lane W32 xL v * (rAfterB - popM M v + 1) < 2 ^ 25 * 8 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) (Nat.mul_lt_mul_of_pos_right (hxL_lt25 v) (by decide))
        have h4 : 2 ^ 25 * 8 < 2 ^ W32 := by decide
        exact lt_trans h3 h4) u]
    have hlt_M1 : popM M u < M + 1 := Nat.lt_succ_of_le (hpop_le u)
    simp [hlt_M1]
  have hxH_lt29 : ∀ u, lane W32 xH u < 2 ^ 29 := by
    intro u; rw [hxH_lane u]; split_ifs with hc
    · have h2 : rAfterB - popM M u + 1 ≤ 8 := by omega
      have h3 : lane W32 xL u * (rAfterB - popM M u + 1) < 2 ^ 25 * 8 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) (Nat.mul_lt_mul_of_pos_right (hxL_lt25 u) (by decide))
      have h4 : 2 ^ 25 * 8 < 2 ^ 29 := by decide
      exact lt_trans h3 h4
    · decide
  have hx_add : ∀ u, lane W32 (xR + xH) u = lane W32 xR u + lane W32 xH u :=
    lane_add_of_no_carry hW32 (fun u =>
      lt_trans (Nat.add_lt_add (hxR_lt28 u) (hxH_lt29 u)) (by decide : 2 ^ 28 + 2 ^ 29 < 2 ^ W32))
  have hx_lt : xR + xH < 2 ^ (W32 * 2 ^ M) := by
    rw [lt_pow_iff_lane_zero hW32]; intro u hu
    rw [hx_add u, hxR_lane u, hxH_lane u]
    rw [if_neg (show ¬ (u < 2 ^ M ∧ popM M u ≤ rAfterB ∧ rAfterB - popM M u < H) by omega), Nat.add_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkM : k < M := (Finset.mem_Ico.mp hk).2
    split_ifs with hc
    · exfalso
      have hlt : u < 2 ^ M := by
        apply lt_two_pow_of_testBit_eq_false; intro t ht
        have h1 : (u ^^^ (1 <<< k)).testBit t = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hc.2 (Nat.pow_le_pow_right (by decide) ht))
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h1
        simpa [show k ≠ t by omega] using h1
      omega
    · rfl
  refine ⟨hx_lt, fun S => ?_⟩
  change rowStep first b f S = if S.card = rNext then lane W32 (xR + xH) (maskOf M S) else 0
  unfold rowStep
  by_cases hbS : b ∈ S
  · simp only [hbS, ite_true]
    split_ifs with hcard
    · rw [hx_add, hxR_lane, hxH_lane]
      have hbt : (maskOf M S).testBit b.val = true := by
        rw [maskOf_testBit M (by change M ≤ 15; omega) S b.val, dif_pos hbM]; simp [hbS]
      have hxL0 : ∀ v, v.testBit b.val = true → lane W32 xL v = 0 := by
        intro v hvb; rw [hxL_lane v]; split_ifs with hb0
        · rw [hx0_lane v]; simp [hvb]
        · refine Finset.sum_eq_zero fun k hk => ?_
          have hkb : k ≠ b.val := by have := (Finset.mem_Ico.mp hk).2; omega
          split_ifs
          · rw [hx0_lane]
            have hvt : (v ^^^ (1 <<< k)).testBit b.val = true := by
              rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [hkb, hvb]
            simp [hvt]
          · rfl
      have hR0 : (Finset.Ico (b.val + 1) M).sum (fun k =>
          if (maskOf M S).testBit k ∧ (maskOf M S ^^^ (1 <<< k)) < 2 ^ M
          then lane W32 xL (maskOf M S ^^^ (1 <<< k)) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkb : k ≠ b.val := by have := (Finset.mem_Ico.mp hk).1; omega
          split_ifs
          · apply hxL0
            rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [hkb, hbt]
          · rfl
      rw [hR0, Nat.zero_add]
      split_ifs <;> simp [hxL0 _ hbt]
    · rfl
  · simp only [hbS, ite_false]
    -- Establish `rNext = rAfterB + 1`
    have hrNext_eq : rNext = rAfterB + 1 := by
      cases first
      · have h := hrL rfl
        simp only [rNext, rAfterB, rAfterL, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hb0 : b.val = 0 <;> simp [hb0] at h ⊢ <;> omega
      · have h0 := hr0 rfl; simp only [rNext, rAfterB, rAfterL, ite_true, h0]
        by_cases hb0 : b.val = 0 <;> simp [hb0]
    -- Helper: `T = if first then S else insert b S`, `|T| = rAfterB + 1 + (if first then 0 else 1)`
    set T := if first then S else insert b S
    have hT_card : T.card = if first then S.card else S.card + 1 := by
      cases first <;> simp [T, hbS]
    -- Helper: `sum` over `C ∈ rowChoices b` with `C ⊆ S`!
    have hmem_rc : ∀ C : Finset (Fin N), C ∈ rowChoices b ↔
        b ∉ C ∧ ((∃ j : Fin N, j < b) → ∃! j : Fin N, j < b ∧ j ∈ C) ∧
                ((∃ j : Fin N, b < j) → ∃! j : Fin N, b < j ∧ j ∈ C) := by
      intro C
      constructor
      · intro hC
        unfold rowChoices at hC
        rcases Finset.mem_image.mp hC with ⟨⟨L, R⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hL, hR⟩
        have hb1 : b.val + 1 ≠ N := by change b.val + 1 ≠ 15; omega
        simp only [hb1, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hR
        rcases hR with ⟨r, hr, rfl⟩
        by_cases hb0 : b.val = 0
        · simp only [hb0, ite_true, Finset.mem_singleton] at hL; subst hL
          refine ⟨by simp [ne_of_lt hr], fun ⟨j0, hj0⟩ => by exfalso; have : j0.val < b.val := hj0; omega,
            fun _ => ⟨r, ⟨hr, by simp⟩, fun x ⟨_, hx⟩ => by simpa using hx⟩⟩
        · simp only [hb0, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hL
          rcases hL with ⟨l, hl, rfl⟩
          refine ⟨by simp [ne_of_gt hl, ne_of_lt hr],
            fun _ => ⟨l, ⟨hl, by simp⟩, fun x ⟨hx, hm⟩ => by
              simp at hm; rcases hm with rfl | rfl
              · rfl
              · exact (lt_asymm hx hr).elim⟩,
            fun _ => ⟨r, ⟨hr, by simp⟩, fun x ⟨hx, hm⟩ => by
              simp at hm; rcases hm with rfl | rfl
              · exact (lt_asymm hx hl).elim
              · rfl⟩⟩
      · rintro ⟨hbC, hL, hR⟩
        unfold rowChoices
        have hb1 : b.val + 1 ≠ N := by change b.val + 1 ≠ 15; omega
        rcases hR ⟨⟨b.val + 1, by have := b.isLt; change b.val + 1 < 15; omega⟩, show b.val < b.val + 1 by omega⟩ with ⟨r, ⟨hbr, hrC⟩, hru⟩
        by_cases hb0 : b.val = 0
        · refine Finset.mem_image.mpr ⟨(∅, {r}), Finset.mem_product.mpr ⟨by simp [hb0],
            by simp only [hb1, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
               exact ⟨r, hbr, rfl⟩⟩, ?_⟩
          ext j; simp only [Finset.empty_union, Finset.mem_singleton]
          constructor
          · rintro rfl; exact hrC
          · intro hjC
            rcases lt_trichotomy j b with h | rfl | h
            · exfalso; have : j.val < b.val := h; omega
            · exact (hbC hjC).elim
            · exact hru j ⟨h, hjC⟩
        · rcases hL ⟨⟨0, by decide⟩, show 0 < b.val by omega⟩ with ⟨l, ⟨hlb, hlC⟩, hlu⟩
          refine Finset.mem_image.mpr ⟨({l}, {r}), Finset.mem_product.mpr ⟨
            by simp only [hb0, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
               exact ⟨l, hlb, rfl⟩,
            by simp only [hb1, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
               exact ⟨r, hbr, rfl⟩⟩, ?_⟩
          ext j; simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl); exact hlC; exact hrC
          · intro hjC
            rcases lt_trichotomy j b with h | rfl | h
            · exact Or.inl (hlu j ⟨h, hjC⟩)
            · exact (hbC hjC).elim
            · exact Or.inr (hru j ⟨h, hjC⟩)
    have hcard_C : ∀ C ∈ rowChoices b, C.card = if b.val = 0 then 1 else 2 := by
      intro C hC; unfold rowChoices at hC
      rcases Finset.mem_image.mp hC with ⟨⟨L, R⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hL, hR⟩
      have hb1 : b.val + 1 ≠ N := by change b.val + 1 ≠ 15; omega
      simp only [hb1, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hR
      rcases hR with ⟨r, hr, rfl⟩
      by_cases hb0 : b.val = 0
      · simp only [hb0, ite_true, Finset.mem_singleton] at hL; subst hL; simp [hb0]
      · simp only [hb0, ite_false, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hL
        rcases hL with ⟨l, hl, rfl⟩
        have hne : l ≠ r := ne_of_lt (lt_trans hl hr)
        simp [hb0, hne]
    set T := if first then S else insert b S
    have hT_card : T.card = if first then S.card else S.card + 1 := by
      cases first <;> simp [T, hbS]
    have hcard_diff : ∀ C ∈ (rowChoices b).filter (fun C => C ⊆ S),
        (T \ C).card = rPrev ↔ S.card = rNext := by
      intro C hC
      have hCsub : C ⊆ S := (Finset.mem_filter.mp hC).2
      have hCsubT : C ⊆ T := by
        cases first
        · simp only [T, Bool.false_eq_true, ite_false]; exact subset_trans hCsub (Finset.subset_insert _ _)
        · exact hCsub
      have hCcard := hcard_C C (Finset.mem_filter.mp hC).1
      have hCle : C.card ≤ S.card := Finset.card_le_card hCsub
      rw [Finset.card_sdiff_of_subset hCsubT, hT_card, hCcard]
      cases first
      · have h := hrL rfl
        simp only [rNext, rAfterL, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hb0 : b.val = 0
        · simp [hb0] at hCcard h ⊢
        · have hle : 2 ≤ S.card := by have := Finset.card_le_card hCsub; simp [hb0] at hCcard; omega
          simp [hb0] at hCcard h ⊢; omega
      · have h0 := hr0 rfl; simp only [rNext, ite_true, h0]
        by_cases hb0 : b.val = 0
        · have hle : 1 ≤ S.card := by have := Finset.card_le_card hCsub; simp [hb0] at hCcard; omega
          simp [hb0] at hCcard ⊢; omega
        · have hle : 2 ≤ S.card := by have := Finset.card_le_card hCsub; simp [hb0] at hCcard; omega
          simp [hb0] at hCcard ⊢; omega
    by_cases hcard : S.card = rNext
    · rw [if_pos hcard, hx_add, hxR_lane, hxH_lane]
      have hf_eq : ∀ C ∈ (rowChoices b).filter (fun C => C ⊆ S),
          f (T \ C) = lane W32 x0 (maskOf M (S \ C)) := by
        intro C hC
        have hcd := (hcard_diff C hC).mpr hcard
        rw [hSym.2 (T \ C), if_pos hcd]
        have hbC : b ∉ C := fun h => hbS ((Finset.mem_filter.mp hC).2 h)
        have hSC_bit : (maskOf M (S \ C)).testBit b.val = false := by
          rw [maskOf_testBit M (by change M ≤ 15; omega) _ b.val, dif_pos hbM]; simp [hbS]
        rw [hx0_lane, if_pos ⟨maskOf_lt M _, hSC_bit⟩]
        cases first
        · simp only [T, Bool.false_eq_true, ite_false]
          have : insert b S \ C = insert b (S \ C) := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, h2⟩
            · rintro (h1 | ⟨h1, h2⟩)
              · exact ⟨Or.inl h1, h1 ▸ hbC⟩
              · exact ⟨Or.inr h1, h2⟩
          rw [this, maskOf_insert M (by change M ≤ 15; omega) (S \ C) b hbM]
        · simp [T]
      rw [Finset.sum_congr rfl hf_eq]
      have hmask_xor : ∀ (A : Finset (Fin N)) (k : Nat) (hk : k < M),
          (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ∈ A →
          maskOf M (A.erase ⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩) = maskOf M A ^^^ (1 <<< k) :=
        fun A k hk hmem => maskOf_erase M (by change M ≤ 15; omega) A ⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ hk hmem
      have hL_eq : ∀ (A : Finset (Fin N)),
          lane W32 xL (maskOf M A) =
            if b.val = 0 then lane W32 x0 (maskOf M A)
            else ∑ jl ∈ (Finset.Ico 0 b.val).filter (fun k => (⟨k % 15, Nat.mod_lt _ (by decide)⟩ : Fin N) ∈ A),
              lane W32 x0 (maskOf M (A.erase ⟨jl % 15, Nat.mod_lt _ (by decide)⟩)) := by
        intro A; rw [hxL_lane]; split_ifs with hb0
        · rfl
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkM : k < M := by have := (Finset.mem_Ico.mp hk).2; omega
          have hk15 : k % 15 = k := Nat.mod_eq_of_lt (by omega)
          have htb_iff : (maskOf M A).testBit k = true ↔ (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ∈ A := by
            rw [maskOf_testBit M (by change M ≤ 15; omega) A k, dif_pos hkM]; simp
          by_cases hmem : (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ∈ A
          · have hlt : maskOf M A ^^^ (1 <<< k) < 2 ^ M := by
              rw [← hmask_xor A k hkM hmem]; exact maskOf_lt M _
            simp [htb_iff.mpr hmem, hlt, hmem, hk15, hmask_xor A k hkM hmem]
          · have hbf : (maskOf M A).testBit k = false := by
              rw [maskOf_testBit M (by change M ≤ 15; omega) A k, dif_pos hkM]; simp [hmem]
            simp [hbf, hmem, hk15]
      have hsum_R_eq :
          (Finset.Ico (b.val + 1) M).sum (fun k =>
            if (maskOf M S).testBit k ∧ (maskOf M S ^^^ (1 <<< k)) < 2 ^ M
            then lane W32 xL (maskOf M S ^^^ (1 <<< k)) else 0) =
          ∑ jr ∈ (Finset.Ico (b.val + 1) M).filter (fun k => (⟨k % 15, Nat.mod_lt _ (by decide)⟩ : Fin N) ∈ S),
            lane W32 xL (maskOf M (S.erase ⟨jr % 15, Nat.mod_lt _ (by decide)⟩)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkM : k < M := (Finset.mem_Ico.mp hk).2
        have hk15 : k % 15 = k := Nat.mod_eq_of_lt (by omega)
        have htb_iff : (maskOf M S).testBit k = true ↔ (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ∈ S := by
          rw [maskOf_testBit M (by change M ≤ 15; omega) S k, dif_pos hkM]; simp
        by_cases hmem : (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ∈ S
        · have hlt : maskOf M S ^^^ (1 <<< k) < 2 ^ M := by
            rw [← hmask_xor S k hkM hmem]; exact maskOf_lt M _
          simp [htb_iff.mpr hmem, hlt, hmem, hk15, hmask_xor S k hkM hmem]
        · have hbf : (maskOf M S).testBit k = false := by
            rw [maskOf_testBit M (by change M ≤ 15; omega) S k, dif_pos hkM]; simp [hmem]
          simp [hbf, hmem, hk15]
      have hcard_suff : (S.filter (fun j : Fin N => M ≤ j.val)).card = rAfterB + 1 - popM M (maskOf M S) := by
        rw [popM_eq_card_inter M (by change M ≤ 15; omega) S]
        have hpart : (S.filter (fun j : Fin N => j.val < M)).card +
            (S.filter (fun j : Fin N => M ≤ j.val)).card = S.card := by
          have hdisj : Disjoint (S.filter (fun j : Fin N => j.val < M)) (S.filter (fun j : Fin N => M ≤ j.val)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
          have hun : S.filter (fun j : Fin N => j.val < M) ∪ S.filter (fun j : Fin N => M ≤ j.val) = S := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases hlt : j.val < M; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, by omega⟩
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        rw [hcard, hrNext_eq] at hpart; omega
      have hH_eq :
          (if maskOf M S < 2 ^ M ∧ popM M (maskOf M S) ≤ rAfterB ∧ rAfterB - popM M (maskOf M S) < H
           then lane W32 xL (maskOf M S) * (rAfterB - popM M (maskOf M S) + 1) else 0) =
          ∑ _r ∈ S.filter (fun j : Fin N => M ≤ j.val), lane W32 xL (maskOf M S) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, hcard_suff]
        have hle_H : (S.filter (fun j : Fin N => M ≤ j.val)).card ≤ H := by
          rw [hH]; exact card_le_suffM M (by omega) S
        by_cases hpos : popM M (maskOf M S) ≤ rAfterB
        · have hdiff_lt : rAfterB - popM M (maskOf M S) < H := by rw [hcard_suff] at hle_H; omega
          simp [maskOf_lt M S, hpos, hdiff_lt, show rAfterB + 1 - popM M (maskOf M S) = rAfterB - popM M (maskOf M S) + 1 by omega]
        · have h0 : rAfterB + 1 - popM M (maskOf M S) = 0 := by omega
          simp [hpos, h0]
      rw [hsum_R_eq, hH_eq]
      have hmask_ge : ∀ r : Fin N, M ≤ r.val → maskOf M (S.erase r) = maskOf M S := by
        intro r hr; apply Nat.eq_of_testBit_eq; intro k
        rw [maskOf_testBit M (by change M ≤ 15; omega) _ k, maskOf_testBit M (by change M ≤ 15; omega) _ k]
        by_cases hk : k < M
        · simp [hk, show (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ≠ r from fun h => by have := congrArg Fin.val h; dsimp at this; omega]
        · simp [hk]
      have hcomb_R :
          ∑ jr ∈ (Finset.Ico (b.val + 1) M).filter (fun k => (⟨k % 15, Nat.mod_lt _ (by decide)⟩ : Fin N) ∈ S),
            lane W32 xL (maskOf M (S.erase ⟨jr % 15, Nat.mod_lt _ (by decide)⟩)) +
          ∑ _r ∈ S.filter (fun j : Fin N => M ≤ j.val), lane W32 xL (maskOf M S) =
          ∑ r ∈ S.filter (fun j : Fin N => b < j), lane W32 xL (maskOf M (S.erase r)) := by
        have h1 :
            ∑ jr ∈ (Finset.Ico (b.val + 1) M).filter (fun k => (⟨k % 15, Nat.mod_lt _ (by decide)⟩ : Fin N) ∈ S),
              lane W32 xL (maskOf M (S.erase ⟨jr % 15, Nat.mod_lt _ (by decide)⟩)) =
            ∑ r ∈ S.filter (fun j : Fin N => b < j ∧ j.val < M), lane W32 xL (maskOf M (S.erase r)) := by
          refine Finset.sum_bij (fun k hk => ⟨k, by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2; change k < 15; omega⟩) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hI, hS⟩
            have hI' := Finset.mem_Ico.mp hI
            have hk15 : k % 15 = k := Nat.mod_eq_of_lt (by omega)
            exact Finset.mem_filter.mpr ⟨by simpa [hk15] using hS, show b.val < k ∧ k < M by omega⟩
          · intro a _ c _ h; exact congrArg Fin.val h
          · intro r hr; rcases Finset.mem_filter.mp hr with ⟨hS, hlt1, hlt2⟩
            have hr15 : r.val % 15 = r.val := Nat.mod_eq_of_lt r.isLt
            exact ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by show b.val + 1 ≤ r.val; exact hlt1, hlt2⟩, by simpa [hr15] using hS⟩, Fin.ext rfl⟩
          · intro k hk; have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1; have hk15 : k % 15 = k := Nat.mod_eq_of_lt (by omega); simp [hk15]
        have h2 : ∑ _r ∈ S.filter (fun j : Fin N => M ≤ j.val), lane W32 xL (maskOf M S) =
            ∑ r ∈ S.filter (fun j : Fin N => M ≤ j.val), lane W32 xL (maskOf M (S.erase r)) :=
          Finset.sum_congr rfl fun r hr => by rw [hmask_ge r (Finset.mem_filter.mp hr).2]
        rw [h1, h2]
        have hdisj : Disjoint (S.filter (fun j : Fin N => b < j ∧ j.val < M)) (S.filter (fun j : Fin N => M ≤ j.val)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hun : S.filter (fun j : Fin N => b < j ∧ j.val < M) ∪ S.filter (fun j : Fin N => M ≤ j.val) =
            S.filter (fun j : Fin N => b < j) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hS, hlt, _⟩ | ⟨hS, hge⟩)
            · exact ⟨hS, hlt⟩
            · exact ⟨hS, show b.val < j.val by omega⟩
          · rintro ⟨hS, hlt⟩; by_cases hM' : j.val < M; exact Or.inl ⟨hS, hlt, hM'⟩; exact Or.inr ⟨hS, by omega⟩
        rw [← Finset.sum_union hdisj, hun]
      rw [hcomb_R]
      -- Clean `sum_image` equality (zero Classical.choose!)
      by_cases hb0 : b.val = 0
      · have hset_eq : (rowChoices b).filter (fun C => C ⊆ S) =
            (S.filter (fun j : Fin N => b < j)).image (fun r => ({r} : Finset (Fin N))) := by
          ext C; simp only [Finset.mem_filter, Finset.mem_image, hmem_rc]
          constructor
          · rintro ⟨⟨hbC, _, hR⟩, hsub⟩
            rcases hR ⟨⟨b.val + 1, by have := b.isLt; change b.val + 1 < 15; omega⟩, show b.val < b.val + 1 by omega⟩ with ⟨r, ⟨hbr, hrC⟩, hru⟩
            refine ⟨r, ⟨hsub hrC, hbr⟩, ?_⟩
            ext j; simp only [Finset.mem_singleton]
            constructor
            · rintro rfl; exact hrC
            · intro hjC
              rcases lt_trichotomy j b with h | rfl | h
              · exfalso; have : j.val < b.val := h; omega
              · exact (hbC hjC).elim
              · exact hru j ⟨h, hjC⟩
          · rintro ⟨r, ⟨hrS, hbr⟩, rfl⟩
            exact ⟨⟨by simp [ne_of_lt hbr],
              fun ⟨j0, hj0⟩ => by exfalso; have : j0.val < b.val := hj0; omega,
              fun _ => ⟨r, ⟨hbr, by simp⟩, fun x ⟨_, hx⟩ => by simpa using hx⟩⟩, by simpa⟩
        rw [hset_eq, Finset.sum_image (fun a _ c _ h => Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sdiff_singleton_eq_erase, hL_eq, if_pos hb0]
      · have hset_eq : (rowChoices b).filter (fun C => C ⊆ S) =
            (S.filter (fun j : Fin N => b < j) ×ˢ S.filter (fun j : Fin N => j < b)).image (fun p => ({p.2, p.1} : Finset (Fin N))) := by
          ext C; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, hmem_rc]
          constructor
          · rintro ⟨⟨hbC, hL, hR⟩, hsub⟩
            rcases hL ⟨⟨0, by decide⟩, show 0 < b.val by omega⟩ with ⟨l, ⟨hlb, hlC⟩, hlu⟩
            rcases hR ⟨⟨b.val + 1, by have := b.isLt; change b.val + 1 < 15; omega⟩, show b.val < b.val + 1 by omega⟩ with ⟨r, ⟨hbr, hrC⟩, hru⟩
            refine ⟨(r, l), ⟨⟨hsub hrC, hbr⟩, ⟨hsub hlC, hlb⟩⟩, ?_⟩
            ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl); exact hlC; exact hrC
            · intro hjC
              rcases lt_trichotomy j b with h | rfl | h
              · exact Or.inl (hlu j ⟨h, hjC⟩)
              · exact (hbC hjC).elim
              · exact Or.inr (hru j ⟨h, hjC⟩)
          · rintro ⟨⟨r, l⟩, ⟨⟨hrS, hbr⟩, ⟨hlS, hlb⟩⟩, rfl⟩
            refine ⟨⟨by simp [ne_of_gt hlb, ne_of_lt hbr],
              fun _ => ⟨l, ⟨hlb, by simp⟩, fun x ⟨hxb, hx⟩ => by
                simp at hx; rcases hx with rfl | rfl
                · rfl
                · exact (lt_asymm hxb hbr).elim⟩,
              fun _ => ⟨r, ⟨hbr, by simp⟩, fun x ⟨hxb, hx⟩ => by
                simp at hx; rcases hx with rfl | rfl
                · exact (lt_asymm hxb hlb).elim
                · rfl⟩⟩, ?_⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        have hinj : ∀ p1 ∈ S.filter (fun j : Fin N => b < j) ×ˢ S.filter (fun j : Fin N => j < b),
            ∀ p2 ∈ S.filter (fun j : Fin N => b < j) ×ˢ S.filter (fun j : Fin N => j < b),
            ({p1.2, p1.1} : Finset (Fin N)) = {p2.2, p2.1} → p1 = p2 := by
          intro ⟨r1, l1⟩ h1 ⟨r2, l2⟩ h2 heq
          rcases Finset.mem_product.mp h1 with ⟨hr1, hl1⟩
          rcases Finset.mem_product.mp h2 with ⟨hr2, hl2⟩
          have hb1 := (Finset.mem_filter.mp hr1).2; have hl1' := (Finset.mem_filter.mp hl1).2
          have hb2 := (Finset.mem_filter.mp hr2).2; have hl2' := (Finset.mem_filter.mp hl2).2
          have hm1 : r1 ∈ ({l2, r2} : Finset (Fin N)) := by rw [← heq]; simp
          have hm2 : l1 ∈ ({l2, r2} : Finset (Fin N)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          have hreq : r1 = r2 := hm1.elim (fun h => (lt_asymm (h ▸ hb1) hl2').elim) id
          have hleq : l1 = l2 := hm2.elim id (fun h => (lt_asymm (h ▸ hl1') hb2).elim)
          exact Prod.ext hreq hleq
        rw [hset_eq, Finset.sum_image hinj, Finset.sum_product]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hbr : b < r := (Finset.mem_filter.mp hr).2
        rw [hL_eq, if_neg hb0]
        refine Finset.sum_bij (fun l hl => l.val) ?_ ?_ ?_ ?_
        · intro l hl; rcases Finset.mem_filter.mp hl with ⟨hlS, hlb⟩
          have hl15 : l.val % 15 = l.val := Nat.mod_eq_of_lt l.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlb⟩,
            by simpa [hl15] using Finset.mem_erase.mpr ⟨ne_of_lt (lt_trans hlb hbr), hlS⟩⟩
        · intro a _ c _ h; exact Fin.ext h
        · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hI, hmem⟩
          have hk15 : k % 15 = k := Nat.mod_eq_of_lt (by have := (Finset.mem_Ico.mp hI).2; omega)
          have hmem' : (⟨k, by have := (Finset.mem_Ico.mp hI).2; change k < 15; omega⟩ : Fin N) ∈ S := by
            have := (Finset.mem_erase.mp (by simpa [hk15] using hmem)).2
            exact this
          exact ⟨⟨k, by have := (Finset.mem_Ico.mp hI).2; change k < 15; omega⟩,
            Finset.mem_filter.mpr ⟨hmem', (Finset.mem_Ico.mp hI).2⟩, rfl⟩
        · intro l _; have hl15 : l.val % 15 = l.val := Nat.mod_eq_of_lt l.isLt
          congr 2; ext j; simp [hl15, Finset.mem_sdiff, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
    · rw [if_neg hcard]
      refine Finset.sum_eq_zero fun C hC => ?_
      rw [hSym.2 (T \ C), if_neg (mt (hcard_diff C hC).mp hcard)]

private lemma sum_filter_eq_compress32 (M p x : Nat) (hM : M ≤ 8)
    (hx : x < 2 ^ (W32 * 2 ^ M))
    (hbound : ∀ u < 2 ^ M, lane W32 x u < 2 ^ 22) :
    compress32 (mkS7Tables M).popM (allOnes32 (2 ^ M)) (2 ^ M) p x =
      if p < M + 1 then (range (2 ^ M)).sum (fun u => if popM M u = p then lane W32 x u else 0) else 0 := by
  unfold compress32 allOnes32
  by_cases hp : p < M + 1
  · rw [if_pos hp, mkS7Tables_popM M p hp]
    set y := x &&& mkMask W32 (2 ^ M) (fun u => popM M u == p)
    have hy_lane : ∀ u, lane W32 y u = if u < 2 ^ M ∧ popM M u = p then lane W32 x u else 0 := by
      intro u; rw [lane_and_mkMask hW32]
      by_cases h : u < 2 ^ M ∧ popM M u = p
      · simp [h]
      · have hnot : ¬ (u < 2 ^ M ∧ (popM M u == p) = true) := fun hc => h ⟨hc.1, beq_iff_eq.mp hc.2⟩
        rw [if_neg hnot, if_neg h]
    have hy_lt : y < 2 ^ (W32 * 2 ^ M) := by
      rw [lt_pow_iff_lane_zero hW32]; intro u hu; rw [hy_lane u]; simp [show ¬ u < 2 ^ M by omega]
    have hsum_lt : (range (2 ^ M)).sum (fun u => lane W32 y u) < 2 ^ W32 := by
      calc (range (2 ^ M)).sum (fun u => lane W32 y u)
          ≤ (range (2 ^ M)).sum (fun _ => 2 ^ 22) := Finset.sum_le_sum fun u hu => by
            rw [hy_lane u]; split_ifs
            · exact le_of_lt (hbound u (Finset.mem_range.mp hu))
            · exact Nat.zero_le _
        _ = 2 ^ M * 2 ^ 22 := by simp
        _ ≤ 2 ^ 8 * 2 ^ 22 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hM)
        _ < 2 ^ W32 := by decide
    have hcomp := compressSWAR_eq_sum hW32 (Nat.pow_pos (by decide : 0 < 2)) hy_lt hsum_lt
    dsimp only at hcomp
    rw [hcomp]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hy_lane u]; simp [Finset.mem_range.mp hu]
  · rw [if_neg hp]
    have hget0 : (mkS7Tables M).popM.getD p 0 = 0 := by
      simp [mkS7Tables, List.getD_eq_getElem?_getD, show ¬ p < M + 1 by omega]
    rw [List.getD_eq_getElem?_getD] at hget0; simp [hget0]

private lemma sum_filter_card_eq_compress32 (M p r x : Nat) (hM : M ≤ 8) (hp : p < M + 1)
    (f : Finset (Fin N) → Nat) (hSym : SymState M r f x)
    (hbound : ∀ u < 2 ^ M, lane W32 x u < 2 ^ 22) :
    (Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ (S.filter (fun j => j.val < M)).card = p)).sum f =
      if p ≤ r ∧ r - p ≤ N - M then
        Nat.choose (N - M) (r - p) * compress32 (mkS7Tables M).popM (allOnes32 (2 ^ M)) (2 ^ M) p x
      else 0 := by
  rw [sum_filter_eq_compress32 M p x hM hSym.1 hbound, if_pos hp]
  -- Group `S` by `(U := S ∩ prefA M, V := S ∩ suffB M)`!
  by_cases hcond : p ≤ r ∧ r - p ≤ N - M
  · rw [if_pos hcond, Finset.mul_sum]
    have hf_eq : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ (S.filter (fun j => j.val < M)).card = p),
        f S = lane W32 x (maskOf M S) := fun S hS => by
      rw [hSym.2 S, if_pos (Finset.mem_filter.mp hS).2.1]
    rw [Finset.sum_congr rfl hf_eq]
    have hmul_if : ∀ i, Nat.choose (N - M) (r - p) * (if popM M i = p then lane W32 x i else 0) =
        if popM M i = p then Nat.choose (N - M) (r - p) * lane W32 x i else 0 := fun i => by
      split_ifs <;> simp
    simp_rw [hmul_if]
    rw [← Finset.sum_filter]
    -- Count fibres over `u ∈ range (2^M)` with `popM M u = p`!
    have hfibre : ∀ u ∈ (range (2 ^ M)).filter (fun u => popM M u = p),
        (Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ maskOf M S = u)).card =
          Nat.choose (N - M) (r - p) := by
      intro u hu
      have hup := (Finset.mem_filter.mp hu).2
      have hult := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      -- Biject `{S : |S|=r ∧ maskOf M S = u}` with `powersetCard (r - p) (suffB M)`!
      let suffM : Finset (Fin N) := Finset.univ.filter (fun j => M ≤ j.val)
      have hcard_suffM : suffM.card = N - M := card_suffM M (by omega)
      rw [← hcard_suffM, ← Finset.card_powersetCard (r - p) suffM]
      refine Finset.card_bij (fun S _ => S.filter (fun j => M ≤ j.val)) ?_ ?_ ?_
      · intro S hS; rcases Finset.mem_filter.mp hS with ⟨_, hSc, hSm⟩
        refine Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, ?_⟩
        have hpart : (S.filter (fun j : Fin N => j.val < M)).card + (S.filter (fun j : Fin N => M ≤ j.val)).card = S.card := by
          have hdisj : Disjoint (S.filter (fun j : Fin N => j.val < M)) (S.filter (fun j : Fin N => M ≤ j.val)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
          have hun : S.filter (fun j : Fin N => j.val < M) ∪ S.filter (fun j : Fin N => M ≤ j.val) = S := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases hl : j.val < M; exact Or.inl ⟨h, hl⟩; exact Or.inr ⟨h, by omega⟩
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hpc : (S.filter (fun j : Fin N => j.val < M)).card = p := by
          rw [← popM_eq_card_inter M (by change M ≤ 15; omega) S, hSm, hup]
        omega
      · intro S1 hS1 S2 hS2 heq
        have hm1 := (Finset.mem_filter.mp hS1).2.2
        have hm2 := (Finset.mem_filter.mp hS2).2.2
        ext j; by_cases hj : j.val < M
        · have ht1 : (maskOf M S1).testBit j.val = decide (j ∈ S1) := by
            rw [maskOf_testBit M (by change M ≤ 15; omega) S1 j.val, dif_pos hj]
          have ht2 : (maskOf M S2).testBit j.val = decide (j ∈ S2) := by
            rw [maskOf_testBit M (by change M ≤ 15; omega) S2 j.val, dif_pos hj]
          rw [hm1, ← hm2] at ht1; rw [ht1] at ht2; simpa using ht2
        · have hj' : M ≤ j.val := by omega
          have := congrArg (fun T => j ∈ T) heq
          simpa [hj'] using this
      · intro V hV
        rcases Finset.mem_powersetCard.mp hV with ⟨hVsub, hVcard⟩
        let U : Finset (Fin N) := Finset.univ.filter (fun j => j.val < M ∧ u.testBit j.val = true)
        refine ⟨U ∪ V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun j hjU hjV => by
            have := (Finset.mem_filter.mp hjU).2.1; have := (Finset.mem_filter.mp (hVsub hjV)).2; omega
          have hUm : maskOf M U = u := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [maskOf_testBit M (by change M ≤ 15; omega) U k]
            by_cases hk : k < M
            · simp [hk, U]
            · simp only [hk, dite_false]
              exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hult (Nat.pow_le_pow_right (by decide) (by omega)))).symm
          have hUc : U.card = p := by
            have : (U.filter (fun j : Fin N => j.val < M)) = U := by
              ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hj; exact (Finset.mem_filter.mp hj).2.1
            rw [← this, ← popM_eq_card_inter M (by change M ≤ 15; omega) U, hUm, hup]
          rw [Finset.card_union_of_disjoint hdisj, hUc, hVcard]; omega
        · apply Nat.eq_of_testBit_eq; intro k
          rw [maskOf_testBit M (by change M ≤ 15; omega) (U ∪ V) k]
          by_cases hk : k < M
          · simp only [hk, dite_true, Finset.mem_union]
            have hnotV : (⟨k, by have : M ≤ 8 := hM; change k < 15; omega⟩ : Fin N) ∉ V := fun h => by
              have : M ≤ k := (Finset.mem_filter.mp (hVsub h)).2; omega
            simp [U, hk, hnotV]
          · simp only [hk, dite_false]
            exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hult (Nat.pow_le_pow_right (by decide) (by omega)))).symm
        · ext j; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hU | hV', hge⟩
            · exfalso; have := (Finset.mem_filter.mp hU).2.1; omega
            · exact hV'
          · intro hV'; exact ⟨Or.inr hV', (Finset.mem_filter.mp (hVsub hV')).2⟩
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ (S.filter (fun j => j.val < M)).card = p),
            lane W32 x (maskOf M S)
        = ∑ u ∈ (range (2 ^ M)).filter (fun u => popM M u = p),
            ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ maskOf M S = u), lane W32 x u := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := maskOf M)]
          · refine Finset.sum_congr rfl fun u hu => ?_
            have hup := (Finset.mem_filter.mp hu).2
            have heq_s : (Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ (S.filter (fun j => j.val < M)).card = p)).filter (fun S => maskOf M S = u) =
                Finset.univ.filter (fun S : Finset (Fin N) => S.card = r ∧ maskOf M S = u) := by
              ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
              · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [← popM_eq_card_inter M (by change M ≤ 15; omega) S, h3, hup]⟩, h3⟩
            rw [heq_s]; exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2.2]
          · intro S hS; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨maskOf_lt M S, by rw [popM_eq_card_inter M (by change M ≤ 15; omega) S]; exact (Finset.mem_filter.mp hS).2.2⟩
      _ = ∑ u ∈ (range (2 ^ M)).filter (fun u => popM M u = p), Nat.choose (N - M) (r - p) * lane W32 x u := by
          refine Finset.sum_congr rfl fun u hu => by rw [Finset.sum_const, Nat.nsmul_eq_mul, hfibre u hu]
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun S hS => ?_
    exfalso; rcases (Finset.mem_filter.mp hS).2 with ⟨hSc, hpc⟩
    have hpart : (S.filter (fun j : Fin N => j.val < M)).card + (S.filter (fun j : Fin N => M ≤ j.val)).card = S.card := by
      have hdisj : Disjoint (S.filter (fun j : Fin N => j.val < M)) (S.filter (fun j : Fin N => M ≤ j.val)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hun : S.filter (fun j : Fin N => j.val < M) ∪ S.filter (fun j : Fin N => M ≤ j.val) = S := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hl : j.val < M; exact Or.inl ⟨h, hl⟩; exact Or.inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have hle : (S.filter (fun j : Fin N => M ≤ j.val)).card ≤ N - M := card_le_suffM M (by omega) S
    exact hcond ⟨by omega, by omega⟩

private lemma dominatedBy32_sound (v : Nat) (ps : List (List Nat))
    (hv_lt : v < 2 ^ (W32 * 8))
    (hv : ∀ i < 8, lane W32 v i < 2 ^ (W32 - 1))
    (hps : ∀ p ∈ ps, p.length ≤ 8 ∧ ∀ x ∈ p, x < 2 ^ (W32 - 1))
    (h : dominatedBy32 v (ps.map packVec8) = true) :
    ∃ p ∈ ps, ∀ i < 8, lane W32 v i ≤ p.getD i 0 := by
  simp only [dominatedBy32, List.any_eq_true, List.mem_map] at h
  rcases h with ⟨u, ⟨p, hp, rfl⟩, hle⟩
  refine ⟨p, hp, fun i hi => ?_⟩
  rcases hps p hp with ⟨hlen_p, hp_b⟩
  have hp_lt : ∀ x ∈ p, x < 2 ^ W32 := fun x hx => lt_trans (hp_b x hx) (by decide)
  have hu_lane : ∀ j < 8, lane W32 (packVec8 p) j < 2 ^ (W32 - 1) := fun j _ => by
    rw [packVec8_lane p hp_lt j]
    by_cases hlen : j < p.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; exact hp_b _ (List.getElem_mem hlen)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
  have hu_lt : packVec8 p < 2 ^ (W32 * 8) := by
    rw [lt_pow_iff_lane_zero hW32]; intro j hj
    rw [packVec8_lane p hp_lt j, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hv_g : v &&& mkGuard W32 8 = 0 := (and_mkGuard_eq_zero_iff hW32).mpr hv
  have hu_g : packVec8 p &&& mkGuard W32 8 = 0 := (and_mkGuard_eq_zero_iff hW32).mpr hu_lane
  have hle_eq : packedLe v (packVec8 p) (mkGuard W32 8) = packedLe8_32 v (packVec8 p) := rfl
  have hres := (packedLe_eq_true_iff hW32 hv_lt hu_lt hv_g hu_g).mp (hle_eq.trans hle) i hi
  rwa [packVec8_lane p hp_lt i] at hres



private lemma rowStep_rev (first : Bool) (b : Fin N) (f : Finset (Fin N) → Nat) (S : Finset (Fin N)) :
    rowStep first (revFin b) (fun T => f (T.image revFin)) (S.image revFin) = rowStep first b f S := by
  have hmem_img : ∀ (T : Finset (Fin N)) (j : Fin N), revFin j ∈ T.image revFin ↔ j ∈ T := by
    intro T j; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ => revFin.injective heq ▸ hx, fun h => ⟨j, h, rfl⟩⟩
  have hinv_img : ∀ T : Finset (Fin N), (T.image revFin).image revFin = T := fun T => by
    ext j; have := hmem_img (T.image revFin) (revFin j); rw [revFin_invol] at this; rw [this, hmem_img]
  have hrc_rev : ∀ C : Finset (Fin N), C ∈ rowChoices b ↔ C.image revFin ∈ rowChoices (revFin b) := by
    intro C
    have hlt_rev : ∀ a c : Fin N, revFin a < revFin c ↔ c < a := fun a c => by
      have ha : a.val < 15 := a.isLt; have hc : c.val < 15 := c.isLt
      change (revFin a).val < (revFin c).val ↔ c.val < a.val
      rw [revFin_val, revFin_val]; change 14 - a.val < 14 - c.val ↔ c.val < a.val; omega
    have hltL : ∀ a c : Fin N, revFin a < c ↔ revFin c < a := fun a c => by
      simpa [revFin_invol] using hlt_rev a (revFin c)
    have hltR : ∀ a c : Fin N, a < revFin c ↔ c < revFin a := fun a c => by
      simpa [revFin_invol] using hlt_rev (revFin a) c
    have hmeets_rev : ∀ (c : Fin N) (p : Fin N → Prop),
        meetsWords (revFin c) (fun i => p (revFin i)) ↔ meetsWords c p := by
      intro c p; unfold meetsWords
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
        · rintro ⟨i₀, hi₀⟩
          rcases h2 ⟨revFin i₀, (hlt_rev _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
          refine ⟨revFin i, ⟨(hltL _ _).mp hi, hp⟩, ?_⟩
          rintro x ⟨hx, hxp⟩
          have := hiu (revFin x) ⟨(hlt_rev _ _).mpr hx, by simpa [revFin_invol] using hxp⟩
          simpa [revFin_invol] using congrArg revFin this
        · rintro ⟨i₀, hi₀⟩
          rcases h1 ⟨revFin i₀, (hlt_rev _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
          refine ⟨revFin i, ⟨(hltR _ _).mp hi, hp⟩, ?_⟩
          rintro x ⟨hx, hxp⟩
          have := hiu (revFin x) ⟨(hlt_rev _ _).mpr hx, by simpa [revFin_invol] using hxp⟩
          simpa [revFin_invol] using congrArg revFin this
      · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
        · rintro ⟨i₀, hi₀⟩
          rcases h2 ⟨revFin i₀, (hltR _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
          refine ⟨revFin i,
            ⟨(hlt_rev _ _).mpr (by simpa [revFin_invol] using hi), by simpa [revFin_invol] using hp⟩, ?_⟩
          rintro x ⟨hx, hxp⟩
          have := hiu (revFin x) ⟨(hltR _ _).mpr hx, hxp⟩
          simpa [revFin_invol] using congrArg revFin this
        · rintro ⟨i₀, hi₀⟩
          rcases h1 ⟨revFin i₀, (hltL _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
          refine ⟨revFin i,
            ⟨(hlt_rev _ _).mpr (by simpa [revFin_invol] using hi), by simpa [revFin_invol] using hp⟩, ?_⟩
          rintro x ⟨hx, hxp⟩
          have := hiu (revFin x) ⟨(hltL _ _).mpr hx, hxp⟩
          simpa [revFin_invol] using congrArg revFin this
    have hmb : ∀ b0 : Fin N, ∀ D : Finset (Fin N), D ∈ rowChoices b0 ↔ b0 ∉ D ∧ meetsWords b0 (fun j => j ∈ D) := by
      intro b0 D
      have hrc : D ∈ rowChoices b0 ↔ b0 ∉ D ∧
          ((∃ j : Fin N, j < b0) → ∃! j : Fin N, j < b0 ∧ j ∈ D) ∧
          ((∃ j : Fin N, b0 < j) → ∃! j : Fin N, b0 < j ∧ j ∈ D) := by
        constructor
        · intro hC; unfold rowChoices at hC
          rcases Finset.mem_image.mp hC with ⟨⟨L, R⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨hL, hR⟩
          have hL' : (b0.val = 0 → L = ∅) ∧ (b0.val ≠ 0 → ∃ l < b0, L = {l}) := by
            by_cases h0 : b0.val = 0
            · simp [h0] at hL; exact ⟨fun _ => hL, fun h => (h h0).elim⟩
            · simp [h0] at hL; rcases hL with ⟨l, hl, rfl⟩; exact ⟨fun h => (h0 h).elim, fun _ => ⟨l, hl, rfl⟩⟩
          have hR' : (b0.val + 1 = N → R = ∅) ∧ (b0.val + 1 ≠ N → ∃ r, b0 < r ∧ R = {r}) := by
            by_cases h1 : b0.val + 1 = N
            · simp [h1] at hR; exact ⟨fun _ => hR, fun h => (h h1).elim⟩
            · simp [h1] at hR; rcases hR with ⟨r, hr, rfl⟩; exact ⟨fun h => (h1 h).elim, fun _ => ⟨r, hr, rfl⟩⟩
          refine ⟨?_, ?_, ?_⟩
          · intro hb; rcases Finset.mem_union.mp hb with h | h
            · by_cases h0 : b0.val = 0
              · simp [hL'.1 h0] at h
              · rcases hL'.2 h0 with ⟨l, hl, rfl⟩; simp at h; subst h; exact lt_irrefl _ hl
            · by_cases h1 : b0.val + 1 = N
              · simp [hR'.1 h1] at h
              · rcases hR'.2 h1 with ⟨r, hr, rfl⟩; simp at h; subst h; exact lt_irrefl _ hr
          · rintro ⟨j0, hj0⟩
            have h0 : b0.val ≠ 0 := by intro h; have : j0.val < b0.val := hj0; omega
            rcases hL'.2 h0 with ⟨l, hl, rfl⟩
            refine ⟨l, ⟨hl, by simp⟩, fun x ⟨hx, hm⟩ => ?_⟩
            rcases Finset.mem_union.mp hm with h | h
            · simpa using h
            · by_cases h1 : b0.val + 1 = N
              · simp [hR'.1 h1] at h
              · rcases hR'.2 h1 with ⟨r, hr, rfl⟩; simp at h; subst h; exact (lt_asymm hx hr).elim
          · rintro ⟨j0, hj0⟩
            have h1 : b0.val + 1 ≠ N := by intro h; have : b0.val < j0.val := hj0; have := j0.isLt; omega
            rcases hR'.2 h1 with ⟨r, hr, rfl⟩
            refine ⟨r, ⟨hr, by simp⟩, fun x ⟨hx, hm⟩ => ?_⟩
            rcases Finset.mem_union.mp hm with h | h
            · by_cases h0 : b0.val = 0
              · simp [hL'.1 h0] at h
              · rcases hL'.2 h0 with ⟨l, hl, rfl⟩; simp at h; subst h; exact (lt_asymm hl hx).elim
            · simpa using h
        · rintro ⟨hbD, hL, hR⟩; unfold rowChoices
          have hL' : ∃ L, L ∈ (if b0.val = 0 then ({∅} : Finset (Finset (Fin N)))
              else (Finset.univ.filter (fun j : Fin N => j < b0)).image (fun j => ({j} : Finset (Fin N)))) ∧
              ∀ j, j ∈ L ↔ j < b0 ∧ j ∈ D := by
            by_cases h0 : b0.val = 0
            · exact ⟨∅, by simp [h0], fun j => ⟨fun h => by simp at h, fun ⟨hj, _⟩ => by exfalso; have : j.val < b0.val := hj; omega⟩⟩
            · rcases hL ⟨⟨0, by decide⟩, show 0 < b0.val by omega⟩ with ⟨l, ⟨hlb, hlD⟩, hlu⟩
              exact ⟨{l}, by simp [h0, hlb], fun j => by
                simp only [Finset.mem_singleton]
                exact ⟨fun h => by subst h; exact ⟨hlb, hlD⟩, fun h => hlu j h⟩⟩
          have hR' : ∃ R, R ∈ (if b0.val + 1 = N then ({∅} : Finset (Finset (Fin N)))
              else (Finset.univ.filter (fun j : Fin N => b0 < j)).image (fun j => ({j} : Finset (Fin N)))) ∧
              ∀ j, j ∈ R ↔ b0 < j ∧ j ∈ D := by
            by_cases h1 : b0.val + 1 = N
            · exact ⟨∅, by simp [h1], fun j => ⟨fun h => by simp at h, fun ⟨hj, _⟩ => by exfalso; have : b0.val < j.val := hj; have := j.isLt; omega⟩⟩
            · rcases hR ⟨⟨b0.val + 1, by have h1' : b0.val + 1 ≠ 15 := h1; have hlt' : b0.val < 15 := b0.isLt; omega⟩, show b0.val < b0.val + 1 by omega⟩ with ⟨r, ⟨hbr, hrD⟩, hru⟩
              exact ⟨{r}, by simp [h1, hbr], fun j => by
                simp only [Finset.mem_singleton]
                exact ⟨fun h => by subst h; exact ⟨hbr, hrD⟩, fun h => hru j h⟩⟩
          rcases hL' with ⟨L, hLm, hLi⟩; rcases hR' with ⟨R, hRm, hRi⟩
          refine Finset.mem_image.mpr ⟨(L, R), Finset.mem_product.mpr ⟨hLm, hRm⟩, ?_⟩
          ext j; simp only [Finset.mem_union, hLi, hRi]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro hj; rcases lt_trichotomy j b0 with h | rfl | h
            · exact Or.inl ⟨h, hj⟩
            · exact (hbD hj).elim
            · exact Or.inr ⟨h, hj⟩
      exact hrc
    rw [hmb b C, hmb (revFin b) (C.image revFin)]
    have h1 : revFin b ∉ C.image revFin ↔ b ∉ C := by rw [hmem_img]
    have h2 : meetsWords (revFin b) (fun i => i ∈ C.image revFin) ↔ meetsWords b (fun i => i ∈ C) := by
      have : (fun i => i ∈ C.image revFin) = (fun i => revFin i ∈ C) := by
        funext i; apply propext
        rw [show i = revFin (revFin i) from (revFin_invol i).symm, hmem_img, revFin_invol]
      rw [this]; exact hmeets_rev b (fun i => i ∈ C)
    exact (and_congr h1 h2).symm
  unfold rowStep
  by_cases hbS : b ∈ S
  · simp [hbS, hmem_img]
  · simp only [hbS, hmem_img, ite_false]
    refine Finset.sum_bij (fun C _ => C.image revFin) ?_ ?_ ?_ ?_
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCrc, hCsub⟩
      exact Finset.mem_filter.mpr ⟨(hrc_rev (C.image revFin)).mpr (by rwa [hinv_img]),
        by rw [← hinv_img S]; exact Finset.image_subset_image hCsub⟩
    · intro C1 _ C2 _ heq; have := congrArg (fun T => T.image revFin) heq; simpa [hinv_img] using this
    · intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDrc, hDsub⟩
      exact ⟨D.image revFin, Finset.mem_filter.mpr ⟨(hrc_rev D).mp hDrc, Finset.image_subset_image hDsub⟩, hinv_img D⟩
    · intro C _
      congr 1; ext j
      have hmem_inv : ∀ T : Finset (Fin N), j ∈ T.image revFin ↔ revFin j ∈ T := fun T => by
        have := hmem_img T (revFin j); rwa [revFin_invol] at this
      cases first
      · simp only [Bool.false_eq_true, ite_false, Finset.mem_sdiff, Finset.mem_insert, hmem_inv, hmem_img, revFin_invol]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨Or.inl (revFin.injective h1), h2⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨Or.inl (by rw [h1]), h2⟩
          · exact ⟨Or.inr h1, h2⟩
      · simp only [ite_true, Finset.mem_sdiff, hmem_inv, hmem_img, revFin_invol]

private lemma scanGo_rev (first : Bool) (bs : List (Fin N)) (f : Finset (Fin N) → Nat) (S : Finset (Fin N)) :
    scanGo first (bs.map revFin) (fun T => f (T.image revFin)) (S.image revFin) = scanGo first bs f S := by
  induction bs generalizing first f with
  | nil =>
    unfold scanGo
    change f ((S.image revFin).image revFin) = f S
    congr 1; ext j; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => by rw [revFin_invol] at h; exact h ▸ hx,
           fun h => ⟨revFin j, ⟨j, h, rfl⟩, revFin_invol j⟩⟩
  | cons b rest ih =>
    simp only [List.map_cons, scanGo]
    have hfun : rowStep first (revFin b) (fun T => f (T.image revFin)) =
        (fun T => rowStep first b f (T.image revFin)) := by
      funext T
      have hinv : (T.image revFin).image revFin = T := by
        ext j; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => by rw [revFin_invol] at h; exact h ▸ hx,
               fun h => ⟨revFin j, ⟨j, h, rfl⟩, revFin_invol j⟩⟩
      simpa [hinv] using rowStep_rev first b f (T.image revFin)
    rw [hfun]
    exact ih false (rowStep first b f)

private lemma scanTop_rev (bs : List (Fin N)) (S : Finset (Fin N)) :
    scanTop (bs.map revFin) (S.image revFin) = scanTop bs S := by
  unfold scanTop
  have hinit : (fun T : Finset (Fin N) => if T.image revFin = ∅ then 1 else 0) =
      (fun T : Finset (Fin N) => if T = ∅ then 1 else 0) := by
    funext T; simp [Finset.image_eq_empty]
  have := scanGo_rev true bs (fun T => if T = ∅ then 1 else 0) S
  rwa [hinit] at this

-- Exact active-set cardinality after `k` steps of `stepS7` when `0 ∈ bs`!
private lemma checkLoopS7_sound (M H off : Nat) (tb : S7Tables M) (allO hi : Nat) (ps : List Nat)
    (recFn : Nat → Bool → Nat → Nat → Bool) (usedMask : Nat) (first : Bool) (rPrev x b r : Nat)
    (h : checkLoopS7 M H off tb allO hi ps recFn usedMask first rPrev x b r = true) :
    ∀ c, b ≤ c → c < b + r → ((usedMask >>> c) &&& 1) = 0 →
      recFn (usedMask ||| (1 <<< c)) false
        (if first then (if c == 0 then 1 else 2) else rPrev + (if c == 0 then 0 else 1))
        (stepS7 M H tb c first rPrev x) = true := by
  induction r generalizing b with
  | zero => intro c h1 h2; omega
  | succ r ih =>
    unfold checkLoopS7 at h; rw [Bool.and_eq_true] at h
    intro c h1 h2 hbit
    by_cases hcb : c = b
    · subst hcb; have h1 := h.1; rw [if_pos (beq_iff_eq.mpr hbit)] at h1; exact h1
    · exact ih (b + 1) h.2 c (by omega) (by omega) hbit

private lemma checkAllS7_sound (M H off : Nat) (hM : M ≤ 8) (hH : H = N - M) (hH_le : H ≤ 8)
    (ps : List (List Nat)) (hps : ∀ p ∈ ps, p.length ≤ 8 ∧ ∀ v ∈ p, v < 2 ^ (W32 - 1))
    (rem : Nat) :
    ∀ (usedMask : Nat) (first : Bool) (rPrev x : Nat) (f : Finset (Fin N) → Nat),
      SymState M rPrev f x →
      (first = true → x = 1) →
      (first = true → rPrev = 0) →
      (first = false → 1 ≤ rPrev) →
      checkAllS7 M H off (mkS7Tables M) (allOnes32 (2 ^ M)) (hi22M (2 ^ M)) (ps.map packVec8)
        rem usedMask first rPrev x = true →
      ∀ (bs : List (Fin N)), bs.length = rem → bs.Nodup →
        (∀ c ∈ bs, c.val < M ∧ ((usedMask >>> c.val) &&& 1) = 0) →
        ∃ p rF xF, p ∈ ps ∧
          SymState M rF (scanGo first bs f) xF ∧
          (rF = rPrev + bs.countP (fun c => c.val != 0) + (if first && !bs.isEmpty then 1 else 0)) ∧
          (∀ u < 2 ^ M, lane W32 xF u < 2 ^ 22) ∧
          ∀ i < 8, compress32 (mkS7Tables M).popM (allOnes32 (2 ^ M)) (2 ^ M) (i + off) xF ≤ p.getD i 0 := by
  induction rem with
  | zero =>
    intro usedMask first rPrev x f hSym _ _ _ hchk bs hlen _ _
    cases bs with
    | cons _ _ => simp at hlen
    | nil =>
      unfold checkAllS7 at hchk; rw [Bool.and_eq_true] at hchk
      have hxb := (hi22M_zero_iff x (2 ^ M) hSym.1).mp hchk.1
      set v := vecS7 M off (mkS7Tables M) (allOnes32 (2 ^ M)) x
      have hv_lane : ∀ i, lane W32 v i =
          if i < 8 then compress32 (mkS7Tables M).popM (allOnes32 (2 ^ M)) (2 ^ M) (i + off) x else 0 :=
        fun i => by simpa [v, Nat.shiftLeft_eq] using vecS7_lane M off (mkS7Tables M) (allOnes32 (2 ^ M)) x i
      have hv_lt22 : ∀ i < 8, lane W32 v i < 2 ^ (W32 - 1) := by
        intro i hi; rw [hv_lane i, if_pos hi, sum_filter_eq_compress32 M (i + off) x hM hSym.1 hxb]
        split_ifs
        · calc (range (2 ^ M)).sum _
              ≤ (range (2 ^ M)).sum (fun _ => 2 ^ 22) := Finset.sum_le_sum fun u hu => by
                split_ifs
                · exact le_of_lt (hxb u (Finset.mem_range.mp hu))
                · exact Nat.zero_le _
            _ = 2 ^ M * 2 ^ 22 := by simp
            _ ≤ 2 ^ 8 * 2 ^ 22 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hM)
            _ < 2 ^ (W32 - 1) := by decide
        · decide
      have hv_lt : v < 2 ^ (W32 * 8) := by
        rw [lt_pow_iff_lane_zero hW32]; intro i hi; rw [hv_lane i, if_neg (by omega)]
      rcases dominatedBy32_sound v ps hv_lt hv_lt22 hps hchk.2 with ⟨p, hp, hle⟩
      exact ⟨p, rPrev, x, hp, hSym, by simp, hxb, fun i hi => by have := hle i hi; rwa [hv_lane i, if_pos hi] at this⟩
  | succ rem ih =>
    intro usedMask first rPrev x f hSym hfx hr0 hr1 hchk bs hlen hnd hmem
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.nodup_cons.mp hnd with ⟨hb_not, hrest_nd⟩
      obtain ⟨hbM, hb0⟩ := hmem b (by simp)
      unfold checkAllS7 at hchk
      by_cases hhi : (x &&& hi22M (2 ^ M) != 0) = true
      · rw [if_pos hhi] at hchk; cases hchk
      · rw [if_neg hhi] at hchk
        have hhi_eq : (x &&& hi22M (2 ^ M) == 0) = true := by revert hhi; simp [bne_iff_ne, beq_iff_eq]
        have hxb := (hi22M_zero_iff x (2 ^ M) hSym.1).mp hhi_eq
        have hrec := checkLoopS7_sound M H off (mkS7Tables M) (allOnes32 (2 ^ M)) (hi22M (2 ^ M))
          (ps.map packVec8) _ usedMask first rPrev x 0 M hchk b.val (Nat.zero_le _) (by omega) hb0
        have hrL : first = false → 1 ≤ (if b.val == 0 then rPrev else rPrev + 1) := fun hf => by
          have := hr1 hf; split_ifs <;> omega
        have hSym' := stepS7_preserves_SymState M H hM hH hH_le b hbM first rPrev x f hSym hfx hr0 hxb hrL
        set rNext := if first then (if b.val == 0 then 1 else 2) else rPrev + (if b.val == 0 then 0 else 1)
        have hrNext_pos : 1 ≤ rNext := by
          cases first
          · have := hr1 rfl; simp only [rNext, Bool.false_eq_true, ite_false]; split_ifs <;> omega
          · simp only [rNext, ite_true]; split_ifs <;> omega
        have hrest_mem : ∀ c ∈ rest, c.val < M ∧ (((usedMask ||| (1 <<< b.val)) >>> c.val) &&& 1) = 0 := by
          intro c hc
          obtain ⟨hcM, hc0⟩ := hmem c (by simp [hc])
          refine ⟨hcM, ?_⟩
          have hne : c.val ≠ b.val := fun h => hb_not ((Fin.ext h) ▸ hc)
          have htb : (usedMask ||| (1 <<< b.val)).testBit c.val = false := by
            rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            simp only [show b.val ≠ c.val from Ne.symm hne, decide_false, Bool.or_false]
            rw [Nat.testBit, Nat.and_comm 1 _, hc0]; rfl
          rw [Nat.testBit, Nat.and_comm 1 _] at htb
          simpa [bne_eq_false_iff_eq] using htb
        rcases ih (usedMask ||| (1 <<< b.val)) false rNext _ (rowStep first b f) hSym'
          (fun h => by cases h) (fun h => by cases h) (fun _ => hrNext_pos) hrec rest hlen hrest_nd hrest_mem
          with ⟨p, rF, xF, hp, hSF, hrF, hxbF, hleF⟩
        have hrF_eq : rF = rPrev + (b :: rest).countP (fun c => c.val != 0) + (if first && !(b :: rest).isEmpty then 1 else 0) := by
          rw [hrF]; simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, List.countP_cons]
          cases first
          · simp only [rNext, Bool.false_eq_true, ite_false]
            by_cases hb : b.val = 0 <;> simp [hb] <;> omega
          · have h0 := hr0 rfl; simp only [rNext, ite_true, h0]
            by_cases hb : b.val = 0 <;> simp [hb] <;> omega
        exact ⟨p, rF, xF, hp, hSF, hrF_eq, hxbF, hleF⟩

private lemma checkBotLoop_sound (b0 b1Lo r : Nat) (ps : List (List Nat))
    (h : checkBotLoop b0 (mkS7Tables 8) (allOnes32 256) (hi22M 256) (ps.map packVec8)
      (if b0 == 0 then 1 else 2) (stepS7 8 7 (mkS7Tables 8) b0 true 0 1) b1Lo r = true) :
    ∀ b1, b1Lo ≤ b1 → b1 < b1Lo + r → b1 ≠ b0 →
      checkAllS7 8 7 1 (mkS7Tables 8) (allOnes32 256) (hi22M 256) (ps.map packVec8) 6
        ((1 <<< b0) ||| (1 <<< b1)) false
        ((if b0 == 0 then 1 else 2) + (if b1 == 0 then 0 else 1))
        (stepS7 8 7 (mkS7Tables 8) b1 false (if b0 == 0 then 1 else 2) (stepS7 8 7 (mkS7Tables 8) b0 true 0 1)) = true := by
  induction r generalizing b1Lo with
  | zero => intro b1 h1 h2; omega
  | succ r ih =>
    unfold checkBotLoop at h; rw [Bool.and_eq_true] at h
    intro b1 h1 h2 hne
    by_cases heq : b1 = b1Lo
    · subst heq; simpa [bne_iff_ne, hne] using h.1
    · exact ih (b1Lo + 1) h.2 b1 (by omega) (by omega) hne

private lemma checkBotSubS7_sound (b0 b1Lo b1Hi : Nat) (hb0 : b0 < 8)
    (ps : List (List Nat)) (hps : ∀ p ∈ ps, p.length ≤ 8 ∧ ∀ v ∈ p, v < 2 ^ (W32 - 1))
    (hchk : checkBotSubS7 b0 b1Lo b1Hi ps = true)
    (bs : List (Fin N)) (hlen : bs.length = 8) (hnd : bs.Nodup)
    (hmem : ∀ c ∈ bs, c.val < 8)
    (h0 : (bs.getD 0 ⟨0, by decide⟩).val = b0)
    (h1lo : b1Lo ≤ (bs.getD 1 ⟨0, by decide⟩).val)
    (h1hi : (bs.getD 1 ⟨0, by decide⟩).val < b1Hi) :
    ∃ p rF xF, p ∈ ps ∧
      SymState 8 rF (scanTop bs) xF ∧
      rF = bs.countP (fun c => c.val != 0) + 1 ∧
      (∀ u < 2 ^ 8, lane W32 xF u < 2 ^ 22) ∧
      ∀ i < 8, compress32 (mkS7Tables 8).popM (allOnes32 256) 256 (i + 1) xF ≤ p.getD i 0 := by
  cases bs with
  | nil => simp at hlen
  | cons c0 bs1 =>
    cases bs1 with
    | nil => simp at hlen
    | cons c1 rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.getD_cons_zero] at h0
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h1lo h1hi
      subst h0
      rcases List.nodup_cons.mp hnd with ⟨hc0_not, hnd1⟩
      rcases List.nodup_cons.mp hnd1 with ⟨hc1_not, hrest_nd⟩
      have hne : c1.val ≠ c0.val := fun h => hc0_not (by have : c0 = c1 := Fin.ext h.symm; simp [this])
      unfold checkBotSubS7 at hchk; rw [Bool.and_eq_true] at hchk
      have h2chk := checkBotLoop_sound c0.val b1Lo (b1Hi - b1Lo) ps hchk.2 c1.val h1lo (by omega) hne
      have hSym0 : SymState 8 0 (fun S => if S = ∅ then 1 else 0) 1 := by
        refine ⟨Nat.one_lt_pow (by decide) (by decide), fun S => ?_⟩
        by_cases hS : S = ∅
        · subst hS; simp only [Finset.card_empty, ite_true, maskOf, Finset.notMem_empty, dite_eq_ite, ite_false, Finset.sum_const_zero, lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; decide
        · simp [hS, show S.card ≠ 0 from fun h => hS (Finset.card_eq_zero.mp h)]
      have hxb0 : ∀ u < 2 ^ 8, lane W32 1 u < 2 ^ 22 := fun u _ => by
        by_cases hu : u = 0
        · subst hu; rw [lane_eq_div_mod]; decide
        · rw [(lt_pow_iff_lane_zero (n := 1) hW32).mp (Nat.one_lt_pow (by decide) (by decide) : 1 < 2 ^ (W32 * 1)) u (by omega)]; decide
      have hSym1 := stepS7_preserves_SymState 8 7 le_rfl rfl (by decide) c0 hb0 true 0 1 _ hSym0 (fun _ => rfl) (fun _ => rfl) hxb0 (fun h => by cases h)
      have hxb1 : ∀ u < 2 ^ 8, lane W32 (stepS7 8 7 (mkS7Tables 8) c0.val true 0 1) u < 2 ^ 22 := (hi22M_zero_iff _ (2 ^ 8) hSym1.1).mp hchk.1
      set r1 := if c0.val == 0 then 1 else 2
      have hr1_pos : 1 ≤ r1 := by dsimp [r1]; split_ifs <;> omega
      have hSym2 := stepS7_preserves_SymState 8 7 le_rfl rfl (by decide) c1 (hmem c1 (by simp)) false r1 _ _ hSym1
        (fun h => by cases h) (fun h => by cases h) hxb1 (fun _ => by split_ifs <;> omega)
      set r2 := r1 + (if c1.val == 0 then 0 else 1)
      have hr2_pos : 1 ≤ r2 := by dsimp [r2]; omega
      have hrest_mem : ∀ c ∈ rest, c.val < 8 ∧ ((((1 <<< c0.val) ||| (1 <<< c1.val)) >>> c.val) &&& 1) = 0 := by
        intro c hc
        have hnc0 : c.val ≠ c0.val := fun h => hc0_not (List.mem_cons_of_mem _ ((Fin.ext h : c = c0) ▸ hc))
        have hnc1 : c.val ≠ c1.val := fun h => hc1_not (by rw [← Fin.ext h]; exact hc)
        refine ⟨hmem c (by simp [hc]), ?_⟩
        have htb : ((1 <<< c0.val) ||| (1 <<< c1.val)).testBit c.val = false := by
          rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, Nat.testBit_two_pow]
          simp [Ne.symm hnc0, Ne.symm hnc1]
        rw [Nat.testBit, Nat.and_comm 1 _] at htb
        simpa [bne_eq_false_iff_eq] using htb
      rcases checkAllS7_sound 8 7 1 le_rfl rfl (by decide) ps hps 6
        ((1 <<< c0.val) ||| (1 <<< c1.val)) false r2 _ _ hSym2 (fun h => by cases h) (fun h => by cases h) (fun _ => hr2_pos)
        (show checkAllS7 8 7 1 (mkS7Tables 8) (allOnes32 (2 ^ 8)) (hi22M (2 ^ 8)) (ps.map packVec8) 6 ((1 <<< c0.val) ||| (1 <<< c1.val)) false r2 _ = true from h2chk) rest hlen hrest_nd hrest_mem
        with ⟨p, rF, xF, hp, hSF, hrF, hxbF, hleF⟩
      refine ⟨p, rF, xF, hp, hSF, ?_, hxbF, hleF⟩
      rw [hrF]; simp only [Bool.false_and, ite_false, List.countP_cons, Nat.add_zero]
      by_cases h0z : c0.val = 0 <;> by_cases h1z : c1.val = 0 <;> simp [r2, r1, h0z, h1z] <;> omega

private lemma checkTopSubS7_sound (b0 : Nat) (hb0 : b0 < 7)
    (ps : List (List Nat)) (hps : ∀ p ∈ ps, p.length ≤ 8 ∧ ∀ v ∈ p, v < 2 ^ (W32 - 1))
    (hchk : checkTopSubS7 b0 ps = true)
    (bs : List (Fin N)) (hlen : bs.length = 7) (hnd : bs.Nodup)
    (hmem : ∀ c ∈ bs, c.val < 7) (h0 : (bs.getD 0 ⟨0, by decide⟩).val = b0) :
    ∃ u rF xF, u ∈ ps ∧
      SymState 7 rF (scanTop bs) xF ∧
      rF = bs.countP (fun c => c.val != 0) + 1 ∧
      (∀ z < 2 ^ 7, lane W32 xF z < 2 ^ 22) ∧
      ∀ i < 8, compress32 (mkS7Tables 7).popM (allOnes32 128) 128 i xF ≤ u.getD i 0 := by
  unfold checkTopSubS7 at hchk
  simp only [Bool.and_eq_true] at hchk
  cases bs with
  | nil => simp at hlen
  | cons c0 rest =>
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.getD_cons_zero] at h0
    have hc0 : c0.val = b0 := h0
    have hnd_cons := List.nodup_cons.mp hnd
    have hSym0 : SymState 7 0 (fun S => if S = ∅ then 1 else 0) 1 := by
      refine ⟨Nat.one_lt_pow (by decide) (by decide), fun S => ?_⟩
      by_cases hS : S = ∅
      · subst hS; simp only [Finset.card_empty, ite_true, maskOf, Finset.notMem_empty, dite_eq_ite, ite_false, lane_eq_div_mod, Nat.pow_zero, Nat.div_one]; decide
      · simp [hS, show S.card ≠ 0 from fun h => hS (Finset.card_eq_zero.mp h)]
    have hxb0 : ∀ z < 2 ^ 7, lane W32 1 z < 2 ^ 22 := fun z _ => by
      by_cases hz : z = 0
      · subst hz; rw [lane_eq_div_mod]; decide
      · rw [(lt_pow_iff_lane_zero (n := 1) hW32).mp (Nat.one_lt_pow (by decide) (by decide) : 1 < 2 ^ (W32 * 1)) z (by omega)]; decide
    have hSym1 : SymState 7 (if b0 == 0 then 1 else 2) (rowStep true c0 (fun S => if S = ∅ then 1 else 0)) (stepS7 7 8 (mkS7Tables 7) b0 true 0 1) := by
      rw [← hc0]
      have h := stepS7_preserves_SymState 7 8 (by decide) (by decide) (by decide) c0 (by omega) true 0 1 _ hSym0 (fun _ => rfl) (fun _ => rfl) hxb0 (fun h => by cases h)
      simpa [hc0] using h
    have hxb1 : ∀ z < 2 ^ 7, lane W32 (stepS7 7 8 (mkS7Tables 7) b0 true 0 1) z < 2 ^ 22 :=
      (hi22M_zero_iff _ (2 ^ 7) hSym1.1).mp hchk.1
    set r1 := if b0 == 0 then 1 else 2
    have hr1 : 1 ≤ r1 := by dsimp [r1]; split_ifs <;> omega
    have hrest_mem : ∀ c ∈ rest, c.val < 7 ∧ ((1 <<< b0) >>> c.val &&& 1) = 0 := by
      intro c hc
      have hne : c.val ≠ b0 := fun h => hnd_cons.1 (by rwa [show c0 = c from Fin.ext (by omega)])
      refine ⟨hmem c (by simp [hc]), ?_⟩
      have htb : (1 <<< b0).testBit c.val = false := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        simp [Ne.symm hne]
      rw [Nat.testBit, Nat.and_comm 1 _] at htb
      simpa [bne_eq_false_iff_eq] using htb
    rcases checkAllS7_sound 7 8 0 (by decide) (by decide) (by decide) ps hps 6 (1 <<< b0) false r1 _ _ hSym1
      (fun h => by cases h) (fun h => by cases h) (fun _ => hr1) hchk.2 rest hlen hnd_cons.2 hrest_mem
      with ⟨p, rF, xF, hp, hSF, hrF, hxbF, hleF⟩
    refine ⟨p, rF, xF, hp, hSF, ?_, hxbF, ?_⟩
    · rw [hrF]; simp only [Bool.false_and, ite_false, List.countP_cons, Nat.add_zero]
      by_cases h0z : b0 = 0
      · simp [r1, hc0, h0z]; omega
      · simp [r1, hc0, h0z]; omega
    · intro i hi; simpa using hleF i hi

private lemma s7_split_sum_gen {α : Type*} [Fintype α] [DecidableEq α]
    (lo hi : Finset α) (hd_lh : Disjoint lo hi) (hu_lh : lo ∪ hi = Finset.univ)
    (k : Nat) (f g : Finset α → Nat) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => S.card = k), f (S ∩ lo) * g (S ∩ hi) =
      ∑ m ∈ range (k + 1),
        (Finset.univ.filter (fun U : Finset α => U ⊆ lo ∧ U.card = m)).sum f *
        (Finset.univ.filter (fun W : Finset α => W ⊆ hi ∧ W.card = k - m)).sum g := by
  let Sset := Finset.univ.filter (fun S : Finset α => S.card = k)
  let pairSet := fun m =>
    (Finset.univ.filter (fun U : Finset α => U ⊆ lo ∧ U.card = m)) ×ˢ
    (Finset.univ.filter (fun W : Finset α => W ⊆ hi ∧ W.card = k - m))
  have hdisj : Set.PairwiseDisjoint (range (k + 1) : Set Nat) pairSet := by
    intro m1 _ m2 _ hne
    refine Finset.disjoint_left.mpr fun p h1 h2 => hne ?_
    have c1 : p.1.card = m1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.2
    have c2 : p.1.card = m2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.2
    omega
  have hrhs : ∑ m ∈ range (k + 1),
      (Finset.univ.filter (fun U : Finset α => U ⊆ lo ∧ U.card = m)).sum f *
      (Finset.univ.filter (fun W : Finset α => W ⊆ hi ∧ W.card = k - m)).sum g =
      ∑ p ∈ (range (k + 1)).biUnion pairSet, f p.1 * g p.2 := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_bij (fun S _ => (S ∩ lo, S ∩ hi)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    have hSc : S.card = k := (Finset.mem_filter.mp hS).2
    have hd : Disjoint (S ∩ lo) (S ∩ hi) :=
      hd_lh.mono Finset.inter_subset_right Finset.inter_subset_right
    have hu : (S ∩ lo) ∪ (S ∩ hi) = S := by
      rw [← Finset.inter_union_distrib_left, hu_lh, Finset.inter_univ]
    have hpart : (S ∩ lo).card + (S ∩ hi).card = k := by
      rw [← Finset.card_union_of_disjoint hd, hu, hSc]
    refine Finset.mem_biUnion.mpr ⟨(S ∩ lo).card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, rfl⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, by dsimp only; omega⟩⟩
  · intro S1 _ S2 _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    have hu1 : (S1 ∩ lo) ∪ (S1 ∩ hi) = S1 := by
      rw [← Finset.inter_union_distrib_left, hu_lh, Finset.inter_univ]
    have hu2 : (S2 ∩ lo) ∪ (S2 ∩ hi) = S2 := by
      rw [← Finset.inter_union_distrib_left, hu_lh, Finset.inter_univ]
    rw [← hu1, ← hu2, h1, h2]
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hp'⟩
    rcases Finset.mem_product.mp hp' with ⟨hU, hW⟩
    rcases (Finset.mem_filter.mp hU).2 with ⟨hUsub, hUc⟩
    rcases (Finset.mem_filter.mp hW).2 with ⟨hWsub, hWc⟩
    have hmk : m < k + 1 := Finset.mem_range.mp hm
    have hd : Disjoint p.1 p.2 := hd_lh.mono hUsub hWsub
    refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_union_of_disjoint hd, hUc, hWc]; omega⟩, ?_⟩
    have h1 : (p.1 ∪ p.2) ∩ lo = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hUsub,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_lh.symm.mono_left hWsub), Finset.union_empty]
    have h2 : (p.1 ∪ p.2) ∩ hi = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hWsub,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_lh.mono_left hUsub), Finset.empty_union]
    exact Prod.ext h1 h2

private lemma s7_sum_T_eq (xT rT m : Nat) (fT : Finset (Fin N) → Nat) (hSymT : SymState 7 rT fT xT)
    (hxbT : ∀ u < 2 ^ 7, lane W32 xT u < 2 ^ 22) (hm8 : m < 8) :
    (Finset.univ.filter (fun U : Finset (Fin N) => U ⊆ Finset.univ.filter (fun j => j.val < 7) ∧ U.card = m)).sum (fun U => lane W32 xT (maskOf 7 U)) =
      compress32 (mkS7Tables 7).popM (allOnes32 128) 128 m xT := by
  have h128 : (128 : Nat) = 2 ^ 7 := rfl
  rw [h128, sum_filter_eq_compress32 7 m xT (by decide) hSymT.1 hxbT, if_pos (by omega), ← Finset.sum_filter]
  refine Finset.sum_bij (fun U _ => maskOf 7 U) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U hU; rcases (Finset.mem_filter.mp hU).2 with ⟨hUsub, hUc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (maskOf_lt 7 U), ?_⟩
    rw [popM_eq_card_inter 7 (by decide) U]
    have : U.filter (fun j : Fin N => j.val < 7) = U := by
      ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hj; exact (Finset.mem_filter.mp (hUsub hj)).2
    rw [this, hUc]
  · intro U1 hU1 U2 hU2 heq
    have h1 := (Finset.mem_filter.mp hU1).2.1; have h2 := (Finset.mem_filter.mp hU2).2.1
    ext j; by_cases hj : j.val < 7
    · have t1 : (maskOf 7 U1).testBit j.val = decide (j ∈ U1) := by rw [maskOf_testBit 7 (by decide) U1 j.val, dif_pos hj]
      have t2 : (maskOf 7 U2).testBit j.val = decide (j ∈ U2) := by rw [maskOf_testBit 7 (by decide) U2 j.val, dif_pos hj]
      rw [heq] at t1; rw [t1] at t2; simpa using t2
    · exact ⟨fun h => absurd hj (by have := (Finset.mem_filter.mp (h1 h)).2; omega),
             fun h => absurd hj (by have := (Finset.mem_filter.mp (h2 h)).2; omega)⟩
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hult, hup⟩
    have hult' := Finset.mem_range.mp hult
    let U : Finset (Fin N) := Finset.univ.filter (fun j => j.val < 7 ∧ u.testBit j.val = true)
    have hUm : maskOf 7 U = u := by
      apply Nat.eq_of_testBit_eq; intro k; rw [maskOf_testBit 7 (by decide) U k]
      by_cases hk : k < 7
      · simp [hk, U]
      · simp only [hk, dite_false]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hult' (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    have hUc : U.card = m := by
      have : U.filter (fun j : Fin N => j.val < 7) = U := by
        ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hj; exact (Finset.mem_filter.mp hj).2.1
      rw [← this, ← popM_eq_card_inter 7 (by decide) U, hUm, hup]
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩, hUc⟩, hUm⟩

private lemma s7_sum_B_bij (m : Nat) (hm8 : m < 8) (g : Nat → Nat) :
    (Finset.univ.filter (fun W : Finset (Fin N) => W ⊆ Finset.univ.filter (fun j => 7 ≤ j.val) ∧ W.card = 7 - m)).sum
        (fun W => g (maskOf 8 ((Finset.univ.filter (fun j => 7 ≤ j.val) \ W).image revFin))) =
      ((range (2 ^ 8)).filter (fun u => popM 8 u = m + 1)).sum g := by
  have hmem_img : ∀ (T : Finset (Fin N)) (j : Fin N), revFin j ∈ T.image revFin ↔ j ∈ T := by
    intro T j; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ => revFin.injective heq ▸ hx, fun h => ⟨j, h, rfl⟩⟩
  let hi : Finset (Fin N) := Finset.univ.filter (fun j => 7 ≤ j.val)
  have hhi_card : hi.card = 8 := card_suffM 7 (by decide)
  refine Finset.sum_bij (fun W _ => maskOf 8 ((hi \ W).image revFin)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro W hW; rcases (Finset.mem_filter.mp hW).2 with ⟨hWsub, hWc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (maskOf_lt 8 _), ?_⟩
    rw [popM_eq_card_inter 8 (by decide) _]
    have hfilt : ((hi \ W).image revFin).filter (fun j : Fin N => j.val < 8) = (hi \ W).image revFin := by
      ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hj
      rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2; rw [revFin_val]; omega
    rw [hfilt, Finset.card_image_of_injective _ revFin.injective, Finset.card_sdiff_of_subset hWsub, hhi_card, hWc]; omega
  · intro W1 hW1 W2 hW2 heq
    have h1 := (Finset.mem_filter.mp hW1).2.1; have h2 := (Finset.mem_filter.mp hW2).2.1
    ext j; by_cases hj : 7 ≤ j.val
    · have hrj : (revFin j).val < 8 := by rw [revFin_val]; omega
      have t1 : (maskOf 8 ((hi \ W1).image revFin)).testBit (revFin j).val = decide (revFin j ∈ (hi \ W1).image revFin) := by
        rw [maskOf_testBit 8 (by decide) _ (revFin j).val, dif_pos hrj]
      have t2 : (maskOf 8 ((hi \ W2).image revFin)).testBit (revFin j).val = decide (revFin j ∈ (hi \ W2).image revFin) := by
        rw [maskOf_testBit 8 (by decide) _ (revFin j).val, dif_pos hrj]
      rw [heq] at t1; rw [t1] at t2
      have hji : j ∈ hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      simp only [hmem_img, Finset.mem_sdiff, hji, true_and, decide_eq_decide] at t2
      exact not_iff_not.mp t2
    · exact ⟨fun h => absurd hj (by have := (Finset.mem_filter.mp (h1 h)).2; omega),
             fun h => absurd hj (by have := (Finset.mem_filter.mp (h2 h)).2; omega)⟩
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hult, hup⟩
    have hult' := Finset.mem_range.mp hult
    let U : Finset (Fin N) := Finset.univ.filter (fun j => j.val < 8 ∧ u.testBit j.val = true)
    let W : Finset (Fin N) := hi \ U.image revFin
    have hUm : maskOf 8 U = u := by
      apply Nat.eq_of_testBit_eq; intro k; rw [maskOf_testBit 8 (by decide) U k]
      by_cases hk : k < 8
      · simp [hk, U]
      · simp only [hk, dite_false]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hult' (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    have hUc : U.card = m + 1 := by
      have : U.filter (fun j : Fin N => j.val < 8) = U := by
        ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hj; exact (Finset.mem_filter.mp hj).2.1
      rw [← this, ← popM_eq_card_inter 8 (by decide) U, hUm, hup]
    have hUimg_sub : U.image revFin ⊆ hi := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hx).2.1; rw [revFin_val]; omega⟩
    have hWc : W.card = 7 - m := by
      rw [Finset.card_sdiff_of_subset hUimg_sub, hhi_card, Finset.card_image_of_injective _ revFin.injective, hUc]; omega
    have hWeq : (hi \ W).image revFin = U := by
      have : hi \ W = U.image revFin := by
        ext j; simp only [W, Finset.mem_sdiff]
        exact ⟨fun ⟨hj, h⟩ => Classical.byContradiction fun hn => h ⟨hj, hn⟩,
               fun h => ⟨hUimg_sub h, fun ⟨_, hn⟩ => hn h⟩⟩
      rw [this]; ext j
      simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => by rw [revFin_invol] at h; exact h ▸ hy,
             fun h => ⟨revFin j, ⟨j, h, rfl⟩, revFin_invol j⟩⟩
    exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_subset, hWc⟩, by rw [hWeq, hUm]⟩

private lemma s7_sum_B_eq (xB rB m : Nat) (fB : Finset (Fin N) → Nat) (hSymB : SymState 8 rB fB xB)
    (hxbB : ∀ u < 2 ^ 8, lane W32 xB u < 2 ^ 22) (hm8 : m < 8) :
    (Finset.univ.filter (fun W : Finset (Fin N) => W ⊆ Finset.univ.filter (fun j => 7 ≤ j.val) ∧ W.card = 7 - m)).sum
        (fun W => lane W32 xB (maskOf 8 ((Finset.univ.filter (fun j => 7 ≤ j.val) \ W).image revFin))) =
      compress32 (mkS7Tables 8).popM (allOnes32 256) 256 (m + 1) xB := by
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  rw [h256, sum_filter_eq_compress32 8 (m + 1) xB (by decide) hSymB.1 hxbB, if_pos (by omega), ← Finset.sum_filter]
  exact s7_sum_B_bij m hm8 (fun u => lane W32 xB u)

private lemma s7_dot_eq (w : Equiv.Perm (Fin N))
    (rT xT rB xB : Nat)
    (hSymT : SymState 7 rT (countPartial w 7) xT)
    (hxbT : ∀ u < 2 ^ 7, lane W32 xT u < 2 ^ 22)
    (hSymB : SymState 8 rB (fun S => countPartial (revFin.trans w) 8 (S.image revFin)) xB)
    (hxbB : ∀ u < 2 ^ 8, lane W32 xB u < 2 ^ 22)
    (hrT : rT = 7) (hrB : rB = 8) :
    rookCount w = (range 8).sum (fun m =>
      compress32 (mkS7Tables 7).popM (allOnes32 128) 128 m xT *
      compress32 (mkS7Tables 8).popM (allOnes32 256) 256 (m + 1) xB) := by
  have hmem_img : ∀ (T : Finset (Fin N)) (j : Fin N), revFin j ∈ T.image revFin ↔ j ∈ T := by
    intro T j; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ => revFin.injective heq ▸ hx, fun h => ⟨j, h, rfl⟩⟩
  rw [complementary_cut w]
  have hterm : ∀ S : Finset (Fin N),
      countPartial w 7 S * countPartial (revFin.trans w) 8 Sᶜ =
      if S.card = 7 then
        lane W32 xT (maskOf 7 S) * lane W32 xB (maskOf 8 (Sᶜ.image revFin))
      else 0 := by
    intro S; rw [hSymT.2 S, hrT]
    by_cases hSc : S.card = 7
    · rw [if_pos hSc, if_pos hSc]
      have hB := hSymB.2 (Sᶜ.image revFin)
      have hinv : (Sᶜ.image revFin).image revFin = Sᶜ := by
        ext j; have := hmem_img (Sᶜ.image revFin) (revFin j); rw [revFin_invol] at this; rw [this, hmem_img]
      have hSc_card : (Sᶜ.image revFin).card = 8 := by
        rw [Finset.card_image_of_injective _ revFin.injective, Finset.card_compl, Fintype.card_fin, hSc]; rfl
      dsimp only at hB; rw [hinv, if_pos (by rw [hSc_card, hrB])] at hB
      rw [hB]
    · simp [hSc]
  rw [Finset.sum_congr rfl fun S _ => hterm S, ← Finset.sum_filter]
  let lo : Finset (Fin N) := Finset.univ.filter (fun j => j.val < 7)
  let hi : Finset (Fin N) := Finset.univ.filter (fun j => 7 ≤ j.val)
  have hd_lh : Disjoint lo hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hu_lh : lo ∪ hi = Finset.univ := by
    ext j; simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hfactor : ∀ S : Finset (Fin N),
      lane W32 xT (maskOf 7 S) * lane W32 xB (maskOf 8 (Sᶜ.image revFin)) =
      lane W32 xT (maskOf 7 (S ∩ lo)) * lane W32 xB (maskOf 8 ((hi \ (S ∩ hi)).image revFin)) := by
    intro S
    congr 2
    · apply Nat.eq_of_testBit_eq; intro k
      rw [maskOf_testBit 7 (by decide) _ k, maskOf_testBit 7 (by decide) _ k]
      by_cases hk : k < 7 <;> simp [hk, lo]
    · apply Nat.eq_of_testBit_eq; intro k
      rw [maskOf_testBit 8 (by decide) _ k, maskOf_testBit 8 (by decide) _ k]
      by_cases hk : k < 8
      · simp only [hk, dite_true]
        have hrv : 7 ≤ (revFin ⟨k, by change k < 15; omega⟩).val := by rw [revFin_val]; change 7 ≤ 14 - k; omega
        have hl : (⟨k, by change k < 15; omega⟩ : Fin N) ∈ Sᶜ.image revFin ↔ revFin ⟨k, by change k < 15; omega⟩ ∈ Sᶜ := by
          rw [show (⟨k, by omega⟩ : Fin N) = revFin (revFin ⟨k, by change k < 15; omega⟩) from (revFin_invol _).symm, hmem_img, revFin_invol]
        have hr : (⟨k, by change k < 15; omega⟩ : Fin N) ∈ (hi \ (S ∩ hi)).image revFin ↔
            revFin ⟨k, by change k < 15; omega⟩ ∈ hi \ (S ∩ hi) := by
          rw [show (⟨k, by omega⟩ : Fin N) = revFin (revFin ⟨k, by change k < 15; omega⟩) from (revFin_invol _).symm, hmem_img, revFin_invol]
        simp only [hl, hr, Finset.mem_sdiff, Finset.mem_inter, hi, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, hrv, and_true]
      · simp [hk]
  rw [Finset.sum_congr rfl fun S _ => hfactor S]
  rw [s7_split_sum_gen lo hi hd_lh hu_lh 7 (fun U => lane W32 xT (maskOf 7 U))
      (fun W => lane W32 xB (maskOf 8 ((hi \ W).image revFin)))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm8 : m < 8 := Finset.mem_range.mp hm
  rw [s7_sum_T_eq xT rT m _ hSymT hxbT hm8, s7_sum_B_eq xB rB m _ hSymB hxbB hm8]

private lemma s7_cols (w : Equiv.Perm (Fin N))
    (hs : (Finset.univ.filter (fun j : Fin N => j.val < 7 ∧ (w.symm j).val < 7)).card = 7) :
    (∀ i : Fin N, i.val < 7 → (w i).val < 7) ∧
    (∀ i : Fin N, i.val < 8 → (revFin ((revFin.trans w) i)).val < 8) := by
  have hsub : Finset.univ.filter (fun j : Fin N => j.val < 7 ∧ (w.symm j).val < 7) =
      Finset.univ.filter (fun j : Fin N => j.val < 7) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    · rw [hs]; decide +kernel
  have htop : ∀ i : Fin N, i.val < 7 → (w i).val < 7 := by
    intro i hi; by_contra hge
    have hcard_lt : (Finset.univ.filter (fun j : Fin N => (w.symm j).val < 7)).card = 7 := by
      have := Finset.card_bij (fun j _ => w.symm j)
        (s := Finset.univ.filter (fun j : Fin N => (w.symm j).val < 7))
        (t := Finset.univ.filter (fun x : Fin N => x.val < 7))
        (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => w.symm.injective h)
        (fun x hx => ⟨w x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hx).2⟩, Equiv.symm_apply_apply w x⟩)
      rw [this]; decide +kernel
    have hss : Finset.univ.filter (fun j : Fin N => j.val < 7) ⊂
        Finset.univ.filter (fun j : Fin N => (w.symm j).val < 7) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun heq => ?_⟩
      · rw [← hsub] at hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      · have hm : w i ∈ Finset.univ.filter (fun j : Fin N => (w.symm j).val < 7) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact hi⟩
        rw [← heq] at hm; exact hge (Finset.mem_filter.mp hm).2
    have := Finset.card_lt_card hss
    have h7 : (Finset.univ.filter (fun j : Fin N => j.val < 7)).card = 7 := by decide +kernel
    omega
  refine ⟨htop, fun i hi => ?_⟩
  simp only [Equiv.trans_apply]
  have hge7 : 7 ≤ (w (revFin i)).val := by
    by_contra hlt
    have hmem : w (revFin i) ∈ Finset.univ.filter (fun j : Fin N => j.val < 7) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← hsub] at hmem
    have hlt7 := (Finset.mem_filter.mp hmem).2.2
    rw [Equiv.symm_apply_apply, revFin_val] at hlt7; omega
  rw [revFin_val]; omega

private lemma countP_nz_eq_pred {M : Nat} (hM0 : 0 < M) (hM15 : M ≤ 15) (bs : List (Fin N)) (hnd : bs.Nodup) (hlen : bs.length = M)
    (hmem : ∀ c ∈ bs, c.val < M) :
    bs.countP (fun c => c.val != 0) = M - 1 := by
  have h0_mem : (⟨0, by decide⟩ : Fin N) ∈ bs := by
    have hcard : bs.toFinset.card = M := by rw [List.toFinset_card_of_nodup hnd, hlen]
    have hsub : bs.toFinset ⊆ Finset.univ.filter (fun j : Fin N => j.val < M) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem j (List.mem_toFinset.mp hj)⟩
    have hc : (Finset.univ.filter (fun j : Fin N => j.val < M)).card = M := by
      have := Finset.card_bij (fun (j : Fin N) _ => j.val)
        (s := Finset.univ.filter (fun j : Fin N => j.val < M)) (t := range M)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; change k < 15; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [this, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])
    have : (⟨0, by decide⟩ : Fin N) ∈ bs.toFinset := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM0⟩
    exact List.mem_toFinset.mp this
  have hcp0 : bs.countP (fun c => decide (c.val = 0)) = 1 := by
    have hcount : ∀ l : List (Fin N), l.countP (fun c => decide (c.val = 0)) = l.count ⟨0, by decide⟩ := by
      intro l; induction l with
      | nil => simp
      | cons a r ih =>
        rw [List.countP_cons, List.count_cons, ih]
        by_cases ha : a.val = 0
        · have heq : a = ⟨0, by decide⟩ := Fin.ext ha
          simp [ha, heq]
        · have hne : a ≠ ⟨0, by decide⟩ := fun h => ha (congrArg Fin.val h)
          rw [if_neg (by simp [ha]), if_neg (by intro h; exact hne (beq_iff_eq.mp h))]
    rw [hcount bs]; exact List.count_eq_one_of_mem hnd h0_mem
  have hsum_all : ∀ l : List (Fin N), l.countP (fun c => c.val != 0) + l.countP (fun c => decide (c.val = 0)) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      have h1 := List.countP_cons (p := fun c : Fin N => c.val != 0) (a := a) (l := rest)
      have h2 := List.countP_cons (p := fun c : Fin N => decide (c.val = 0)) (a := a) (l := rest)
      rw [h1, h2, List.length_cons]
      by_cases h : a.val = 0
      · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, decide_true, ite_true]; omega
      · simp only [h, bne_iff_ne, ne_eq, not_false_eq_true, ite_true, decide_false, Bool.false_eq_true, ite_false]; omega
  have hsum := hsum_all bs
  omega

def runS7List (M H : Nat) (tb : S7Tables M) : Bool → Nat → Nat → List Nat → Nat
  | _, _, x, [] => x
  | first, rPrev, x, b :: rest =>
      let x' := stepS7 M H tb b first rPrev x
      let rNext := if first then (if b == 0 then 1 else 2) else rPrev + (if b == 0 then 0 else 1)
      runS7List M H tb false rNext x' rest

def checkRunS7List (M H : Nat) (tb : S7Tables M) (hi : Nat) : Bool → Nat → Nat → List Nat → Bool
  | _, _, x, [] => (x &&& hi) == 0
  | first, rPrev, x, b :: rest =>
      ((x &&& hi) == 0) &&
      checkRunS7List M H tb hi false
        (if first then (if b == 0 then 1 else 2) else rPrev + (if b == 0 then 0 else 1))
        (stepS7 M H tb b first rPrev x) rest

private lemma runS7List_sound (M H : Nat) (hM : M ≤ 8) (hH : H = N - M) (hH_le : H ≤ 8)
    (bs : List (Fin N)) (first : Bool) (rPrev x : Nat) (f : Finset (Fin N) → Nat)
    (hSym : SymState M rPrev f x)
    (hfx : first = true → x = 1) (hr0 : first = true → rPrev = 0) (hr1 : first = false → 1 ≤ rPrev)
    (hmem : ∀ c ∈ bs, c.val < M)
    (hchk : checkRunS7List M H (mkS7Tables M) (hi22M (2 ^ M)) first rPrev x (bs.map Fin.val) = true) :
    ∃ rF, SymState M rF (scanGo first bs f) (runS7List M H (mkS7Tables M) first rPrev x (bs.map Fin.val)) ∧
      rF = rPrev + bs.countP (fun c => c.val != 0) + (if first && !bs.isEmpty then 1 else 0) ∧
      (∀ u < 2 ^ M, lane W32 (runS7List M H (mkS7Tables M) first rPrev x (bs.map Fin.val)) u < 2 ^ 22) := by
  induction bs generalizing first rPrev x f with
  | nil =>
    unfold checkRunS7List at hchk; unfold runS7List scanGo
    exact ⟨rPrev, hSym, by simp, (hi22M_zero_iff x (2 ^ M) hSym.1).mp hchk⟩
  | cons b rest ih =>
    simp only [List.map_cons, checkRunS7List, Bool.and_eq_true] at hchk
    have hxb := (hi22M_zero_iff x (2 ^ M) hSym.1).mp hchk.1
    have hrL : first = false → 1 ≤ (if b.val == 0 then rPrev else rPrev + 1) := fun hf => by
      have := hr1 hf; split_ifs <;> omega
    have hSym' := stepS7_preserves_SymState M H hM hH hH_le b (hmem b (by simp)) first rPrev x f hSym hfx hr0 hxb hrL
    set rNext := if first then (if b.val == 0 then 1 else 2) else rPrev + (if b.val == 0 then 0 else 1)
    have hrNext_pos : 1 ≤ rNext := by
      cases first
      · have := hr1 rfl; simp only [rNext, Bool.false_eq_true, ite_false]; split_ifs <;> omega
      · simp only [rNext, ite_true]; split_ifs <;> omega
    rcases ih false rNext _ (rowStep first b f) hSym' (fun h => by cases h) (fun h => by cases h)
      (fun _ => hrNext_pos) (fun c hc => hmem c (by simp [hc])) hchk.2 with ⟨rF, hSF, hrF, hxbF⟩
    refine ⟨rF, by simpa [runS7List, scanGo, rNext] using hSF, ?_, by simpa [runS7List, rNext] using hxbF⟩
    rw [hrF]; simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, List.countP_cons, Bool.false_and, ite_false, Nat.add_zero]
    cases first
    · simp only [rNext, Bool.false_eq_true, ite_false]
      by_cases hb : b.val = 0 <;> simp [hb] <;> omega
    · have h0 := hr0 rfl; simp only [rNext, ite_true, h0]
      by_cases hb : b.val = 0 <;> simp [hb] <;> omega

def witnessTopCols : List Nat := [4, 3, 2, 1, 0, 5, 6]
def witnessBotCols : List Nat := [4, 3, 2, 1, 0, 5, 6, 7]

def checkWitnessS7 : Bool :=
  let tb7 := mkS7Tables 7
  let tb8 := mkS7Tables 8
  let okT := checkRunS7List 7 8 tb7 (hi22M 128) true 0 1 witnessTopCols
  let okB := checkRunS7List 8 7 tb8 (hi22M 256) true 0 1 witnessBotCols
  let xT := runS7List 7 8 tb7 true 0 1 witnessTopCols
  let xB := runS7List 8 7 tb8 true 0 1 witnessBotCols
  let dot := (List.range 8).foldl (fun a m =>
    a + compress32 tb7.popM (allOnes32 128) 128 m xT *
        compress32 tb8.popM (allOnes32 256) 256 (m + 1) xB) 0
  okT && okB && (dot == 202352501701)

private lemma foldl_add_range (g : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun a m => a + g m) 0 = (range n).sum g := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

private lemma take_ofFn_eq_map_finRange (w : Equiv.Perm (Fin N)) (k : Nat) (hk : k ≤ N) :
    (List.ofFn w).take k = (List.finRange k).map (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2; rw [List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]; exact congrArg w (Fin.ext rfl)

lemma witness_count_of_check (h : checkWitnessS7 = true) :
    rookCount witness = 202352501701 := by
  unfold checkWitnessS7 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hokT, hokB⟩, hdot⟩
  have htop_list : ((List.ofFn witness).take 7).map Fin.val = witnessTopCols := by decide +kernel
  have hbot_list : (((List.ofFn (revFin.trans witness)).take 8).map revFin).map Fin.val = witnessBotCols := by decide +kernel
  have hSym0T : SymState 7 0 (fun S => if S = ∅ then 1 else 0) 1 := by
    refine ⟨Nat.one_lt_pow (by decide) (by decide), fun S => ?_⟩
    by_cases hS : S = ∅
    · subst hS; simp only [Finset.card_empty, ite_true, maskOf, Finset.notMem_empty, dite_eq_ite, ite_false, Finset.sum_const_zero, lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; decide
    · simp [hS, show S.card ≠ 0 from fun h => hS (Finset.card_eq_zero.mp h)]
  have hSym0B : SymState 8 0 (fun S => if S = ∅ then 1 else 0) 1 := by
    refine ⟨Nat.one_lt_pow (by decide) (by decide), fun S => ?_⟩
    by_cases hS : S = ∅
    · subst hS; simp only [Finset.card_empty, ite_true, maskOf, Finset.notMem_empty, dite_eq_ite, ite_false, Finset.sum_const_zero, lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; decide
    · simp [hS, show S.card ≠ 0 from fun h => hS (Finset.card_eq_zero.mp h)]
  have hxb0T : ∀ u < 2 ^ 7, lane W32 1 u < 2 ^ 22 := fun u _ => by
    by_cases hu : u = 0
    · subst hu; rw [lane_eq_div_mod]; decide
    · rw [(lt_pow_iff_lane_zero (n := 1) hW32).mp (Nat.one_lt_pow (by decide) (by decide) : 1 < 2 ^ (W32 * 1)) u (by omega)]; decide
  have hxb0B : ∀ u < 2 ^ 8, lane W32 1 u < 2 ^ 22 := fun u _ => by
    by_cases hu : u = 0
    · subst hu; rw [lane_eq_div_mod]; decide
    · rw [(lt_pow_iff_lane_zero (n := 1) hW32).mp (Nat.one_lt_pow (by decide) (by decide) : 1 < 2 ^ (W32 * 1)) u (by omega)]; decide
  have hmemT : ∀ c ∈ (List.ofFn witness).take 7, c.val < 7 := by
    intro c hc; have := List.mem_map_of_mem (f := Fin.val) hc; rw [htop_list] at this; simp only [witnessTopCols, List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with h|h|h|h|h|h|h <;> omega
  have hmemB : ∀ c ∈ ((List.ofFn (revFin.trans witness)).take 8).map revFin, c.val < 8 := by
    intro c hc; have := List.mem_map_of_mem (f := Fin.val) hc; rw [hbot_list] at this; simp only [witnessBotCols, List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with h|h|h|h|h|h|h|h <;> omega
  have hndT : ((List.ofFn witness).take 7).Nodup := by
    have : (((List.ofFn witness).take 7).map Fin.val).Nodup := by rw [htop_list]; decide +kernel
    exact List.Nodup.of_map Fin.val this
  have hndB : (((List.ofFn (revFin.trans witness)).take 8).map revFin).Nodup := by
    have : ((((List.ofFn (revFin.trans witness)).take 8).map revFin).map Fin.val).Nodup := by rw [hbot_list]; decide +kernel
    exact List.Nodup.of_map Fin.val this
  have hlenT : ((List.ofFn witness).take 7).length = 7 := by simp
  have hlenB : (((List.ofFn (revFin.trans witness)).take 8).map revFin).length = 8 := by simp
  rcases runS7List_sound 7 8 (by decide) (by decide) (by decide) ((List.ofFn witness).take 7) true 0 1 _ hSym0T
    (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) hmemT (by rw [htop_list]; exact hokT) with ⟨rT, hST, hrT, hxbT⟩
  rcases runS7List_sound 8 7 (by decide) (by decide) (by decide) (((List.ofFn (revFin.trans witness)).take 8).map revFin) true 0 1 _ hSym0B
    (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) hmemB (by rw [hbot_list]; exact hokB) with ⟨rB, hSB, hrB, hxbB⟩
  rw [htop_list] at hST hxbT
  rw [hbot_list] at hSB hxbB
  have hST' : SymState 7 rT (countPartial witness 7) (runS7List 7 8 (mkS7Tables 7) true 0 1 witnessTopCols) := by
    refine ⟨hST.1, fun S => by rw [← scanTop_take_eq_countPartial witness 7 (by decide), ← take_ofFn_eq_map_finRange witness 7 (by decide)]; exact hST.2 S⟩
  have hSB' : SymState 8 rB (fun S => countPartial (revFin.trans witness) 8 (S.image revFin)) (runS7List 8 7 (mkS7Tables 8) true 0 1 witnessBotCols) := by
    refine ⟨hSB.1, fun S => by
      dsimp only
      rw [← scanTop_take_eq_countPartial (revFin.trans witness) 8 (by decide),
          ← take_ofFn_eq_map_finRange (revFin.trans witness) 8 (by decide),
          ← scanTop_rev ((List.ofFn (revFin.trans witness)).take 8) (S.image revFin)]
      have hi : (S.image revFin).image revFin = S := by ext j; simp only [Finset.mem_image]; exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => by rw [revFin_invol] at h; exact h ▸ hx, fun h => ⟨revFin j, ⟨j, h, rfl⟩, revFin_invol j⟩⟩
      rw [hi]; exact hSB.2 S⟩
  have hrT_eq : rT = 7 := by rw [hrT, countP_nz_eq_pred (by decide) (by decide) _ hndT hlenT hmemT]; simp [List.isEmpty_iff_length_eq_zero, hlenT]
  have hrB_eq : rB = 8 := by rw [hrB, countP_nz_eq_pred (by decide) (by decide) _ hndB hlenB hmemB]; simp [List.isEmpty_iff_length_eq_zero, hlenB]
  rw [s7_dot_eq witness rT _ rB _ hST' hxbT hSB' hxbB hrT_eq hrB_eq, ← foldl_add_range, hdot]

lemma s7_bound_of_checks_01
    (ht_0 : checkTopSubS7 0 s7TopP = true) (ht_1 : checkTopSubS7 1 s7TopP = true) (ht_2 : checkTopSubS7 2 s7TopP = true) (ht_3 : checkTopSubS7 3 s7TopP = true) (ht_4 : checkTopSubS7 4 s7TopP = true) (ht_5 : checkTopSubS7 5 s7TopP = true) (ht_6 : checkTopSubS7 6 s7TopP = true)
    (hb_0_1 : checkBotSubS7 0 1 2 s7BotP = true)
    (hb_0_2 : checkBotSubS7 0 2 3 s7BotP = true)
    (hb_0_3 : checkBotSubS7 0 3 4 s7BotP = true)
    (hb_0_4 : checkBotSubS7 0 4 5 s7BotP = true)
    (hb_0_5 : checkBotSubS7 0 5 6 s7BotP = true)
    (hb_0_6 : checkBotSubS7 0 6 7 s7BotP = true)
    (hb_0_7 : checkBotSubS7 0 7 8 s7BotP = true)
    (hb_1_0 : checkBotSubS7 1 0 1 s7BotP = true)
    (hb_1_2 : checkBotSubS7 1 2 3 s7BotP = true)
    (hb_1_3 : checkBotSubS7 1 3 4 s7BotP = true)
    (hb_1_4 : checkBotSubS7 1 4 5 s7BotP = true)
    (hb_1_5 : checkBotSubS7 1 5 6 s7BotP = true)
    (hb_1_6 : checkBotSubS7 1 6 7 s7BotP = true)
    (hb_1_7 : checkBotSubS7 1 7 8 s7BotP = true)
    (hdots_ok : s7TopP.all (fun u => s7BotP.all (fun v => (List.zipWith (· * ·) u v).sum ≤ 202352501701)) = true) :
    ∀ w : Equiv.Perm (Fin N),
      (∀ i : Fin N, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
      (Finset.univ.filter (fun j : Fin N => j.val < 7 ∧ (w.symm j).val < 7)).card = 7 →
      13 ≤ (w ⟨14, by decide⟩).val →
      rookCount w ≤ 202352501701 := by
  intro w _ hs hw14
  have htp_b : ∀ p ∈ s7TopP, p.length ≤ 8 ∧ ∀ v ∈ p, v < 2 ^ (W32 - 1) := by decide +kernel
  have hbp_b : ∀ p ∈ s7BotP, p.length ≤ 8 ∧ ∀ v ∈ p, v < 2 ^ (W32 - 1) := by decide +kernel
  obtain ⟨htop_c, hbot_c⟩ := s7_cols w hs
  set bsT := (List.ofFn w).take 7
  set bsB := ((List.ofFn (revFin.trans w)).take 8).map revFin
  have hlenT : bsT.length = 7 := by simp [bsT]
  have hlenB : bsB.length = 8 := by simp [bsB]
  have hndT : bsT.Nodup := (List.nodup_ofFn.mpr w.injective).take
  have hndB : bsB.Nodup := List.Nodup.map revFin.injective (List.nodup_ofFn.mpr (revFin.trans w).injective).take
  have hmemT : ∀ c ∈ bsT, c.val < 7 := by
    intro c hc; rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    simp only [bsT, List.getElem_take, List.getElem_ofFn]
    have hi7 : i < 7 := by simp [bsT] at hi; omega
    exact htop_c ⟨i, by change i < 15; omega⟩ hi7
  have hmemB : ∀ c ∈ bsB, c.val < 8 := by
    intro c hc; rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
    simp only [List.getElem_take, List.getElem_ofFn]
    have hi8 : i < 8 := by simp at hi; omega
    exact hbot_c ⟨i, by change i < 15; omega⟩ hi8
  have hSym0T : SymState 7 0 (fun S => if S = ∅ then 1 else 0) 1 := by
    refine ⟨Nat.one_lt_pow (by decide) (by decide), fun S => ?_⟩
    by_cases hS : S = ∅
    · subst hS; simp only [Finset.card_empty, ite_true, maskOf, Finset.notMem_empty, dite_eq_ite, ite_false, Finset.sum_const_zero, lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; decide
    · simp [hS, show S.card ≠ 0 from fun h => hS (Finset.card_eq_zero.mp h)]
  have h0ltT : (bsT.getD 0 ⟨0, by decide⟩).val < 7 := hmemT _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem (by omega))
  have htop_res : ∃ u rT xT, u ∈ s7TopP ∧
      SymState 7 rT (scanTop bsT) xT ∧ rT = bsT.countP (fun c => c.val != 0) + 1 ∧
      (∀ z < 2 ^ 7, lane W32 xT z < 2 ^ 22) ∧
      ∀ i < 8, compress32 (mkS7Tables 7).popM (allOnes32 128) 128 i xT ≤ u.getD i 0 := by
    set t0 := (bsT.getD 0 ⟨0, by decide⟩).val
    have htcase : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 ∨ t0 = 3 ∨ t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases htcase with h0 | h0 | h0 | h0 | h0 | h0 | h0
    · exact checkTopSubS7_sound 0 (by omega) s7TopP htp_b ht_0 bsT hlenT hndT hmemT h0
    · exact checkTopSubS7_sound 1 (by omega) s7TopP htp_b ht_1 bsT hlenT hndT hmemT h0
    · exact checkTopSubS7_sound 2 (by omega) s7TopP htp_b ht_2 bsT hlenT hndT hmemT h0
    · exact checkTopSubS7_sound 3 (by omega) s7TopP htp_b ht_3 bsT hlenT hndT hmemT h0
    · exact checkTopSubS7_sound 4 (by omega) s7TopP htp_b ht_4 bsT hlenT hndT hmemT h0
    · exact checkTopSubS7_sound 5 (by omega) s7TopP htp_b ht_5 bsT hlenT hndT hmemT h0
    · exact checkTopSubS7_sound 6 (by omega) s7TopP htp_b ht_6 bsT hlenT hndT hmemT h0
  rcases htop_res with ⟨u, rT, xT, hu, hST, hrT, hxbT, hleT⟩
  have h0lt : (bsB.getD 0 ⟨0, by decide⟩).val < 8 := hmemB _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem (by omega))
  have h1lt : (bsB.getD 1 ⟨0, by decide⟩).val < 8 := hmemB _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem (by omega))
  have hbot_res : ∃ v rB xB, v ∈ s7BotP ∧
      SymState 8 rB (scanTop bsB) xB ∧ rB = bsB.countP (fun c => c.val != 0) + 1 ∧
      (∀ z < 2 ^ 8, lane W32 xB z < 2 ^ 22) ∧
      ∀ i < 8, compress32 (mkS7Tables 8).popM (allOnes32 256) 256 (i + 1) xB ≤ v.getD i 0 := by
    set b0 := (bsB.getD 0 ⟨0, by decide⟩).val
    set b1 := (bsB.getD 1 ⟨0, by decide⟩).val
    have hne01 : b0 ≠ b1 := by
      have h0e : bsB.getD 0 0 = bsB[0]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have h1e : bsB.getD 1 0 = bsB[1]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      intro heq
      have hfe : bsB[0]'(by omega) = bsB[1]'(by omega) := Fin.ext (by
        have h' : (bsB.getD 0 0).val = (bsB.getD 1 0).val := heq
        rw [h0e, h1e] at h'; exact h')
      have := (List.nodup_iff_injective_getElem.mp hndB) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) hfe
      simp at this
    have hb0_le1 : b0 = 0 ∨ b0 = 1 := by
      have hb0_eq : b0 = 14 - (w ⟨14, by decide⟩).val := by
        have h0e : bsB.getD 0 0 = bsB[0]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        change (bsB.getD 0 0).val = 14 - (w ⟨14, by decide⟩).val
        rw [h0e]; simp only [bsB, List.getElem_map, List.getElem_take, List.getElem_ofFn, revFin_val, Equiv.trans_apply]
        rfl
      have := (w ⟨14, by decide⟩).isLt; omega
    have h1c : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 ∨ b1 = 4 ∨ b1 = 5 ∨ b1 = 6 ∨ b1 = 7 := by omega
    rcases hb0_le1 with h0 | h0 <;> rcases h1c with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · omega
    · exact checkBotSubS7_sound 0 1 2 (by omega) s7BotP hbp_b hb_0_1 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 0 2 3 (by omega) s7BotP hbp_b hb_0_2 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 0 3 4 (by omega) s7BotP hbp_b hb_0_3 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 0 4 5 (by omega) s7BotP hbp_b hb_0_4 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 0 5 6 (by omega) s7BotP hbp_b hb_0_5 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 0 6 7 (by omega) s7BotP hbp_b hb_0_6 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 0 7 8 (by omega) s7BotP hbp_b hb_0_7 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 1 0 1 (by omega) s7BotP hbp_b hb_1_0 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · omega
    · exact checkBotSubS7_sound 1 2 3 (by omega) s7BotP hbp_b hb_1_2 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 1 3 4 (by omega) s7BotP hbp_b hb_1_3 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 1 4 5 (by omega) s7BotP hbp_b hb_1_4 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 1 5 6 (by omega) s7BotP hbp_b hb_1_5 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 1 6 7 (by omega) s7BotP hbp_b hb_1_6 bsB hlenB hndB hmemB h0 (by omega) (by omega)
    · exact checkBotSubS7_sound 1 7 8 (by omega) s7BotP hbp_b hb_1_7 bsB hlenB hndB hmemB h0 (by omega) (by omega)
  rcases hbot_res with ⟨v, rB, xB, hv, hSB, hrB, hxbB, hleB⟩
  have hST' : SymState 7 rT (countPartial w 7) xT :=
    ⟨hST.1, fun S => by rw [← scanTop_take_eq_countPartial w 7 (by decide), ← take_ofFn_eq_map_finRange w 7 (by decide)]; exact hST.2 S⟩
  have hSB' : SymState 8 rB (fun S => countPartial (revFin.trans w) 8 (S.image revFin)) xB :=
    ⟨hSB.1, fun S => by
    dsimp only
    rw [← scanTop_take_eq_countPartial (revFin.trans w) 8 (by decide),
        ← take_ofFn_eq_map_finRange (revFin.trans w) 8 (by decide),
        ← scanTop_rev ((List.ofFn (revFin.trans w)).take 8) (S.image revFin)]
    have hi : (S.image revFin).image revFin = S := by ext j; simp only [Finset.mem_image]; exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => by rw [revFin_invol] at h; exact h ▸ hx, fun h => ⟨revFin j, ⟨j, h, rfl⟩, revFin_invol j⟩⟩
    rw [hi]; exact hSB.2 S⟩
  have hrT_eq : rT = 7 := by rw [hrT, countP_nz_eq_pred (by decide) (by decide) _ hndT hlenT hmemT]
  have hrB_eq : rB = 8 := by rw [hrB, countP_nz_eq_pred (by decide) (by decide) _ hndB hlenB hmemB]
  rw [s7_dot_eq w rT xT rB xB hST' hxbT hSB' hxbB hrT_eq hrB_eq]
  have hdot_le : (List.zipWith (· * ·) u v).sum ≤ 202352501701 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at hdots_ok
    exact hdots_ok u hu v hv
  have hulen : u.length = 8 := by
    have : ∀ p ∈ s7TopP, p.length = 8 := by decide +kernel
    exact this u hu
  have hvlen : v.length = 8 := by
    have : ∀ p ∈ s7BotP, p.length = 8 := by decide +kernel
    exact this v hv
  have hzip_eq : (range 8).sum (fun i => u.getD i 0 * v.getD i 0) = (List.zipWith (· * ·) u v).sum := by
    have hz : ∀ (l1 l2 : List Nat), l1.length = l2.length →
        (range l1.length).sum (fun i => l1.getD i 0 * l2.getD i 0) = (List.zipWith (· * ·) l1 l2).sum := by
      intro l1; induction l1 with
      | nil => intro l2 h; cases l2 <;> simp at h ⊢
      | cons a as ih =>
        intro l2 h; cases l2 with
        | nil => simp at h
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          rw [List.length_cons, List.zipWith_cons_cons, List.sum_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ, ih bs h, Nat.add_comm]
    rw [← hulen]; exact hz u v (by omega)
  calc (range 8).sum (fun m =>
        compress32 (mkS7Tables 7).popM (allOnes32 128) 128 m xT *
        compress32 (mkS7Tables 8).popM (allOnes32 256) 256 (m + 1) xB)
      ≤ (range 8).sum (fun m => u.getD m 0 * v.getD m 0) :=
        Finset.sum_le_sum fun m hm =>
          Nat.mul_le_mul (by simpa using hleT m (Finset.mem_range.mp hm)) (hleB m (Finset.mem_range.mp hm))
    _ = (List.zipWith (· * ·) u v).sum := hzip_eq
    _ ≤ 202352501701 := hdot_le

end MaxRookS7


private theorem t_witness : MaxRookS7.checkWitnessS7 = true := by decide +kernel
private theorem t_top0 : MaxRookS7.checkTopSubS7 0 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_top1 : MaxRookS7.checkTopSubS7 1 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_top2 : MaxRookS7.checkTopSubS7 2 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_top3 : MaxRookS7.checkTopSubS7 3 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_top4 : MaxRookS7.checkTopSubS7 4 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_top5 : MaxRookS7.checkTopSubS7 5 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_top6 : MaxRookS7.checkTopSubS7 6 MaxRookS7.s7TopP = true := by decide +kernel
private theorem t_bot_0_1 : MaxRookS7.checkBotSubS7 0 1 2 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_0_2 : MaxRookS7.checkBotSubS7 0 2 3 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_0_3 : MaxRookS7.checkBotSubS7 0 3 4 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_0_4 : MaxRookS7.checkBotSubS7 0 4 5 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_0_5 : MaxRookS7.checkBotSubS7 0 5 6 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_0_6 : MaxRookS7.checkBotSubS7 0 6 7 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_0_7 : MaxRookS7.checkBotSubS7 0 7 8 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_0 : MaxRookS7.checkBotSubS7 1 0 1 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_2 : MaxRookS7.checkBotSubS7 1 2 3 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_3 : MaxRookS7.checkBotSubS7 1 3 4 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_4 : MaxRookS7.checkBotSubS7 1 4 5 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_5 : MaxRookS7.checkBotSubS7 1 5 6 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_6 : MaxRookS7.checkBotSubS7 1 6 7 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_bot_1_7 : MaxRookS7.checkBotSubS7 1 7 8 MaxRookS7.s7BotP = true := by decide +kernel
private theorem t_dots :
    MaxRookS7.s7TopP.all (fun u => MaxRookS7.s7BotP.all (fun v => (List.zipWith (· * ·) u v).sum ≤ 202352501701)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_max_rook_placements_permutation_grids_R2_H1_R1.H1 :=
  ⟨MaxRookS7.witness_count_of_check t_witness,
   MaxRookS7.s7_bound_of_checks_01
     t_top0 t_top1 t_top2 t_top3 t_top4 t_top5 t_top6
     t_bot_0_1 t_bot_0_2 t_bot_0_3 t_bot_0_4 t_bot_0_5 t_bot_0_6 t_bot_0_7 t_bot_1_0 t_bot_1_2 t_bot_1_3 t_bot_1_4 t_bot_1_5 t_bot_1_6 t_bot_1_7
     t_dots⟩
