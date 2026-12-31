import OMAStatements.S_mo_287774
import Mathlib
open Finset Nat

-- Exact answer ceil(log2(n - 1)): the answers encode a position below n - 1 holding a most
-- frequent value (one always exists); conversely the outputs of any strategy meet every pair
-- {a, b}, since an array whose only repeated value sits at a and b has modes exactly a and b.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e7406787e9f1449d1420d8272af75c6ecae03fa/proofs/mo-287774.lean

open OMA.S_mo_287774

/-- Frequency read off an arbitrary pattern. -/
def pfreq {n : ℕ} (P : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (univ.filter (fun k => P k i = true)).card

lemma pfreq_eq {n : ℕ} (A : Fin n → ℕ) (i : Fin n) : pfreq (eqPattern A) i = freq A i := by
  unfold pfreq freq eqPattern
  congr 1
  ext k
  simp

lemma exists_low_mode {n : ℕ} (hn : 2 ≤ n) (A : Fin n → ℕ) :
    ∃ i : Fin n, i.val < n - 1 ∧ IsMode A i := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ (freq A) ⟨i, mem_univ i⟩
  have best : IsMode A m := fun j => hm j (mem_univ j)
  by_cases hlt : m.val < n - 1
  · exact ⟨m, hlt, best⟩
  -- If the last position is a mode, either its value occurs earlier or all values tie.
  by_cases h2 : 1 < freq A m
  · unfold freq at h2
    obtain ⟨k, hk, hkm⟩ := exists_mem_ne h2 m
    have : k.val ≠ m.val := fun h => hkm (Fin.ext h)
    refine ⟨k, by omega, fun j => ?_⟩
    unfold freq
    rw [(mem_filter.mp hk).2]
    exact best j
  · have hi : 0 < freq A i := by
      unfold freq
      exact card_pos.mpr ⟨i, by simp⟩
    exact ⟨i, show 0 < n - 1 by omega, fun j => (best j).trans ((not_lt.mp h2).trans hi)⟩

/-- A position below `n - 1` holding a most frequent value, chosen from the pattern alone. -/
noncomputable def pick {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Bool) : Fin n := by
  classical
  exact if h : ∃ i : Fin n, i.val < n - 1 ∧ ∀ j, pfreq P j ≤ pfreq P i
    then Classical.choose h else ⟨0, by omega⟩

lemma pick_lt {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Bool) : (pick hn P).val < n - 1 := by
  unfold pick
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · show 0 < n - 1
    omega

lemma pick_mode {n : ℕ} (hn : 2 ≤ n) (A : Fin n → ℕ) : IsMode A (pick hn (eqPattern A)) := by
  have h : ∃ i : Fin n, i.val < n - 1 ∧ ∀ j, pfreq (eqPattern A) j ≤ pfreq (eqPattern A) i := by
    simpa only [pfreq_eq, IsMode] using exists_low_mode hn A
  rw [pick, dif_pos h]
  simpa only [pfreq_eq, IsMode] using (Classical.choose_spec h).2

lemma solvable_clog {n : ℕ} (hn : 2 ≤ n) : Solvable n (clog 2 (n - 1)) := by
  set q := clog 2 (n - 1) with hq
  have hcard : Fintype.card (Fin q → Bool) = 2 ^ q := by simp
  let e : (Fin q → Bool) ≃ Fin (2 ^ q) := Fintype.equivFinOfCardEq hcard
  have hpow : n - 1 ≤ 2 ^ q := le_pow_clog (by norm_num) _
  let code : (Fin n → Fin n → Bool) → Fin (2 ^ q) := fun P =>
    ⟨(pick hn P).val, lt_of_lt_of_le (pick_lt hn P) hpow⟩
  let g : (Fin q → Bool) → Fin n := fun b =>
    if hv : (e b).val < n then ⟨(e b).val, hv⟩ else ⟨0, by omega⟩
  refine ⟨fun t P => e.symm (code P) t, g, fun A => ?_⟩
  have hg : g (e.symm (code (eqPattern A))) = pick hn (eqPattern A) := by
    simp only [g, Equiv.apply_symm_apply]
    split_ifs with hv
    · exact Fin.ext rfl
    · exact absurd (pick hn (eqPattern A)).isLt hv
  show IsMode A (g (e.symm (code (eqPattern A))))
  rw [hg]
  exact pick_mode hn A

lemma pair_mode {n : ℕ} {a b o : Fin n} (hab : a ≠ b)
    (ho : IsMode (fun k => if k = a ∨ k = b then 0 else k.val + 1) o) : o = a ∨ o = b := by
  by_contra hcon
  obtain ⟨hoa, hob⟩ := not_or.mp hcon
  set A : Fin n → ℕ := fun k => if k = a ∨ k = b then 0 else k.val + 1 with hA
  have h2 : 1 < freq A a := by
    unfold freq
    exact one_lt_card.mpr ⟨a, by simp, b, by simp [hA], hab⟩
  -- A mode must also have a second occurrence. Outside the pair all labels are unique.
  have repeated : 1 < freq A o := h2.trans_le (ho a)
  unfold freq at repeated
  obtain ⟨x, hx, hxo⟩ := exists_mem_ne repeated o
  have he := (mem_filter.mp hx).2
  by_cases hx2 : x = a ∨ x = b
  · simp [hA, hx2, hoa, hob] at he
  · simp only [hA, hx2, hoa, hob, or_self, if_false] at he
    exact hxo (Fin.ext (by omega))

lemma clog_le_of_solvable {n q : ℕ} (h : Solvable n q) : clog 2 (n - 1) ≤ q := by
  obtain ⟨Q, g, hg⟩ := h
  classical
  set S : Finset (Fin n) := univ.image g with hS
  have hmemS : ∀ x, g x ∈ S := fun x => mem_image_of_mem g (mem_univ x)
  have hSc : Sᶜ.card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    have hm := hg (fun k => if k = a ∨ k = b then 0 else k.val + 1)
    rcases pair_mode hab hm with h1 | h1
    · exact mem_compl.mp ha (by rw [← h1]; exact hmemS _)
    · exact mem_compl.mp hb (by rw [← h1]; exact hmemS _)
  have hS2 : S.card ≤ 2 ^ q := by
    calc S.card ≤ (univ : Finset (Fin q → Bool)).card := card_image_le
      _ = 2 ^ q := by simp
  have htot : S.card + Sᶜ.card = n := by
    rw [card_add_card_compl, Fintype.card_fin]
  apply clog_le_of_le_pow
  omega

theorem OMA.solution : type_of% @OMA.S_mo_287774.main :=
  fun _ hn => ⟨solvable_clog hn, fun _ hq => clog_le_of_solvable hq⟩


