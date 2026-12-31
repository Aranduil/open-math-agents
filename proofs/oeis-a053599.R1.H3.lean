import OMAReductions.R_oeis_a053599_R1
import Mathlib.Data.Finset.Prod

/-!
Use a common code for the two families. A code is a maximum v, a lower
endpoint u, and a subset of the distances 1 through a radius r.

A code builds a palindromic set with endpoints u and v (radius (v - u)/2), or
a raised set with minimum u and maximum v + 1 (radius min (u-1) (v-u)). The
endpoints and the selected distances recover the code in either family, and the
two radius functions take each value equally often for every fixed v.
-/

namespace OMA.Kimberling

open Finset
open OMA.S_oeis_a053599

private def upper (S : Finset ℕ) (v r : ℕ) : Finset ℕ :=
  (Icc 1 r).filter (fun j => v - j ∈ S)

private def palBuild (u v : ℕ) (C : Finset ℕ) : Finset ℕ :=
  (Icc u v).filter fun x => min (x-u) (v-x) ∈ insert 0 C

private def raisedBuild (m v : ℕ) (C : Finset ℕ) : Finset ℕ :=
  (Icc m (v+1)).filter fun x => x = m ∨ v+1-x ∈ insert 0 C

private def codes (N : ℕ) (r : ℕ → ℕ → ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Finset ℕ) :=
  (Icc 1 N).sigma fun v => (Icc 1 v).sigma fun u => (Icc 1 (r v u)).powerset

private theorem codes_card (N e : ℕ) (r : ℕ → ℕ → ℕ) (B : ℕ → ℕ → Finset ℕ → Finset ℕ)
    (T : Finset (Finset ℕ))
    (hB : ∀ v u C, u ≤ v → 1 ≤ u → C ⊆ Icc 1 (r v u) → v ≤ N →
      B u v C ∈ T ∧ upper (B u v C) (v+e) (r v u) = C ∧
        IsLeast ↑(B u v C) u ∧ IsGreatest ↑(B u v C) (v+e))
    (hT : ∀ S ∈ T, ∃ v ≤ N, ∃ u ≤ v, 1 ≤ u ∧ B u v (upper S (v+e) (r v u)) = S) :
    (codes N r).card = T.card := by
  refine card_bij (fun q _ => B q.2.1 q.1 q.2.2) ?_ ?_ ?_
  · rintro ⟨v,u,C⟩ hq
    simp [codes] at hq
    exact (hB v u C hq.2.1.2 hq.2.1.1 hq.2.2 hq.1.2).1
  · rintro ⟨v,u,C⟩ hq ⟨v',u',C'⟩ hq' (he : B u v C = B u' v' C')
    simp [codes] at hq hq'
    obtain ⟨-, hC, hl, hg⟩ := hB v u C hq.2.1.2 hq.2.1.1 hq.2.2 hq.1.2
    obtain ⟨-, hC', hl', hg'⟩ := hB v' u' C' hq'.2.1.2 hq'.2.1.1 hq'.2.2 hq'.1.2
    rw [← he] at hC' hl' hg'
    obtain rfl := hl.unique hl'
    obtain rfl : v = v' := Nat.add_right_cancel (hg.unique hg')
    rw [← hC, hC']
  · intro S hS
    obtain ⟨v, hv, u, hu, h1, h⟩ := hT S hS
    refine ⟨⟨v, u, upper S (v+e) (r v u)⟩, ?_, h⟩
    simp [codes, upper, hv, hu, h1]
    omega

private theorem codes_card_pal (N : ℕ) : (codes N fun v u => (v-u)/2).card = (aset N).card := by
  classical
  refine codes_card N 0 _ palBuild _ (fun v u C hu h1 hC hv => ?_) fun S hS => ?_
  · have h : u ∈ palBuild u v C ∧ v ∈ palBuild u v C ∧
        ∀ x ∈ palBuild u v C, u ≤ x ∧ x ≤ v ∧ u + v - x ∈ palBuild u v C := by
      simp only [palBuild, mem_filter, mem_Icc]
      refine ⟨by simp [hu], by simp [hu], fun x ⟨⟨h1, h2⟩, h⟩ => ⟨h1, h2, by omega, ?_⟩⟩
      rwa [show min (u+v-x-u) (v-(u+v-x)) = min (x-u) (v-x) by omega]
    refine ⟨?_, ?_, ⟨h.1, fun x hx => (h.2.2 x hx).1⟩, h.2.1, fun x hx => (h.2.2 x hx).2.1⟩
    · rw [aset, mem_filter, mem_powerset]
      exact ⟨fun x hx => mem_Icc.mpr (by have := h.2.2 x hx; omega), _, h.1, _, h.2.1, h.2.2⟩
    · ext j
      have hj : j ∈ C → 1 ≤ j ∧ j ≤ (v-u)/2 := fun h => mem_Icc.mp (hC h)
      simp only [upper, palBuild, mem_filter, mem_Icc, Nat.add_zero]
      refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩
      · rw [show min (v-j-u) (v-(v-j)) = j by omega] at h
        exact mem_of_mem_insert_of_ne h (by omega)
      · have := hj h
        refine ⟨this, by omega, ?_⟩
        rw [show min (v-j-u) (v-(v-j)) = j by omega]
        exact mem_insert_of_mem h
  · rw [aset, mem_filter, mem_powerset] at hS
    obtain ⟨hsub,u,hu,v,hv,hs⟩ := hS
    refine ⟨v, (mem_Icc.mp (hsub hv)).2, u, (hs v hv).1, (mem_Icc.mp (hsub hu)).1, ?_⟩
    ext x
    have e : u ≤ x → x ≤ v → v - min (x-u) (v-x) = x ∨ v - min (x-u) (v-x) = u+v-x := by omega
    simp only [palBuild, upper, mem_filter, mem_Icc, mem_insert, Nat.add_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h | ⟨-, h⟩⟩
      · rcases (show x = u ∨ x = v by omega) with rfl | rfl <;> assumption
      · rcases e h1 h2 with e | e <;> rw [e] at h
        · exact h
        · simpa [show u+v-(u+v-x) = x by omega] using (hs _ h).2.2
    · intro hx
      obtain ⟨h1, h2, h3⟩ := hs x hx
      refine ⟨⟨h1, h2⟩, (Nat.eq_zero_or_pos _).imp_right fun h => ⟨⟨h, by omega⟩, ?_⟩⟩
      rcases e h1 h2 with e | e <;> rwa [e]

private theorem codes_card_raised (N : ℕ) :
    (codes N fun v m => min (m-1) (v-m)).card = (bset (N+1)).card := by
  classical
  refine codes_card N 1 _ raisedBuild _ (fun v m C hm h1 hC hv => ?_) fun S hS => ?_
  · have h : m ∈ raisedBuild m v C ∧ v+1 ∈ raisedBuild m v C ∧
        ∀ x ∈ raisedBuild m v C, m ≤ x ∧ x ≤ v+1 ∧ (m ≠ x → v+1 < m+x) := by
      simp only [raisedBuild, mem_filter, mem_Icc, mem_insert]
      refine ⟨by simp; omega, by simp; omega, fun x ⟨⟨h1, h2⟩, h⟩ => ⟨h1, h2, fun _ => ?_⟩⟩
      rcases h with h | h | h
      · omega
      · omega
      · have := le_min_iff.mp (mem_Icc.mp (hC h)).2
        omega
    refine ⟨?_, ?_, ⟨h.1, fun x hx => (h.2.2 x hx).1⟩, h.2.1, fun x hx => (h.2.2 x hx).2.1⟩
    · rw [bset, mem_filter, mem_powerset]
      exact ⟨fun x hx => mem_Icc.mpr (by have := h.2.2 x hx; omega), _, h.1, _, h.2.1, by omega, h.2.2⟩
    · ext j
      have hj : j ∈ C → 1 ≤ j ∧ j ≤ min (m-1) (v-m) := fun h => mem_Icc.mp (hC h)
      simp only [upper, raisedBuild, mem_filter, mem_Icc, mem_insert]
      refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩
      · rw [show v+1-(v+1-j) = j by omega] at h
        exact (h.resolve_left (by omega)).resolve_left (by omega)
      · have := hj h
        refine ⟨this, by omega, Or.inr (Or.inr ?_)⟩
        rwa [show v+1-(v+1-j) = j by omega]
  · rw [bset, mem_filter, mem_powerset] at hS
    obtain ⟨hsub,m,hm,L,hL,hmL,hs⟩ := hS
    have hm1 := (mem_Icc.mp (hsub hm)).1
    have hLN := (mem_Icc.mp (hsub hL)).2
    obtain ⟨v, rfl⟩ : ∃ v, L = v+1 := ⟨L-1, by omega⟩
    refine ⟨v, by omega, m, by omega, hm1, ?_⟩
    ext x
    simp only [raisedBuild, upper, mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨_, rfl | h | ⟨-, h⟩⟩
      · exact hm
      · rwa [show x = v+1 by omega]
      · rwa [show v+1-(v+1-x) = x by omega] at h
    · intro hx
      obtain ⟨h1, h2, h3⟩ := hs x hx
      refine ⟨⟨h1, h2⟩, or_iff_not_imp_left.mpr fun h =>
        (Nat.eq_zero_or_pos _).imp_right fun h' => ⟨⟨h', ?_⟩, ?_⟩⟩
      · have := h3 (Ne.symm h)
        omega
      · rwa [show v+1-(v+1-x) = x by omega]

private theorem codes_eq (N : ℕ) :
    (codes N fun v u => (v-u)/2).card = (codes N fun v m => min (m-1) (v-m)).card := by
  refine card_nbij'
    (fun q => ⟨q.1, if (q.1-q.2.1)%2 = 0 then (q.1-q.2.1)/2+1 else q.1-(q.1-q.2.1)/2, q.2.2⟩)
    (fun q => ⟨q.1, if q.2.1-1 ≤ q.1-q.2.1 then q.1-2*(q.2.1-1) else q.1-2*(q.1-q.2.1)-1, q.2.2⟩)
    ?_ ?_ ?_ ?_ <;>
  rintro ⟨v,u,C⟩ h <;> simp [codes] at h ⊢
  iterate 2
    refine ⟨h.1, by split_ifs <;> omega, h.2.2.trans (Set.Icc_subset_Icc_right ?_)⟩
    simp [Nat.min_def]
    split_ifs <;> omega
  all_goals split_ifs <;> omega

end OMA.Kimberling

theorem OMA.solution : OMA.R_oeis_a053599_R1.H3 := by
  intro n
  exact (OMA.Kimberling.codes_card_raised (n+1)).symm.trans
    ((OMA.Kimberling.codes_eq _).symm.trans (OMA.Kimberling.codes_card_pal _))
